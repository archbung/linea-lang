import Linea.Surface.Universes

/-! Keep level arguments attached to their source use as the linker
resolves import aliases and abstracts signature fields. Specialize the
resolved syntax with the same allocator as standalone declarations. -/
namespace Linea.Modules.Levels
open Surface Surface.Universes
local instance : BEq String := ⟨fun a b => decide (a = b)⟩

structure Notes where
  binders : List (Span × List String) := []
  uses : List (Span × Row) := []

def Notes.append (a b : Notes) : Notes :=
  ⟨a.binders ++ b.binders,a.uses ++ b.uses⟩

-- Qualification changes token width but preserves line and column.
private def origin (s : Span) := {s with width := 1}

private def strip (vars : Vars 0) (ts : Row) (notes : Notes) :
    Except Error (Row × Notes) := do
  let mut rest := ts
  let mut out := []
  let mut notes := notes
  for _ in ts do
    let t :: tail := rest | break
    rest := tail
    out := t :: out
    let mut tokens := tail
    if t.text == "Type" then
      if startsLevel vars (⟨"{",t.site⟩ :: tail) then
        rest := (← level vars t.site tail.length tail).2
    else if identifier t.text then
      for _ in tail do
        let dot :: field :: more := rest | break
        unless dot.text == "." do break
        out := field :: dot :: out
        rest := more
      tokens := rest
      for _ in tokens do
        unless startsLevel vars rest do break
        rest := (← argument vars t.site rest).2
    let args := tokens.take (tokens.length - rest.length)
    unless args.isEmpty do
      notes := {notes with uses := (origin t.site,args) :: notes.uses}
  return (out.reverse,notes)

/-- Save levels until imports determine owners and arities. The ordinary
module parser then recovers term binders and their scopes. -/
def rows (input : List Row) : Except Error (List Row × Notes) := do
  let mut out := []
  let mut notes : Notes := {}
  let mut active := []
  let mut pending := none
  for row in input do
    let t :: tail := row | throw (failure .grammar default "empty module item")
    let data := t.text == "data" || t.text == "codata"
    let name :: args := (if data then tail else row) | throw (failure .grammar t.site "missing name")
    let eqn := pending == some name.text && !args.head?.any (·.text == ":")
    let signature := data || (!eqn && args.head?.any (fun x => x.text == ":" || x.text == "{"))
    pending := if signature && !data then some name.text else none
    let mut source := row
    if signature then
      let (vs,rest) ← binder args
      active := vs
      if !vs.isEmpty then
        notes := {notes with binders := (name.site,vs) :: notes.binders}
      source := if data then t :: name :: rest else name :: rest
    else if t.text == "#run" then active := []
    let (plain,next) ← strip (active.map (·, .zero)) source notes
    notes := next
    if !signature || data then active := []
    out := plain :: out
  return (out.reverse, notes)

/-- Only free names can carry level arguments. Local shadowing must be
checked before module resolution replaces a qualified name. -/
def Notes.check (notes : Notes) (names : ScopedNames) : Except Error Unit := do
  for (t,locals) in names do
    let cs := t.text.toUTF8.data.toList.map fun b => Char.ofNat b.toNat
    let (head,tail) := cs.span (· != '.')
    if (!tail.isEmpty || (notes.uses.lookup (origin t.site)).isSome) &&
        locals.contains (String.ofList head) then
      throw (failure .scope t.site "a local variable shadows this declaration")
  for (s,ts) in notes.uses do
    if ts.head?.any (·.text == "{") && !(names.any fun (t,_) => origin t.site == s) then
      throw (failure .grammar s "expected a plain binder name")

abbrev Item := DataDecl ⊕ Equation ⊕ Expr

private abbrev Action := Token → StateT (List Row) (Except Error) Expr

-- One binding-aware traversal collects references before specialization
-- and fills exactly those positions afterwards.
private def visit (act : Action) (locals : List String) :
    Expr → StateT (List Row) (Except Error) Expr
  | .name t => if locals.contains t.text then pure (.name t) else act t
  | .sort s => act ⟨"Type",s⟩
  | .pi s x q a b h => do
    return .pi s x q (← visit act locals a) (← visit act (x.toList ++ locals) b) h
  | .lam x q a b => do
    let domain ← match a with | some t => some <$> visit act locals t | none => pure none
    return .lam x q domain (← visit act (x.text :: locals) b)
  | .app f x => do return .app (← visit act locals f) (← visit act locals x)
  | .caseHead x cs => do return .caseHead (← visit act locals x) cs
  | .braced s x a => do return .braced s x (← visit act locals a)
  | .omitted s => pure (.omitted s)

private def walk (act : Action) (name : Token) :
    Item → StateT (List Row) (Except Error) Item
  | .inl d => do
    let mut locals := []
    let mut params := []
    for (x,a) in d.params do
      params := (x,← visit act locals a) :: params
      locals := x.text :: locals
    let index ← d.index.mapM (visit act locals)
    let ctors ← d.ctors.mapM fun (x,e) => do pure (x,← visit act locals e)
    return .inl {d with name,params := params.reverse,index,ctors}
  | .inr (.inl e) => do
    let signature ← visit act [] e.signature
    let body ← visit act [] e.body
    return .inr (.inl {e with name,signature,body})
  | .inr (.inr x) => do return .inr (.inr (← visit act [] x))

abbrev Members := List (String × String × String)

def members (d : DataDecl) : Members :=
  let owner := d.name.text
  if d.codata then
    (["roll","intro"] ++ d.ctors.map (·.1.text)).map (fun m => (owner ++ "." ++ m, owner, m))
  else
  let modes := ["elim","elimW","elim0"].map (fun m => (owner ++ "." ++ m, owner, m))
  modes ++ d.ctors.flatMap (fun (x,_) =>
    [(x.text,owner,x.text),(owner ++ "." ++ x.text,owner,x.text)])

private def collect (notes : Notes) (ops : Members) (t : Token) :
    StateT (List Row) (Except Error) Expr := do
  let args := (notes.uses.lookup (origin t.site)).getD []
  let head := match ops.lookup t.text with
    | some (owner,field) => [{t with text := owner},⟨".",t.site⟩,{t with text := field}]
    | none => [t]
  modify ((head ++ args) :: ·)
  return .name t

private def fill (t : Token) : StateT (List Row) (Except Error) Expr := do
  let row :: more ← get | throw (failure .scope t.site "missing module reference")
  set more
  match row with
  | [⟨"Type",s⟩] => return .sort s
  | [x] => return .name x
  | [x,⟨".",_⟩,y] => return .name {t with text := x.text ++ "." ++ y.text}
  | _ => throw (failure .scope t.site s!"unexpected level application on '{t.text}'")

def declare (notes : Notes) (ops : Members) (id : Nat) (name : Token) (body : Item) :
    Except Error Decl := do
  let vars := (notes.binders.lookup name.site).getD []
  let names := match body with
    | .inl _ => []
    | .inr (.inl e) => scopedNames [] e.signature ++ scopedNames [] e.body
    | .inr (.inr e) => scopedNames [] e
  for (x,locals) in names do
    if locals.contains x.text && (notes.uses.lookup (origin x.site)).isSome then
      throw (failure .scope x.site "level argument on an abstract field")
  let (_,refs) ← walk (collect notes ops) name body []
  let kind := match body with
    | .inl _ => Kind.family
    | .inr (.inl _) => Kind.equation
    | .inr (.inr _) => Kind.run
  let header : List Row := match body with
    | .inl d =>
      let args := (notes.uses.lookup (origin d.sortSite)).getD []
      [⟨"Type",d.sortSite⟩ :: args ++ [⟨"where",d.sortSite⟩]]
    | _ => []
  let template := fun (x : Token) (rows : List Row) => do
    let (e,[]) ← walk fill x body (rows.drop header.length)
      | throw (failure .scope x.site "extra module reference")
    return e
  let codata := match body with | .inl d => d.codata | _ => false
  return {id,name,vars,kind,codata,rows := header ++ refs.reverse, template := some template}

end Linea.Modules.Levels
