import Linea.Surface.LevelSyntax

/-! Resolve potentially coincident instances before assigning declaration
slots. The concrete path uses the same allocator with no free levels. -/
namespace Linea.Surface.Universes
open Core Core.Scheme Core.Mixed.Spec
local instance : BEq String := ⟨fun a b => decide (a = b)⟩
variable {p : Nat}

def Block.height (b : Block p) : Level p := Id.run do
  if let .token _ :: .sort _ u :: _ := (b.rows.headD []).reverse then return u
  return .zero

def Block.answers (blocks : List (Block p)) (origin : Nat) : List (Grade × Level p) :=
  blocks.flatMap fun b => b.rows.flatten.filterMap fun part => do
    let .ref _ r _ (some answer) := part | none
    if r.origin == origin then some answer else none

/-- Only split levels that could make two requests for one declaration
coincide, or two heads at the same grade coincide on an owner. -/
def comparisons (blocks : List (Block p)) : List (Level p) := Id.run do
  let mut us := []
  for b in blocks do
    let same := blocks.filter fun c => b.key.origin == c.key.origin
    for (u,i) in b.key.levels.zipIdx do
      if same.any fun c => c.key.levels[i]?.any (fun v => !u.equal v) then
        us := u :: us
    if b.decl.kind == .family then
      for (_,v) in Block.answers blocks b.key.origin do
        if !v.equal b.height then us := v :: b.height :: us
  return us.eraseDups

structure Classes (p : Nat) where
  reps : List (Level p) := []
  aliases : List (Level p × Level p) := []

def classes : List (Level p) → Choice p (Classes p)
  | [] => .pure {}
  | u::us => Choice.bind (fun c =>
      let keys := c.reps.map fun v => Request.mk 0 [v]
      Choice.bind (fun i =>
        match c.reps[i]? with
        | some v => .pure {c with aliases := (u,v)::c.aliases}
        | none => .pure {c with reps := u::c.reps})
        (Choice.resolve ⟨0,[u]⟩ keys)) (classes us)

def Classes.repr (c : Classes p) (u : Level p) :=
  ((c.aliases.find? fun a => u.equal a.1).map Prod.snd).getD u

def Classes.key (c : Classes p) (r : Request p) : Request p :=
  ⟨r.origin,r.levels.map c.repr⟩

def matchesKey (a b : Request p) :=
  a.origin == b.origin && a.levels.length == b.levels.length &&
    (a.levels.zip b.levels).all fun z => z.1.equal z.2

structure Allocation (p : Nat) where
  cls : Classes p
  blocks : List (Block p)
  levels : List (Level p)

def allocate (blocks : List (Block p)) (c : Classes p) : Allocation p := Id.run do
  let mut kept : List (Block p) := []
  let mut levels := [Level.zero]
  for b in blocks do
    if kept.any (fun a => matchesKey (c.key a.key) (c.key b.key)) then continue
    kept := b :: kept
    -- A phantom level may occur only in the owner's request tuple.
    if b.decl.kind == .family then
      for u in b.key.levels do levels := c.repr u :: levels
    for part in b.rows.flatten do
      match part with
      | .sort _ u | .ref _ _ _ (some (_,u)) => levels := c.repr u :: levels
      | _ => pure ()
  return ⟨c,kept.reverse,levels.reverse.eraseDups⟩

namespace Allocation
variable (a : Allocation p)

-- In templates a tag encodes a finite join. Each explicit universe has
-- one bit, followed by its successor bit. Only a sort needs a successor.
-- Zero is the empty join. The concrete client keeps ordinary naturals.
def label (u : Level p) :=
  if p == 0 then u.base else
    let i := a.levels.findIdx (fun v => (a.cls.repr u).equal v)
    if i == 0 then 0 else 1 <<< (2*i)

def decode (bits : Nat) : Level p := Id.run do
  let mut value := Level.zero
  for (v,i) in a.levels.zipIdx do
    if bits.testBit (2*i) then value := if value == .zero then v else .max value v
    if bits.testBit (2*i+1) then value := .max value v.succ
  return value

def sorts :=
  a.levels.zipIdx.map fun (u,i) => ("Type@" ++ toString i,a.label u)

def name (x : String) (key : Request p) : String :=
  if key.levels.isEmpty then x else if p == 0 then
    key.levels.foldl (fun s u => s ++ "{" ++ toString u.base ++ "}") x
  else
    let i := a.blocks.findIdx fun b => matchesKey (a.cls.key b.key) (a.cls.key key)
    x ++ "@" ++ toString i

def headName (x : String) (q : Grade) (v : Level p) :=
  let g := match q with | .one => "L" | .many => "W" | .zero => "Z"
  x ++ "@elim" ++ g ++ toString (a.label v)

def tokens (parts : List (Part p)) : Row := parts.flatMap fun part =>
  match part with
  | .token t => [t]
  | .sort t u =>
    let i := a.levels.findIdx fun v => (a.cls.repr u).equal v
    if a.label u == 0 then [t] else [{t with text := "Type@" ++ toString i}]
  | .ref t key suffix answer => Id.run do
    let x := a.name t.text key
    if let some (q,v) := answer then
      if let some owner := a.blocks.find? (fun b => matchesKey (a.cls.key b.key) (a.cls.key key)) then
        if a.label v != a.label owner.height then
          return [{t with text := a.headName x q v}]
    return {t with text := x} :: suffix

def extra (owner : Block p) : List (String × ElimMode) := Id.run do
  let x := a.name owner.decl.name.text owner.key
  let mut slots : List (String × ElimMode) := []
  for b in a.blocks do
    for part in b.rows.flatten do
      if let .ref _ r _ (some (q,v)) := part then
        if !matchesKey (a.cls.key r) (a.cls.key owner.key) || a.label v == a.label owner.height then
          continue
        let name := a.headName x q v
        if (slots.lookup name).isNone then slots := (name,⟨q,some (a.label v)⟩) :: slots
  return slots.reverse

end Allocation

structure Data where
  id : Mixed.InstanceId
  decl : DataDecl
  height : Nat
  extra : List (String × ElimMode)
  qualifiedOnly : Bool

def Data.width (x : Data) := x.decl.width + x.extra.length

structure Program where
  data : List Data := []
  defs : List Equation := []
  runs : List Expr := []

-- Check the original lexical name against the local telescope before
-- letting specialization distinguish global instances with suffixes.
private def lexical (names : ScopedNames) : Except Error Unit := do
  for (t,locals) in names do
    let cs := t.text.toUTF8.data.toList.map fun b => Char.ofNat b.toNat
    let (before,rest) := cs.span fun c => c != '@' && c != '{' && c != '.'
    if !rest.isEmpty && locals.contains (String.ofList before) then
      throw (failure .scope t.site "a local variable shadows this declaration")

def Allocation.program (a : Allocation p) : Except Error Program := do
  let mut result : Program := {}
  for b in a.blocks do
    let t := b.decl.name
    let name := {t with text := a.name t.text b.key}
    match b.decl.kind, b.rows.map a.tokens with
    | .family,head::rest =>
      let last::u::before := head.reverse | throw (failure .grammar t.site "missing family universe")
      let .token _ :: .sort .. :: _ := (b.rows.headD []).reverse
        | throw (failure .grammar u.site "expected Type and a level before 'where'")
      let header := ⟨"data",t.site⟩ :: name :: (last :: {u with text := "Type"} :: before).reverse
      let d ← (UniverseSyntax.family header rest).mapError Error.invalid
      lexical (scopedDataNames d)
      let id : Mixed.InstanceId := ⟨b.key.origin,b.key.levels.map a.label⟩
      result := {result with data := result.data ++ [⟨id,d,a.label b.height,a.extra b,!b.key.levels.isEmpty⟩]}
    | .equation,[sig,rhs] =>
      let eq ← (ModuleSyntax.equation (name::sig) (name::rhs)).mapError Error.invalid
      lexical (scopedNames [] eq.signature)
      lexical (scopedNames [] eq.body)
      result := {result with defs := result.defs ++ [eq]}
    | .run,[ts] =>
      let e ← (ModuleSyntax.term ts).mapError Error.invalid
      lexical (scopedNames [] e)
      result := {result with runs := result.runs ++ [e]}
    | _,_ => throw (failure .grammar t.site "incomplete declaration")
  return result

def Program.size (prog : Program) := (prog.data.map Data.width).sum

def Program.environment (prog : Program) (a : Allocation p) (fuel : Nat) :
    Except Error (Environment prog.size) := do
  let mut env : Environment prog.size := {library := [],fuel,sorts := a.sorts}
  if p != 0 then
    env := {env with
      universeSucc := fun i => if i == 0 then 2 else i <<< 1
      universeMax := fun i j => i ||| j}
  let mut offset := 0
  let mut owners := []
  for f in prog.data do
    env ← f.decl.add env offset owners f.height f.extra f.qualifiedOnly f.id
    owners := f.decl.name.text :: owners
    offset := offset + f.width
  return env

-- Preserve the requested level tuples when distinct names resolve to one
-- slot. Derive the intended operation from the source before consulting
-- the actual table. The symbolic checker tests both the role and aliases.
private def Allocation.bindings (a : Allocation p) (requested : List (Block p))
    (prog : Program) (env : Environment prog.size) :
    Except Error (List (Binding p prog.size)) := do
  let slot := fun (t : Token) (name : String) => do
    let some i := (env.names.lookup name).bind env.library.resolve
      | throw (failure .scope t.site s!"unknown declaration '{name}'")
    pure i
  let mut out := []
  for b in requested do
    if b.decl.kind != .family then continue
    let t := b.decl.name
    let name := a.name t.text b.key
    let some f := prog.data.find? fun f => f.decl.name.text == name
      | throw (failure .scope t.site s!"missing specialization of '{t.text}'")
    out := Binding.mk b.key .family (← slot t name) :: out
    for ((c,_),i) in f.decl.ctors.zipIdx do
      out := Binding.mk b.key (.ctor i) (← slot c (name ++ "." ++ c.text)) :: out
  for b in a.blocks do
    for part in b.rows.flatten do
      let .ref t key [_,field] answer := part | continue
      let some q := gradeOf field.text | continue
      let some owner := a.blocks.find? (fun x => matchesKey (a.cls.key x.key) (a.cls.key key))
        | throw (failure .scope t.site s!"missing owner '{t.text}'")
      let v := (answer.map Prod.snd).getD owner.height
      let name := String.join ((a.tokens [part]).map Token.text)
      out := Binding.mk key (.elim q v) (← slot t name) :: out
  return out.reverse

def Allocation.layout (a : Allocation p) (requested : List (Block p)) (fuel : Nat) :
    Except Error (Layout p) := do
  let prog ← a.program
  let env ← prog.environment a fuel
  let defs ← propose env prog.defs
  return ⟨prog.size,a.decode,env.library,defs,← a.bindings requested prog env⟩

def layouts (blocks : List (Block p)) (fuel : Nat) :
    Choice p (Classes p) → Except Error (Plan p)
  | .pure c => return .pure (← (allocate blocks c).layout blocks fuel)
  | .branch u v l r => return .branch u v (← layouts blocks fuel l) (← layouts blocks fuel r)
end Linea.Surface.Universes
