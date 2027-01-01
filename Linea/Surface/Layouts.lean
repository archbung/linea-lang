import Linea.Surface.LevelSyntax

/-! Resolve potentially coincident instances before assigning declaration
slots. The concrete path uses the same allocator with no free levels. -/
namespace Linea.Surface.Universes
open Core Core.Scheme Core.Mixed.Spec
local instance : BEq String := ⟨fun a b => decide (a = b)⟩
variable {p : Nat}

-- A response layer implicitly uses its source family's linear eliminator
-- at the target family's height. It shares a slot with an explicit request.
def Block.answers (b : Block p) : List (Request p × Grade × Level p) :=
  (b.rows.flatten.filterMap fun part => do
    let .ref _ r _ (some answer) := part | none
    some (r,answer)) ++ b.extra.map fun (r,v) => (r,.one,v)

/-- Only split levels that could make two requests for one declaration
coincide, or two heads at the same grade coincide on an owner. -/
def comparisons (blocks : List (Block p)) : List (Level p) := Id.run do
  let mut us := []
  let answers := blocks.flatMap Block.answers
  for b in blocks do
    let same := blocks.filter fun c => b.key.origin == c.key.origin
    for (u,i) in b.key.levels.zipIdx do
      if same.any fun c => c.key.levels[i]?.any (fun v => !u.equal v) then
        us := u :: us
    if b.decl.kind == .family then
      for (r,_,v) in answers do
        if r.origin == b.key.origin && !v.equal b.height then us := v :: b.height :: us
      for u in b.seeds do
        if same.any fun c => c.seeds.any (fun v => !u.equal v) then us := u :: us
  -- Repeated target heights can have distinct syntax, as in max u u
  -- and u. Only distinct level functions need a branch or consume fuel.
  let mut seen := []
  for u in us do
    unless seen.any (fun v => u.equal v) do
      seen := (if u.equal .zero then .zero else u) :: seen
  -- Classes visits the list from the end. Keep constants as representatives
  -- when a variable coincides with one, so a closed field such as Type 0
  -- still has level 1 without lifting a branch equality under successor.
  let (constants,openLevels) := seen.reverse.partition fun u => decide (∀ i, u.code i = 0)
  return openLevels ++ constants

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
    -- Equal receiver instances can have different clients. Keep all
    -- requested seeds and source motives before allocating their slots.
    let aliases := blocks.filter fun x => matchesKey (c.key x.key) (c.key b.key)
    let seeds := aliases.flatMap Block.seeds
    let extra := aliases.flatMap Block.extra
    let openCtors := aliases.any (·.openCtors)
    kept := {b with seeds,extra,openCtors} :: kept
    for v in seeds do levels := c.repr v :: levels
    for (_,v) in extra do levels := c.repr v :: levels
    -- A phantom level may occur only in the owner's request tuple.
    if b.decl.kind == .family then
      for u in b.key.levels do levels := c.repr u :: levels
    for part in b.rows.flatten do
      match part with
      | .sort _ u | .ref _ _ _ (some (_,u)) | .intro _ _ u => levels := c.repr u :: levels
      | _ => pure ()
  -- Scheme.apart looks up the exact representatives used by comparisons.
  -- Decode labels at that same spelling even for equivalent expressions.
  let labels := levels.reverse.map fun u => (c.reps.find? (fun v => u.equal v)).getD u
  return ⟨c,kept.reverse,labels.eraseDups⟩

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
  if key.levels.isEmpty || x == "_" then x else if p == 0 then
    if key.levels.all (·.base == 0) && a.blocks.any (fun b => b.key.origin == key.origin && b.decl.prelude)
    then x else key.levels.foldl (fun s u => s ++ "{" ++ toString u.base ++ "}") x
  else
    let i := a.blocks.findIdx fun b => matchesKey (a.cls.key b.key) (a.cls.key key)
    x ++ "@" ++ toString i

def headName (x : String) (q : Grade) (v : Level p) :=
  let g := match q with | .one => "L" | .many => "W" | .zero => "Z"
  x ++ "@elim" ++ g ++ toString (a.label v)

def introName (x : String) (v : Level p) :=
  if a.label v == 0 then x ++ ".intro" else x ++ "@intro" ++ toString (a.label v)

def intros (owner : Block p) : List (String × Nat) :=
  let x := a.name owner.decl.name.text owner.key
  (owner.seeds.map fun v => (a.introName x v,a.label v)).eraseDups

def tokens (parts : List (Part p)) : Row := parts.flatMap fun part =>
  match part with
  | .token t => [t]
  | .sort t u =>
    let i := a.levels.findIdx fun v => (a.cls.repr u).equal v
    if a.label u == 0 then [t] else [{t with text := "Type@" ++ toString i}]
  | .intro t key v =>
    let x := a.name t.text key
    if a.label v == 0 then [{t with text := x},⟨".",t.site⟩,⟨"intro",t.site⟩]
    else [{t with text := a.introName x v}]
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
    for (r,q,v) in b.answers do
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
  intros : List (String × Nat)

def Data.width (x : Data) :=
  if x.decl.codata then 2 + x.decl.ctors.length + x.intros.length
  else x.decl.width + x.extra.length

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

def Allocation.program (a : Allocation p) (start := 0) : Except Error Program := do
  let mut result : Program := {}
  for b in a.blocks do
    if b.decl.id < start then continue
    let t := b.decl.name
    let name := {t with text := a.name t.text b.key}
    let rows := b.rows.map a.tokens
    if let some parse := b.decl.template then
      match ← parse name rows with
      | .inl d =>
        let id : Mixed.InstanceId := ⟨b.key.origin,b.key.levels.map a.label⟩
        let f : Data := ⟨id,d,a.label b.height,a.extra b,!b.openCtors,a.intros b⟩
        result := {result with data := result.data ++ [f]}
      | .inr (.inl eq) => result := {result with defs := result.defs ++ [eq]}
      | .inr (.inr e) => result := {result with runs := result.runs ++ [e]}
      continue
    match b.decl.kind, rows with
    | .family,head::rest =>
      let some (u,_) := headerSort (b.rows.headD [])
        | throw (failure .grammar t.site "expected Type and a level before 'where'")
      let keyword := if b.decl.codata then "codata" else "data"
      let header := ⟨keyword,t.site⟩ :: name :: head.map fun x => if x.site == u.site then u else x
      let d ← (UniverseSyntax.family header rest).mapError Error.invalid
      unless d.sortSite == u.site do
        throw (failure .grammar t.site "inconsistent family result sort")
      lexical (scopedDataNames d)
      let id : Mixed.InstanceId := ⟨b.key.origin,b.key.levels.map a.label⟩
      let f : Data := ⟨id,d,a.label b.height,a.extra b,!b.openCtors,a.intros b⟩
      result := {result with data := result.data ++ [f]}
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
  let carrierLevel := fun (origin pos : Nat) =>
    (a.blocks.find? fun b => b.key.origin == origin).bind fun b => b.carriers.lookup pos
  for f in prog.data do
    env ← f.decl.add env offset owners f.height f.extra f.qualifiedOnly f.id f.intros carrierLevel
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
    let recv := b.decl.codata
    out := Binding.mk b.key (if recv then .receiver else .family) (← slot t name) :: out
    for ((c,_),i) in f.decl.ctors.zipIdx do
      let op := if recv then Operation.observer i else Operation.ctor i
      out := Binding.mk b.key op (← slot c (name ++ "." ++ c.text)) :: out
    if recv then
      out := Binding.mk b.key .roll (← slot t (name ++ ".roll")) :: out
      for v in b.seeds do
        out := Binding.mk b.key (.intro v) (← slot t (a.introName name v)) :: out
      for (key,v) in b.extra do
        let some owner := a.blocks.find? (fun x => matchesKey (a.cls.key x.key) (a.cls.key key))
          | throw (failure .scope t.site "missing source response family")
        let x := a.name owner.decl.name.text key
        let head := if a.label v == a.label owner.height then x ++ ".elim" else a.headName x .one v
        out := Binding.mk key (.elim .one v) (← slot t head) :: out
  for b in a.blocks do
    for part in b.rows.flatten do
      let .ref t key [_,field] answer := part | continue
      let some q := gradeOf field.text | continue
      let some owner := a.blocks.find? (fun x => matchesKey (a.cls.key x.key) (a.cls.key key))
        | throw (failure .scope t.site s!"missing owner '{t.text}'")
      if owner.decl.codata then continue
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
