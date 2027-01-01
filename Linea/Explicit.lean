import Linea.Surface

/-! Explicit, closed requests. No elaboration, implicit arguments or
definition expansion. Resolve each variable when its scope is known. -/
namespace Linea.Explicit
open Core Surface

local instance : BEq String := ⟨fun a b => decide (a = b)⟩
variable {d n : Nat}

structure Request (d : Nat) where
  term : Term d
  expected : Term d

def decimal (s : String) : Option Nat := do
  if s.isEmpty then return ← none
  let mut value := 0
  for b in s.toUTF8.data.toList do
    unless 48 ≤ b.toNat && b.toNat ≤ 57 do return ← none
    value := 10 * value + (b.toNat - 48)
  return value

private abbrev Parser := StateT (List Token) (Except Diagnostic)
private abbrev Scope (k : Nat) := String → Option (Fin k)

private def err (t : Token) (message : String) : Diagnostic :=
  ⟨.grammar,t.site,message,none⟩

private def pop : Parser Token := do
  let t :: ts ← get | throw ⟨.grammar,default,"unexpected end of input",none⟩
  set ts
  return t

private def expect (s : String) : Parser Unit := do
  let t ← pop
  unless t.text == s do throw (err t s!"expected '{s}', got '{t.text}'")

private def marker : Parser Grade := do
  let t ← pop
  let some q := grade t.text | throw (err t "expected %0, %1 or %w")
  return q

private def name (t : Token) : Parser String := do
  unless identifier t.text && t.text != "_" do throw (err t "expected a name")
  return t.text

private def atLevel (x : String) (u : Nat) := x ++ "{" ++ toString u ++ "}"

-- Put concrete levels after the qualified name. The role supplies the
-- seed or answer level even when the internal alias omits it. A data
-- constructor called intro must keep just its owner's levels.
private def explicitNames (env : Environment d) : List (String × Nat) :=
  let roles := Mixed.roles env.library
  env.names.flatMap fun (x,k) =>
    let cs := x.toUTF8.data.toList.map fun b => Char.ofNat b.toNat
    let (base,rest) := cs.span fun c => c != '{' && c != '@' && c != '.'
    let (levels,suffix) := rest.span fun c => c != '.' && c != '@'
    let ordinary := String.ofList (base ++ suffix ++ levels)
    match (roles.find? fun r => r.1.name == k).map Prod.snd with
    | some (.intro id seed) =>
      let full := atLevel (id.levels.foldl atLevel (String.ofList base ++ ".intro")) seed
      if id.levels.isEmpty && seed == 0 then [(x,k),(full,k)] else [(full,k)]
    | some (.elim id q answer) =>
      let field := match q with | .one => ".elim" | .many => ".elimW" | .zero => ".elim0"
      let full := atLevel (id.levels.foldl atLevel (String.ofList base ++ field)) answer
      if suffix.head? == some '@' then [(full,k)] else [(ordinary,k),(full,k)]
    | _ => [(ordinary,k)]

-- The token count bounds nesting. All compound terms have delimiters.
private def term : Nat → {k : Nat} → Scope k → Parser (Term k)
  | 0, _, _ => throw ⟨.grammar,default,"expected a term",none⟩
  | fuel+1, _, ctx => do
    let t ← pop
    if t.text == "Type" then
      let level ← pop
      let some i := decimal level.text | throw (err level "expected a universe level")
      return .univ i
    if t.text == "(" then
      let head := (← get).head?.map Token.text
      if head == some "\\" || head == some "forall" then
        let op ← pop
        expect "("
        let q ← marker
        let x ← name (← pop)
        expect ":"
        let a ← term fuel ctx
        expect ")"
        expect "->"
        let b ← term fuel (fun y => if x == y then some 0 else (ctx y).map Fin.succ)
        expect ")"
        return if op.text == "\\" then .lam q a b else .pi q a b
      let f ← term fuel ctx
      let q ← marker
      let x ← term fuel ctx
      expect ")"
      return .app q f x
    let mut x ← name t
    let mut site := t.site
    if (← get).head?.map Token.text == some "." then
      expect "."
      let suffix ← pop
      x := x ++ "." ++ (← name suffix)
      site := if t.site.line == suffix.site.line then
        { t.site with width := suffix.site.column + suffix.site.width - t.site.column }
      else if (ctx t.text).isSome then suffix.site else t.site
    for _ in (← get) do
      if (← get).head?.map Token.text != some "{" then break
      expect "{"
      let level ← pop
      let some u := decimal level.text | throw (err level "expected a universe level")
      expect "}"
      x := atLevel x u
    let some i := ctx x | throw ⟨.scope,site,s!"unknown name '{x}'",none⟩
    return .var i

private def global (env : Environment d) (x : String) : Option (Fin d) := do
  return Slot.decl (n := 0) (← env.library.resolve (← env.names.lookup x))

def parse (env : Environment d) (source : ByteArray) : Except Diagnostic (Request d) := do
  let ts ← coreTokens source
  let expr := term ts.length (global {env with names := explicitNames env})
  let request : Parser (Request d) := do
    let t ← expr
    expect ":"
    let a ← expr
    if let t :: _ ← get then throw (err t "unexpected trailing input")
    return ⟨t,a⟩
  let last := match ts.getLast? with
    | some t => Span.mk t.site.line (t.site.column + t.site.width) 1
    | none => Span.mk 1 1 1
  return (← (request.run ts).mapError fun e =>
    if e.site.line == 0 then {e with site := last} else e).1

private def mark : Grade → String
  | .zero => "%0"
  | .one => "%1"
  | .many => "%w"

-- Each depth has its own sequence of candidates x0, x0_, x0__, ...
-- At most one candidate per global can be taken.
private def binder (env : Environment d) (depth : Nat) : String := Id.run do
  let mut x := s!"x{depth}"
  for _ in env.names do
    if (env.names.lookup x).isNone then break
    x := x ++ "_"
  return x

private def renderAt (env : Environment d) : {n : Nat} → Term (d+n) → String
  | n, .var i => Slot.split (fun j => binder env (n-1-j.val)) (globalName env.library env.names) i
  | _, .univ i => s!"Type {i}"
  | _, .app q f x => s!"({renderAt env f} {mark q} {renderAt env x})"
  | n, .lam q a b =>
    s!"(\\ ({mark q} {binder env n} : {renderAt env a}) -> {renderAt env (n := n+1) b})"
  | n, .pi q a b =>
    s!"(forall ({mark q} {binder env n} : {renderAt env a}) -> {renderAt env (n := n+1) b})"
termination_by _ t => sizeOf t
decreasing_by all_goals simp_all <;> omega

def render (env : Environment d) {n : Nat} (t : Term (d+n)) : String :=
  renderAt {env with names := explicitNames env} t

def printRequest (env : Environment d) (r : Request d) :=
  render env (n := 0) r.term ++ " : " ++ render env (n := 0) r.expected

private def decode (env : Environment d) (v : Term d) : Option Nat := do
  Checker.readNat (← global env "Nat.Zero") (← global env "Nat.Succ") v

inductive Report where
  | rejected | checkExhausted | accepted | evalExhausted
  | normal (text : String) (number : Option Nat)
  deriving DecidableEq

inductive Mode where
  | check
  | eval (fuel : Option Nat)

/-- Omit a limit to use the total operation for that phase. The entry
action runs only for evaluation and only after the full judgment holds. -/
def run {M : Type → Type} [Monad M] (env : Environment d) (r : Request d)
    (checkFuel : Option Nat) (mode : Mode) (enter : M Unit) : M Report := do
  let decision := match checkFuel with
    | none => some (Checker.check env.library .empty r.term r.expected Budget.empty)
    | some fuel => Checker.tryCheck env.library fuel .empty r.term r.expected Budget.empty
  match decision with
  | none => return .checkExhausted
  | some (.isFalse _) => return .rejected
  | some (.isTrue ok) =>
    let .eval limit := mode | return .accepted
    enter
    let result := match limit with
      | none => some (Checker.evaluateTotal ok)
      | some fuel => Checker.evaluate fuel ok
    let some answer := result | return .evalExhausted
    return .normal (render env (n := 0) answer.value) (decode env answer.value)

end Linea.Explicit
