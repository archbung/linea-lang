import CoreTests.Prelude

/-! The source proves equality by cases. Independently separate the two
open programs by their normal forms, before specializing the bit. -/
namespace Tests.Choice
open Linea.Core Checker Tests.Prelude
local instance : BEq String := ⟨fun a b => decide (a = b)⟩
local infixl:70 " ·₁ " => Term.app Grade.one

/-! ## Open Core terms -/

-- Fix the two prelude levels independently of the frontend.
def bit : T n := .var (Slot.decl 8)
def endo : T n := .pi .one bit (bit (n := n+1))
def order : T n := .pi .one endo (.pi .one (endo (n := n+1)) (endo (n := n+2)))
def select (a : T 5) : T 4 :=
  .app .zero (.var (Slot.decl 11)) (.lam .zero bit a)

-- Newest first, the open locals are b, g, f, x.
def direct : T 4 :=
  select bit ·₁ (.var 2 ·₁ (.var 1 ·₁ .var 3)) ·₁ (.var 1 ·₁ (.var 2 ·₁ .var 3)) ·₁ .var 0

def compose (body : T 7) : T 4 :=
  .lam .one endo (.lam .one (endo (n := 5)) (.lam .one (bit (n := 6)) body))

def choose : T 4 :=
  select order ·₁ compose (.var 2 ·₁ (.var 1 ·₁ .var 0))
               ·₁ compose (.var 1 ·₁ (.var 2 ·₁ .var 0)) ·₁ .var 0

def late : T 4 :=
  .app .one (.lam .one order (.var 0 ·₁ .var 3 ·₁ .var 2 ·₁ .var 4)) choose

def resumed : T 4 := choose ·₁ .var 2 ·₁ .var 1 ·₁ .var 3

/-! ## Non-conversion in any loaded table of this size -/

private theorem normal {ds : Library width} {t : T 4}
    (h : (search ds t 1).map Subtype.val = some t) : Mixed.Marked.Normal ds.program t := by
  obtain ⟨r, _, e⟩ := Option.map_eq_some_iff.mp h
  exact e ▸ r.property.2

/-- The direct program is stuck at the bit. The other takes one β step
and is stuck applying the selected operator. Neither can use ι. -/
theorem beyondConversion {ds : Library width} (ok : ds.load = true) : ¬ Mixed.Conv ds.program direct late := by
  intro h
  have step : Mixed.Step ds.program late resumed := .beta
  have directNormal : Mixed.Marked.Normal ds.program direct := normal (by rfl')
  have resumedNormal : Mixed.Marked.Normal ds.program resumed := normal (by rfl')
  have sameNormalForm := Checker.unique ok directNormal resumedNormal (h.trans (.red step))
  exact (by decide : direct ≠ resumed) sameNormalForm

/-! ## Source comparison and finite checks

Match the two bodies above against the file. Check its separate proof
by cases (`same`) and the failed attempt using reflexivity alone. -/

def source : String := include_str "../examples/choice.linea"

-- Strip just the four outer binders. Leave the selector applications
-- intact so reduction cannot conceal a usage error.
def body (s : Linea.Surface.Source) (name : String) (q : Grade) : Option (T 4) := do
  let entry ← s.definitions.lookup name
  if h : s.size = width then
    let t : Term width := h ▸ entry.term
    let .lam a _ (.lam b _ (.lam c _ (.lam .one _ v))) := t | none
    guard (a == q && b == q && c == q)
    return v
  else none

def locals : Locals width 4 :=
  .push (.push (.push (.push .empty bit) endo) endo) bit

local infixl:70 " ·₀ " => Term.app Grade.zero
def statement : T 4 := g "Id" ·₀ bit ·₀ direct ·₀ late

def checks : Bool := Id.run do
  let .ok s := Linea.Library.check source | return false
  let some d := body s "direct" .one | return false
  let some p := body s "passed" .one | return false
  let some l := body s "late" .one | return false
  let some w := body s "same" .zero | return false
  -- The motive includes both expanded programs. Use the source loader's fuel.
  let trial := fun t a u => verdict (tryCheck families s.env.fuel locals t a u)
  let refl := g "Id.Refl" ·₀ bit ·₀ d
  return bit (n := 0) == g "Bit" && d == direct && l == late &&
    [d,p,l].all (fun t => trial t bit (fun _ => .one) == .accepted) &&
    verdict (tryEqual families 32 locals d p bit) == .accepted &&
    verdict (tryEqual families 32 locals d l bit) == .rejected &&
    trial w statement (Budget.single 0) == .accepted &&
    trial w statement Budget.empty == .rejected &&
    trial refl (g "Id" ·₀ bit ·₀ d ·₀ d) Budget.empty == .accepted &&
    trial refl statement Budget.empty == .rejected

#guard checks

-- Same open claim as same, with the case split removed.
#guard match Linea.Library.check (source ++ "
_ : (%0 x : Bit) -> (%0 f : Endo) -> (%0 g : Endo) -> (%1 b : Bit) ->
    Id Bit (direct x f g b) (late x f g b)
_ x f g b = Refl") with
  | .error (.invalid d) => d.site.column == 13 && d.site.width == 4 &&
    d.message == ("Refl cannot establish this equality by computation: " ++
      "direct x f g b and late x f g b reduce to different forms")
  | _ => false

end Tests.Choice
