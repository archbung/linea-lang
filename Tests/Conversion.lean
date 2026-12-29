import Linea.Library

/-! Cross-family computation, linear payment and negative controls in the
same admitted library as the constructor equations. -/
namespace Tests.LibraryConversion
open Linea.Core Linea.Library Linea.Core.Checker
local infixl:70 " ·₀ " => Term.app Grade.zero
local infixl:70 " ·₁ " => Term.app Grade.one

abbrev T (n : Nat) := Term (size+n)

def vec (i : T n) := Ref.vec.term ·₀ Ref.bit.term ·₀ i
def path (i : T n) := Ref.id.term ·₀ Ref.nat.term ·₀ Ref.zero.term ·₀ i
def refl : T n := Ref.refl.term ·₀ Ref.nat.term ·₀ Ref.zero.term

-- Transport a linear vector along an erased equality of lengths.
def ctx : Locals size 2 := .push (.push .empty (vec Ref.zero.term)) (path Ref.zero.term)
def motive : T 2 := .lam .zero Ref.nat.term
  (.lam .zero (path (n := 3) (.var 0)) (vec (n := 4) (.var 1)))
def carry (p : T 2) : T 2 :=
  Ref.j.term ·₀ Ref.nat.term ·₀ Ref.zero.term ·₀ motive ·₁ .var 1 ·₀ Ref.zero.term ·₀ p

def transport (p : T 2) (u : Budget 2) :=
  verdict (tryCheck families 32 ctx (carry p) (vec Ref.zero.term) u)
def comparePayload (p : T 2) :=
  verdict (tryEqual families 32 ctx (carry p) (.var 1) (vec Ref.zero.term))

#guard transport refl (Budget.single 1) == .accepted
#guard transport (.var 0) (Budget.single 1) == .accepted
#guard transport (.var 0) Budget.empty == .rejected
#guard program.step (carry refl) == some (.var 1)
#guard (program.step (carry (.var 0))).isNone
#guard comparePayload refl == .accepted
#guard comparePayload (.var 0) == .rejected

-- Both Bit alternatives may spend x once, but one may not drop it.
def select (other : T 1) : T 1 :=
  Ref.bitElim.term ·₀ (.lam .zero Ref.bit.term (Ref.bit.term (n := 2))) ·₁ .var 0 ·₁ other ·₁ Ref.on.term
def shared (other : T 1) :=
  verdict (tryCheck families 32 (.push .empty Ref.bit.term)
    (select other) Ref.bit.term (Budget.single 0))

#guard shared (.var 0) == .accepted
#guard shared Ref.off.term == .rejected
#guard verdict (tryCheck families 32 (.push .empty Ref.bit.term)
  (select Ref.off.term) Ref.bit.term (fun _ => .many)) == .accepted
#guard program.step (select Ref.off.term) == some Ref.off.term

def nil : T 0 := Ref.vnil.term ·₀ Ref.bit.term
def singleton : T 0 := Ref.vcons.term ·₀ Ref.bit.term ·₀ Ref.zero.term ·₁ Ref.on.term ·₁ nil
def one : T 0 := Ref.succ.term ·₁ Ref.zero.term
def checkAt (x a : T 0) (fuel := 32) :=
  verdict (tryCheck families fuel .empty x a Budget.empty)

#guard checkAt singleton (vec one) == .accepted
#guard checkAt singleton (vec Ref.zero.term) == .rejected
#guard checkAt (Ref.fzero.term ·₀ Ref.zero.term) (Ref.fin.term ·₀ one) == .accepted
#guard checkAt (Ref.fzero.term ·₀ Ref.zero.term) (Ref.fin.term ·₀ Ref.zero.term) == .rejected

-- A failed plan only invalidates that witness. A checker rejection rules out every plan.
set_option maxHeartbeats 6000000 in
theorem noSingletonAtZero (r p) :
    Certificate.verify families .empty singleton (vec Ref.zero.term) Budget.empty r p ≠ true := by
  intro h
  exact rejected (r := tryCheck families 32 .empty singleton (vec Ref.zero.term) Budget.empty)
    (by decide +kernel) ((certificate_iff ..).mp ⟨r, p, h⟩)

-- A β-step in the result index justifies the cast. Redirect it into the head.
def computed : T 0 := .lam .zero Ref.nat.term (.var 0) ·₀ Ref.zero.term
def replay (address : Replay.Address) :=
  Certificate.verify families .empty nil (vec computed) Budget.empty .empty
    (.cast (vec computed) ⟨[], [address]⟩ (.app .atom .atom)
      (.app (.app .atom .atom) (.app (.lam .atom .atom) .atom)))

#guard replay (.right .beta)
#guard !replay (.left .beta)
#guard checkAt nil (vec computed) 0 == .exhausted
#guard checkAt nil (vec computed) == .accepted

end Tests.LibraryConversion
