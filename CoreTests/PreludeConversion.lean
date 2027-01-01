import CoreTests.Prelude

/-! Cross-family computation, linear payment and negative controls in the
same admitted library as the constructor equations. -/
namespace Tests.LibraryConversion
open Linea.Core Tests.Prelude Linea.Core.Checker
local infixl:70 " ·₀ " => Term.app Grade.zero
local infixl:70 " ·₁ " => Term.app Grade.one

def vec (i : T n) := g "Vec" ·₀ (g "Bit") ·₀ i
def path (i : T n) := g "Id" ·₀ (g "Nat") ·₀ (g "Nat.Zero") ·₀ i
def refl : T n := g "Id.Refl" ·₀ (g "Nat") ·₀ (g "Nat.Zero")

-- Transport a linear vector along an erased equality of lengths.
def ctx : Locals width 2 := .push (.push .empty (vec (g "Nat.Zero"))) (path (g "Nat.Zero"))
def motive : T 2 := .lam .zero (g "Nat")
  (.lam .zero (path (n := 3) (.var 0)) (vec (n := 4) (.var 1)))
def carry (p : T 2) : T 2 :=
  (g "Id.elim0") ·₀ (g "Nat") ·₀ (g "Nat.Zero") ·₀ motive ·₁ .var 1 ·₀ (g "Nat.Zero") ·₀ p

def transport (p : T 2) (u : Budget 2) :=
  verdict (tryCheck families 32 ctx (carry p) (vec (g "Nat.Zero")) u)
def comparePayload (p : T 2) :=
  verdict (tryEqual families 32 ctx (carry p) (.var 1) (vec (g "Nat.Zero")))

#guard transport refl (Budget.single 1) == .accepted
#guard transport (.var 0) (Budget.single 1) == .accepted
#guard transport (.var 0) Budget.empty == .rejected
#guard Mixed.step families.program (carry refl) == some (.var 1)
#guard (Mixed.step families.program (carry (.var 0))).isNone
#guard comparePayload refl == .accepted
#guard comparePayload (.var 0) == .rejected

-- Both Bit alternatives may spend x once, but one may not drop it.
def select (other : T 1) : T 1 :=
  (g "Bit.elim") ·₀ (.lam .zero (g "Bit") (g (n := 2) "Bit")) ·₁ .var 0 ·₁ other ·₁ (g "Bit.On")
def shared (other : T 1) :=
  verdict (tryCheck families 32 (.push .empty (g "Bit"))
    (select other) (g "Bit") (Budget.single 0))

#guard shared (.var 0) == .accepted
#guard shared (g "Bit.Off") == .rejected
#guard verdict (tryCheck families 32 (.push .empty (g "Bit"))
  (select (g "Bit.Off")) (g "Bit") (fun _ => .many)) == .accepted
#guard Mixed.step families.program (select (g "Bit.Off")) == some (g "Bit.Off")

def nil : T 0 := g "Vec.Nil" ·₀ (g "Bit")
def singleton : T 0 := g "Vec.Cons" ·₀ (g "Bit") ·₀ (g "Nat.Zero") ·₁ (g "Bit.On") ·₁ nil
def one : T 0 := g "Nat.Succ" ·₁ (g "Nat.Zero")
def checkAt (x a : T 0) (fuel := 32) :=
  verdict (tryCheck families fuel .empty x a Budget.empty)

#guard checkAt singleton (vec one) == .accepted
#guard checkAt singleton (vec (g "Nat.Zero")) == .rejected
#guard checkAt ((g "Fin.FZero") ·₀ (g "Nat.Zero")) ((g "Fin") ·₀ one) == .accepted
#guard checkAt ((g "Fin.FZero") ·₀ (g "Nat.Zero")) ((g "Fin") ·₀ (g "Nat.Zero")) == .rejected

-- A β-step in the result index justifies the cast. Redirect it into the head.
def computed : T 0 := .lam .zero (g "Nat") (.var 0) ·₀ (g "Nat.Zero")
def replay (address : Replay.Address) :=
  Certificate.verify families .empty nil (vec computed) Budget.empty .empty
    (.cast (vec computed) ⟨[], [address]⟩ (.app .atom .atom)
      (.app (.app .atom .atom) (.app (.lam .atom .atom) .atom)))

#guard replay (.right .beta)
#guard !replay (.left .beta)
#guard checkAt nil (vec computed) 0 == .exhausted
#guard checkAt nil (vec computed) == .accepted

end Tests.LibraryConversion
