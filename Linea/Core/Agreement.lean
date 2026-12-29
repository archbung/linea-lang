import Linea.Core.Decision

/-! Finite certificates and total decisions answer the same questions.
Rejection rules out every witness. A failed replay alone rules out only
the particular plans or paths supplied. -/
namespace Linea.Core
variable {d n : Nat} (ds : Library d) (l : Locals d n) (t x y a : Term (d+n)) (u : Budget n)

namespace Certificate

/-- Both endpoints must have the proposed type in the same valid context.
Like `Checker.EqualAt`, this checks static typing without a usage budget. -/
def verifyEqual (r : Outline d n) (p q : Plan d n) (w : Replay.Witness) : Bool :=
  ds.admit && context ds l r &&
    decide (synth ds (l.context ds.signature) x p = some a) &&
    decide (synth ds (l.context ds.signature) y q = some a) &&
    Replay.compare ds x y w

/-- An admitted library loads, so confluence supplies a join for replay.
The typing plans may cast both endpoints to a non-normal common type. -/
theorem verifyEqual_iff :
    (∃ r p q w, verifyEqual ds l x y a r p q w = true) ↔ Checker.EqualAt ds l x y a := by
  simp only [verifyEqual, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨r,p,q,w,⟨⟨⟨ok,hr⟩,hp⟩,hq⟩,hw⟩
    have loaded := Library.loaded ok
    have v := (context_iff loaded l).mp ⟨r,hr⟩
    have g := v.ready loaded
    exact ⟨ok,v,sound g hp,sound g hq,Replay.sound hw⟩
  · rintro ⟨ok,v,hx,hy,e⟩
    have loaded := Library.loaded ok
    obtain ⟨r,hr⟩ := (context_iff loaded l).mpr v
    obtain ⟨p,hp⟩ := complete loaded hx
    obtain ⟨q,hq⟩ := complete loaded hy
    obtain ⟨w,hw⟩ := Replay.complete loaded e
    exact ⟨r,p,q,w,⟨⟨⟨ok,hr⟩,hp⟩,hq⟩,hw⟩

end Certificate

namespace Checker

theorem check_iff_certificate :
    verdict (some (check ds l t a u)) = .accepted ↔
      ∃ r p, Certificate.verify ds l t a u r p = true :=
  (check_accepted ..).trans (certificate_iff ..).symm

theorem check_iff_no_certificate :
    verdict (some (check ds l t a u)) = .rejected ↔
      ∀ r p, Certificate.verify ds l t a u r p ≠ true := by
  rw [check_rejected, ← certificate_iff]
  simp only [not_exists]

theorem equal_iff_certificate :
    verdict (some (equal ds l x y a)) = .accepted ↔
      ∃ r p q w, Certificate.verifyEqual ds l x y a r p q w = true :=
  (equal_accepted ..).trans (Certificate.verifyEqual_iff ..).symm

theorem equal_iff_no_certificate :
    verdict (some (equal ds l x y a)) = .rejected ↔
      ∀ r p q w, Certificate.verifyEqual ds l x y a r p q w ≠ true := by
  rw [equal_rejected, ← Certificate.verifyEqual_iff]
  simp only [not_exists]

end Checker
end Linea.Core
