import Linea.Core.Mixed.Checker
import Linea.Core.Decision

/-! Total decisions on scoped syntax and their agreement with finite
certificates. Rejection rules out all witnesses. A failed replay rules
out only the particular evidence supplied. -/
namespace Linea.Core.Mixed
variable {d n : Nat}

namespace Checker
export Linea.Core.Checker (accepted_iff rejected_iff never_exhausted)

/-- Decide the full judgment, including demand at the supplied budget. -/
def check (ds : Library d) (l : Locals d n) (t a : Term (d+n)) (u : Budget n) :
    Decidable (Judgment ds l t a u) :=
  if ok : admit ds then decideCheck ok l t a u
  else .isFalse fun h => ok h.1

/-- Decide conversion at a common type. Both terms must typecheck before
comparison, even when a β step would discard an ill-typed argument. -/
def equal (ds : Library d) (l : Locals d n) (x y a : Term (d+n)) :
    Decidable (EqualAt ds l x y a) :=
  if ok : admit ds then decideEqual ok l x y a
  else .isFalse fun h => ok h.1

variable (ds : Library d) (l : Locals d n) (t x y a : Term (d+n)) (u : Budget n)

theorem check_accepted :
    verdict (some (check ds l t a u)) = .accepted ↔ Judgment ds l t a u :=
  accepted_iff _

theorem check_rejected :
    verdict (some (check ds l t a u)) = .rejected ↔ ¬ Judgment ds l t a u :=
  rejected_iff _

theorem equal_accepted :
    verdict (some (equal ds l x y a)) = .accepted ↔ EqualAt ds l x y a :=
  accepted_iff _

theorem equal_rejected :
    verdict (some (equal ds l x y a)) = .rejected ↔ ¬ EqualAt ds l x y a :=
  rejected_iff _

end Checker

variable (ds : Library d) (l : Locals d n) (t x y a : Term (d+n)) (u : Budget n)

namespace Certificate

/-- Both endpoints must have the proposed type in the same valid context.
Like `Checker.EqualAt`, this checks static typing without a usage budget. -/
def verifyEqual (r : Outline d n) (p q : Plan d n) (w : Replay.Witness) : Bool :=
  admit ds && context ds l r &&
    decide (synth ds (l.context (signature ds)) x p = some a) &&
    decide (synth ds (l.context (signature ds)) y q = some a) &&
    Replay.compare (program ds) x y w

/-- An admitted table loads, so confluence supplies a join for replay.
The typing plans may cast both endpoints to a non-normal common type. -/
theorem verifyEqual_iff :
    (∃ r p q w, verifyEqual ds l x y a r p q w = true) ↔ Checker.EqualAt ds l x y a := by
  simp only [verifyEqual, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨r,p,q,w,⟨⟨⟨ok,hr⟩,hp⟩,hq⟩,hw⟩
    have loaded := Mixed.loaded ok
    have v := (context_iff loaded l).mp ⟨r,hr⟩
    have g := Ready.ofValid v loaded
    exact ⟨ok,v,sound g hp,sound g hq,Replay.sound hw⟩
  · rintro ⟨ok,v,hx,hy,e⟩
    have loaded := Mixed.loaded ok
    obtain ⟨r,hr⟩ := (context_iff loaded l).mpr v
    obtain ⟨p,hp⟩ := complete loaded hx
    obtain ⟨q,hq⟩ := complete loaded hy
    obtain ⟨w,hw⟩ := Replay.complete (disjoint loaded) e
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
end Linea.Core.Mixed
