import Linea.Core

/-! Two controls for computability on raw terms. The declaration is admitted.
The deliberately ill-typed method says nothing about normalization of typed terms. -/
namespace PartialEliminatorTests
open Linea.Core
open Mixed.Marked (Domain Codomain FunctionAt)
open Linea.Core.Mixed.Marked (Normal StronglyNormalizing)

def unit : Family 3 :=
  ⟨⟨0,0⟩, 0, .nil, none, 0, [⟨⟨1,1⟩, .result .none⟩], ⟨2,2⟩, .one, []⟩
def ds : Library 3 := Library.ofFamilies [unit]
#guard ds.admit

abbrev T := Term (3+0)
def star : T := .var (Slot.decl 1)
def delta : T := .lam .many (.univ 0) (.app .many (.var 0) (.var 0))
def op : T := .app .one (.app .zero unit.elim.term (.univ 0)) delta
def call : T := .app .many (.app .one op star) delta

private def stops {n} (t : Term (3+n)) : Bool :=
  match Mixed.Marked.reductionCase ds.program t with
  | .done _ => true
  | .next .. => false

private theorem normal {n} {t : Term (3+n)} (h : stops t = true) : Normal ds.program t := by
  unfold stops at h
  cases e : Mixed.Marked.reductionCase ds.program t with
  | done p => exact p
  | next _ _ => simp [e] at h

private theorem no_cycle {t : T} (loop : Mixed.Step ds.program t t) : ¬ StronglyNormalizing ds.program t := by
  intro sn
  induction sn with
  | intro t _ ih => exact ih _ loop loop

/-- Testing every reachable lambda imposes no obligation on this operator.
Both supplied arguments are normal. Dispatch still exposes a β loop. -/
theorem partial_head :
    Normal ds.program op ∧ (∀ q a b, ¬ Mixed.Steps ds.program op (.lam q a b)) ∧
    Normal ds.program star ∧ Normal ds.program delta ∧ ¬ StronglyNormalizing ds.program call := by
  have h : Normal ds.program op := normal (by decide +kernel)
  refine ⟨h, fun _ _ _ p => ?_, normal (by decide +kernel), normal (by decide +kernel), ?_⟩
  · cases h.stop p
  · have fire : Mixed.Step ds.program (.app .one op star) delta := .root (by decide +kernel)
    have loop : Mixed.Step ds.program (.app .many delta delta) (.app .many delta delta) := .beta
    exact fun sn => no_cycle loop (Acc.inv sn (.appL fire))

private def inputs : Domain 3 0 := fun _ => StronglyNormalizing ds.program
private def outputs : Codomain 3 0 := fun _ _ =>
  FunctionAt ds.program .many (fun _ => StronglyNormalizing ds.program)
    (fun _ _ => StronglyNormalizing ds.program)

private theorem sn_of_normal {t : T} (h : Normal ds.program t) : StronglyNormalizing ds.program t :=
  .intro _ fun _ s => (h s).elim

/-- The action test rejects the operator even though the lambda test
is vacuous. Applying first to Star and then to delta would force the loop
to be accessible. -/
theorem fails_action : ¬ FunctionAt ds.program .one inputs outputs op := by
  intro h
  have f := FunctionAt.apply op h (x := star) (sn_of_normal partial_head.2.2.1)
  exact partial_head.2.2.2.2 (FunctionAt.apply _ f (x := delta)
    (sn_of_normal partial_head.2.2.2.1))

def localCall : Term (3+1) :=
  .app .many (.app .one (.app .one (.app .zero (.var 0) (.univ 0)) delta.weaken)
    star.weaken) delta.weaken

def expose : Ren (3+1) (3+0) :=
  Slot.split (fun _ => Slot.decl unit.elim.level) Slot.decl

/-- A map fixing all declarations can send a local to an eliminator.
Transporting raw accessibility needs a stronger renaming hypothesis. -/
theorem fixed_insufficient :
    Ren.Fixed (d := 3) (n := 1) (m := 0) expose ∧ Normal ds.program localCall ∧
    ¬ StronglyNormalizing ds.program (localCall.rename expose) := by
  refine ⟨fun c => Slot.split_decl _ _ c, normal (by decide +kernel), ?_⟩
  rw [show localCall.rename expose = call by decide +kernel]
  exact partial_head.2.2.2.2

end PartialEliminatorTests
