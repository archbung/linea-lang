import Linea.Core.Mixed.MarkedFamily

/-! A small candidate example. Both occurrences of the carrier are
syntactically identical. The callback produces a normal lambda that
fails a stronger test when applied. No typing claim is made for it. -/
namespace Linea.Core.Mixed.Marked.Example
variable {d n : Nat} {ds : Program d}

def tested (ds : Program d) : Pred (d+n) :=
  FunctionAt ds .one (fun _ => StronglyNormalizing ds)
    (fun _ _ => StronglyNormalizing ds)

private theorem testedCandidate : Candidate (n := n) ds (tested ds) :=
  functionCandidate (fun _ _ => snCandidate) (fun _ _ _ _ => snCandidate)
    (fun _ _ _ _ _ _ => rfl)

private theorem snU : StronglyNormalizing (n := n) ds (.univ 0) := by
  refine Acc.intro _ fun y h => ?_
  cases h with | root => contradiction

/-- Just the one formed type used in the example. Its interpretation
tests applications to every normalizing argument. -/
def oneType (ds : Program d) : Ordinary ds where
  Form A := A = .univ 0
  Comp x _ := tested ds x
  sn := by intro n A e; cases e; exact snU
  cand := fun _ => testedCandidate
  move := by intro n m r A _ e; cases e; rfl
  rename := by
    intro n m r x _ hr hx
    refine ⟨hr.sn hx.1, ?_⟩
    intro l s hs y hy
    rw [Term.rename_rename]
    exact hx.2 _ (compose (r := r) (s := s) hr hs) y hy
  conv := fun hx _ => hx
  pi := by intro n q A x B e; contradiction

def dup : Term n :=
  .lam .one (.univ 0) (.app .one (.var 0) (.var 0))

private theorem snDup : StronglyNormalizing (n := n) ds dup := by
  refine snLam .one snU (snCandidate.expand (.app (.loc 0)) ?_)
  intro y s
  cases s with
  | root h => contradiction
  | appL h | appR h => cases h with | root => contradiction

theorem fails : ¬ tested (n := n) ds dup := by
  intro h
  have sn := FunctionAt.apply _ h snDup
  have stop {t : Term (d+n)} (p : StronglyNormalizing ds t) : ¬ Step ds t t := by
    induction p with
    | intro t _ ih => exact fun s => ih _ s s
  exact stop sn .beta

def callback : Term n := .lam .one (.univ 0) dup
def unindexed (d n : Nat) : Indices d n := fun _ i => i = none

theorem sameSyntax (ds : Program d) (n : Nat) :
    Good ds (unindexed d n) (full (oneType ds) (.univ 0)) ∧
    Good ds (unindexed d n) (fun _ _ => StronglyNormalizing ds) ∧
    Callback (oneType ds) (unindexed d n) (.univ 0) callback
      (fun _ _ => StronglyNormalizing ds) ∧
    ¬ Callback (oneType ds) (unindexed d n) (.univ 0) callback
      (full (oneType ds) (.univ 0)) := by
  refine ⟨goodFull ?_, goodSN, ?_, ?_⟩
  · intro m r _ i hi
    cases hi
    rfl
  · intro m r _ i hi x hx
    cases hi
    exact snCandidate.beta snU snDup hx.1 snDup
  · intro h
    have out := h (m := n+1) Fin.succ LocalRen.weaken none rfl _ (testedCandidate.loc 0)
    exact fails (testedCandidate.down out (.snoc .nil .beta))

end Linea.Core.Mixed.Marked.Example
