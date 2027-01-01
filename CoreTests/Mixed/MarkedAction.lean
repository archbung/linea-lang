import CoreTests.Mixed.MarkedModel

/-! Apply the generated elimination to a visible Pair and a neutral
input. Both fields have the same syntax for their type. Only the
second field should receive the callback. -/
namespace Linea.Core.Mixed.Marked.PairActionTests
open PairTests
open PairModel

private abbrev T (n : Nat) := Term (16+n)
private def X : FamilyAt 16 2 := fun _ _ => StronglyNormalizing (program ds)
private def ident : T 2 := .lam .one (.univ 0) (.var 0)

private def pairHead {n} (i : Fin 16) : T n :=
  .app .zero (.app .zero (key i).term (.univ 0)) (.univ 0)
private def make {n} (a x : T n) : T n := .app .one (.app .one (pairHead 4) a) x
private def input : T 2 := make (.var 1) (.var 0)
private def mapped (g : T 2) : T 2 := make (.var 1) (.app .one g (.var 0))

private def method (g : T 2) : T 2 := .lam .one (.univ 0) (.lam .one (.univ 0)
  (@make 4 (.var 1) (.app .one g.weaken.weaken (.var 0))))
private def emitted (g x : T 2) : T 2 :=
  let motive := Term.lam .zero (@pairHead 2 3) (@pairHead 3 3)
  .app .one (.app .one (.app .zero (pairHead 5) motive) (method g)) x

private theorem path : Steps (program ds) (emitted ident input) (mapped ident) := by
  have iota : Step (program ds) (n := 2) (emitted ident input)
      (.app .one (.app .one (method ident) (.var 1)) (.var 0)) := .root (by decide +kernel)
  exact .snoc (.snoc (.snoc .nil iota) (.appL .beta)) .beta

private theorem dupPath : Steps (program ds) (emitted Example.callback input)
    (make (.var 1) Example.dup) := by
  have iota : Step (program ds) (n := 2) (emitted Example.callback input)
      (.app .one (.app .one (method Example.callback) (.var 1)) (.var 0)) :=
    .root (by decide +kernel)
  exact .snoc (.snoc (.snoc (.snoc .nil iota) (.appL .beta)) .beta) (.appR .beta)

private abbrev I : Indices 16 2 := Example.unindexed 16 2
private def generated (g x : T 2) :=
  layerAction false (catalog ds) 0 pairRef s (.univ 0) (.univ 0) g x = some (emitted g x)

private theorem callback : Callback M I (.univ 0) ident X := by
  intro m r _ i e x hx
  cases e
  have sx := (M.cand (n := m) formU).sn hx
  exact snCandidate.beta (M.sn formU) (snCandidate.loc (d := 16) (n := m+1) 0) sx sx

private theorem supplied : M.Comp input (pairRef.apply D s (.univ 0)) := by
  have good : Good (program ds) I (full M (.univ 0)) := by
    apply goodFull
    intro m r _ i e
    cases e
    exact formU
  apply (layerFull layerForm).mp
  apply layerIntro (a := ctor) (ys := [(.one,.var 1),(.one,.var 0)])
    PairModel.loaded layerForm good (.head _) marked
  · have c := M.cand (n := 2) formU
    exact ⟨rfl,c.loc 1,rfl,c.loc 0,.refl _⟩
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    · exact snCandidate.loc (d := 16) (n := 2) 1
    · exact snCandidate.loc (d := 16) (n := 2) 0

private theorem check {g x : T 2} (cb : Callback M I (.univ 0) g X)
    (hx : M.Comp x (pairRef.apply D s (.univ 0))) (gen : generated g x) :
    layer M X false pairRef D s (.univ 0) (emitted g x) :=
  layerAction_act (u := 0) (v := 0) PairModel.loaded rfl rfl (by decide +kernel)
    layerForm layerForm goodSN cb hx gen

theorem visible : generated ident input ∧
    layer M X false pairRef D s (.univ 0) (emitted ident input) ∧
    Steps (program ds) (emitted ident input) (mapped ident) := by
  have gen : generated ident input := by unfold generated; decide +kernel
  exact ⟨gen,check callback supplied gen,path⟩

theorem neutral : generated ident (.var 0) ∧
    layer M X false pairRef D s (.univ 0) (emitted ident (.var 0)) := by
  have gen : generated ident (.var 0) := by unfold generated; decide +kernel
  exact ⟨gen,check callback ((M.cand layerForm.form).loc 0) gen⟩

private theorem exampleCallback : Callback M I (.univ 0) Example.callback X := by
  intro m r hr i e x hx
  cases e
  exact (Example.sameSyntax (program ds) 2).2.2.1 r hr none rfl x (compU.mp hx)

-- At identical syntax the second field passes the normalizing test
-- but fails ordinary function membership. This callback is untyped.
theorem different : generated Example.callback input ∧
    layer M X false pairRef D s (.univ 0) (emitted Example.callback input) ∧
    ¬ layer M (full M (.univ 0)) false pairRef D s (.univ 0)
      (emitted Example.callback input) := by
  have gen : generated Example.callback input := by unfold generated; decide +kernel
  refine ⟨gen,check exampleCallback supplied gen,?_⟩
  intro h
  have fields := h.2 ctor [(.zero,.univ 0),(.zero,.univ 0),(.one,.var 1),(.one,Example.dup)]
    rfl rfl dupPath row marked
  exact Example.fails (n := 2) (ds := program ds) (compU.mp fields.2.2.2.1)

end Linea.Core.Mixed.Marked.PairActionTests
