import Linea.Core.Mixed.Marked
import Linea.Core.Mixed.MarkedExample
import CoreTests.Mixed.Pair

/-! Use the direct method of the admitted Pair table. The one-type
interpretation distinguishes predicates at fixed syntax. This is a
candidate test, independent of typing the example callback. -/
namespace Linea.Core.Mixed.PairTests
open Marked Marked.Example

private def direct : Result 16 false 1 := .direct .none
private def seed : Intro 16 := ⟨key 14,0⟩

private def maps (X : FamilyAt 16 0) : Prop :=
  ∀ {m} (r : Ren (16+0) (16+m)), LocalRen r → ∀ x : Term (16+m),
    tested (program ds) x →
    ∃ y, action (catalog ds) seed.level direct
      (Dispatch.parameters 1 []) (.univ 0) (.univ 0) (Marked.Example.callback.rename r) x = some y ∧
      resultAt (oneType (program ds)) none (FamilyAt.move X r)
        (.univ 0) (Dispatch.parameters 1 []) direct y

example : (source (.layer pairRef)).methods[2].result = direct ∧
    maps (fun _ _ => Marked.StronglyNormalizing (program ds)) ∧
    ¬ maps (full (oneType (program ds)) (.univ 0)) := by
  have ok : load ds = true := by decide +kernel
  have valid : resultOK (catalog ds) (key 9).level 0 (source (.layer pairRef)).intros direct =
      true := rfl
  have hi : seed ∈ (source (.layer pairRef)).intros := .head _
  obtain ⟨_,good,cb,fail⟩ := sameSyntax (program ds) 0
  refine ⟨rfl,?_,?_⟩
  · intro m r hr x h
    refine ⟨.app .one (Marked.Example.callback.rename r) x,rfl,?_⟩
    exact actionAt (S := .univ 0) (g := Marked.Example.callback.rename r) (x := x) ok valid hi
      ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ (good.move hr) (cb.move hr) h rfl
  · intro fullMap
    apply fail
    intro m r hr i e x h
    cases e
    obtain ⟨y,eq,out⟩ := fullMap r hr x h
    cases Option.some.inj eq
    exact out

end Linea.Core.Mixed.PairTests
