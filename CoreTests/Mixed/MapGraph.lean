import CoreTests.Mixed.Indexed
import CoreTests.Mixed.Pair
import Linea.Core.Mixed.GraphObservation
import Linea.Core.Mixed.MapGraphRows

/-! Use the generated indexed request and the two-level Pair. Graph
arguments are arbitrary, including the empty offer and continuations
carrying a token that no application can observe. -/
namespace Linea.Core.Mixed
open Semantics Domain Operations MapGraph

namespace IndexedTests

private def mode : Intro 23 := ⟨key 22, 0⟩
private def B := receiver (.var 0)
private def result := (ask (.var 0)).result
private def ref : Layer 23 3 := ⟨responseId, 0, 2, [.var 2, .var 1], some (.var 0)⟩
private def input (i : Nat) (k : D) :=
  pair (node .s (atom .z) emp) (pair (atom .refl) (tag i (pack [k])))
private def mappedReply (e : Val (23+2)) (g k : D) :=
  lam fun a => app (app g (app (app (e 1) (e 0)) a)) (app k a)

private theorem loadedTable : load table = true := by decide +kernel

private theorem closed (e : Val (23+2)) (S g x m h : D) (hit : app x m = input 0 h) :
    app (act (catalog table) 0 result e S g x) m = input 0 h := by
  unfold result ask
  dsimp only
  rw [request_apply, hit]
  exact layer_tag (ordered loadedTable) (l := ref) (v := 0) (u := 0) (b := true)
    (F := response successor) (T := response successor) (i := 0)
    (a := ⟨key 16, .field .one doneKey.term (.result (.atTerm (key 5).term))⟩)
    (t := ⟨key 16, .field .one doneKey.term (.result (.atTerm (key 5).term))⟩)
    (row := .field .one doneKey.term (.result (.atTerm (key 5).term)))
    rfl rfl (by decide +kernel) rfl rfl rfl (push e m) S g
    (x := input 0 h) (p := pack [h]) rfl

private def readCtor : (response successor).Ctor :=
  ⟨key 17, .field .one (.pi .one answerKey.term (.app .zero (.var 1) successor))
      (.result (.atTerm (key 6).term))⟩

private theorem read (e : Val (23+2)) (S g x m k : D) (hit : app x m = input 1 k) :
    app (act (catalog table) 0 result e S g x) m = input 1 (mappedReply e g k) := by
  unfold result ask
  dsimp only
  rw [request_apply, hit]
  exact layer_tag (ordered loadedTable) (l := ref) (v := 0) (u := 0) (b := true)
    (F := response successor) (T := response successor) (i := 1) (a := readCtor) (t := readCtor)
    (row := .child .one (.bind .one answerKey.term (.direct (.atTerm successor)))
      (.result (.atTerm (key 6).term)))
    rfl rfl (by decide +kernel) rfl rfl (by
      unfold mark
      simp only [readCtor, markFields, position.eq_def]
      rfl) (push e m) S g
    (x := input 1 k) (p := pack [k]) rfl

/-- A free request can select either result. Neither the constructor
nor the reply index may be inferred from the selector's syntax. -/
example : ∃ t, template (catalog table) B result mode = some t ∧
    ∀ (codes : Val 23) (e : Val (23+2)), Graph.Pinned table codes e →
    ∀ S g x m, let y := app (den t (push (push (push e S) g) x)) m
    (app x m = emp → y = emp) ∧
    (∀ h, app x m = input 0 h → y = input 0 h) ∧
    (∀ k, app x m = input 1 k → y = input 1 (mappedReply e g k)) := by
  have ok := (receiver_formed loadedTable (D := B) (by exact .tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))).1
  have hm : ask (.var 0) ∈ B.methods := .head _
  have hi : mode ∈ B.intros := .head _
  obtain ⟨t,ht⟩ := template_total ok hm hi
  refine ⟨t,ht,?_⟩
  intro codes e pin S g x m
  dsimp only
  erw [template_eq ok hm hi ht (pin.data loadedTable) S g x]
  refine ⟨?_, closed e S g x m, read e S g x m⟩
  intro h
  change app (act (catalog table) 0 result e S g x) m = emp
  unfold result ask
  dsimp only
  rw [request_apply, h]
  exact layer_empty _ _ _ _ _ _ _

private def extra (k : D) : D := fun t => k t ∨ atom .refl t

private def identity : D := lam fun _ => lam fun z => z

/-- Mapping with an indexed identity gives the same application at
every reply. Rolling preserves the extra token as well. -/
example (e : Val (23+2)) (S m k : D) :
    let offer := lam fun _ => input 1 (extra k)
    let saved := app (feed (Graph.observer B 0) [emp,emp])
      (feed (Graph.roll B) [emp,emp,offer])
    let rebuilt := app (act (catalog table) 0 result e S identity offer) m
    saved = offer ∧ rebuilt ≠ app saved m ∧
      ∀ a, app (mappedReply e identity (extra k)) a = app (extra k) a ∧
        app (extra k) a = app k a := by
  intro offer saved rebuilt
  have exactStore : saved = offer := by
    unfold saved
    rw [Graph.feed_roll B _ (by rfl)]
    change app (feed (Operations.discard 2 (lam fun w => Graph.project 0 (L w))) [emp,emp])
      (Graph.store (pack [offer])) = offer
    erw [discarded [emp,emp], beta (Graph.project_cont 0 Cont.id.l)]
    rfl
  have hit : app offer m = input 1 (extra k) := beta (.cst _) _
  refine ⟨exactStore, ?_, ?_⟩
  · unfold rebuilt
    rw [exactStore, read e S identity offer m _ hit, hit]
    intro eq
    have bad : mappedReply e identity (extra k) = extra k :=
      congrArg (fun x => L (R (R (R (R x))))) eq
    exact (congrFun bad (.mark .refl)).mpr (.inr rfl)
  · intro a
    constructor
    · unfold mappedReply
      rw [beta (((Cont.cst identity).ap ((Cont.cst _).ap .id)).ap ((Cont.cst _).ap .id))]
      unfold identity
      rw [beta (.cst _), beta .id]
    · funext t
      simp [app, extra, atom, node]

end IndexedTests

namespace PairTests

/-- From level one to zero. The first projection is forwarded, the
second consumes the callback, even when their values coincide. -/
example (e : Val (16+1)) (S g x y : D) :
    let input := make (pair 6 7 8 1 false).ctors[0].fields 0 (pack [x,y])
    layer false (catalog ds) 1 pairRef e S g input =
      make (pair 3 4 5 0 false).ctors[0].fields 0 (pack [x, app g y]) := by
  intro input
  exact layer_tag (ds := ds) (by decide +kernel) (l := pairRef) (v := 1) (u := 0) (b := false)
    (F := pair 6 7 8 1 false) (T := pair 3 4 5 0 false) (i := 0)
    (a := (pair 6 7 8 1 false).ctors[0]) (t := (pair 3 4 5 0 false).ctors[0])
    (row := .field .one (.var 1) (.child .one (.direct .none) (.result .none)))
    rfl rfl (by decide +kernel) rfl rfl (by
      unfold mark
      simp only [pair, List.getElem_cons_zero, Bool.false_eq_true, ite_false,
        markFields, position.eq_def]
      rfl) e S g (x := input) (p := pack [x,y]) rfl

end PairTests
end Linea.Core.Mixed
