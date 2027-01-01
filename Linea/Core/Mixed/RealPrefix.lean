import Linea.Core.Mixed.Real
import Linea.Core.Mixed.GraphPrefix

/-! Extension preserves the actual interpretation, including every old
receiver code. Compare both tables at equal pass numbers, then use the
old table's stability to account for the extra passes in the larger one. -/
namespace Linea.Core.Mixed.Real
open Semantics GraphExtend
open Domain (D Val lam node)
open Operations (den)
variable {d e k n : Nat} (h : d ≤ e) {b : Bool}
  {cat : Catalog d} (extra : Catalog e) {j : Fin d} {u : Nat} {is : List (Intro d)}

private theorem layerCodeGrow {l : Layer d k}
    (ok : layerOK cat j b u is l = true) (v : Val (e+k)) (X : D) :
    layerCode (cat.map (Instance.grow h) ++ extra) none (l.grow h) v X =
      layerCode cat none l (restrict h v) X := by
  cases hit : resolve cat l.target with
  | none => rw [layerOK,hit] at ok; contradiction
  | some F =>
    have key : (F.grow h).key.level = F.key.level.castLE h := by
      obtain ⟨_,_,_,i,_,_,_,_,_⟩ := F
      cases i <;> rfl
    simp only [layerCode,layerId,Layer.grow,resolve_grow h cat extra _ hit,hit,key,
      MapGraph.actuals,List.map_map,Function.comp_def,GraphExtend.term]
    have eq : restrict h v (Slot.decl F.key.level) = v (Slot.decl (F.key.level.castLE h)) := by
      rw [restrict,Ren.extend,Slot.split_decl]
    rw [eq]
    cases l.selector <;> simp only [Option.map_none,Option.map_some,GraphExtend.term]

private theorem offerGrow {r : Result d b k}
    (ok : resultOK cat j u is r = true) (v : Val (e+k)) (X : D) :
    offer (cat.map (Instance.grow h) ++ extra) none (r.grow h) v X =
      offer cat none r (restrict h v) X := by
  induction r with
  | fixed a => exact GraphExtend.term h a v
  | direct i => exact congrArg (atArg _ X) (indexGrow h i v)
  | layer l => exact layerCodeGrow h extra (b := b) ok v X
  | request q a r ih =>
    rw [Result.grow,offer,offer,GraphExtend.term]
    apply congrArg (node .pi _)
    apply congrArg lam
    funext x
    rw [ih (Bool.and_eq_true_iff.mp ok).2,more]

/-- The carrier uses exactly the old vector of offers. A response layer
resolves in the prefix and so remains the same family under relocation. -/
theorem receiverInterpGrow {B : Receiver d} (ok : receiverOK cat B = true) (v : Val e) :
    receiverInterp (cat.map (Instance.grow h) ++ extra) (B.grow h) v =
      receiverInterp cat B (restrict (n := 0) h v) := by
  have good := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨id,key,k,ps,a,level,ms,roll,intros⟩ := B
  cases a <;> simp only [Receiver.grow,receiverInterp] <;> apply bindGrow <;> intro w
  all_goals
    apply congrArg (carrier _)
    apply congrArg Cuts.carrier
    funext X i
    simp only [offers,List.map_map,Function.comp_def,Method.grow,ext]
    apply congrArg vector
    apply List.map_congr_left
    intro m hm
    have valid := (Bool.and_eq_true_iff.mp (good m hm)).2
    erw [offerGrow h extra valid]
    first | rfl | erw [more]; rfl

variable {ds : Library d} {es : Library e}

/-- Old operation graphs agree under any two input codes that agree
on the relocated family and receiver levels. -/
theorem worldGrow (old : load ds = true) (full : load (relocate h ds ++ es) = true)
    {A : Val d} {C : Val e} (hc : Graph.CodesAgree h ds A C) :
    restrict (n := 0) h (world (relocate h ds ++ es) C) = world ds A := by
  funext i
  cases i using Slot.cases (d := d) (n := 0) with
  | l j => exact Fin.elim0 j
  | g j =>
    rw [restrict,Ren.extend,Slot.split_decl,pinned,pinned]
    exact Graph.globals_grow h old full hc j

theorem approxGrow (old : load ds = true) (full : load (relocate h ds ++ es) = true)
    (k : Nat) : Graph.CodesAgree h ds (approx ds k) (approx (relocate h ds ++ es) k) := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro a ha
    have level : Graph.typeLevel (a.grow h) = (Graph.typeLevel a).castLE h := by
      cases a with
      | data F =>
        obtain ⟨_,⟨_,_,_,i,_,_,_,_,_⟩⟩ := F
        cases i <;> rfl
      | codata B =>
        obtain ⟨_,_,_,_,i,_,_,_,_⟩ := B
        cases i <;> rfl
    have mem : a.grow h ∈ relocate h ds ++ es := List.mem_append_left _ (List.mem_map_of_mem ha)
    have cat : catalog (relocate h ds ++ es) =
        (catalog ds).map (Instance.grow h) ++ catalog es := by
      rw [← catalog_relocate]
      simp only [catalog,List.filterMap_append]
    rw [← level,pass full mem,pass old ha,cat]
    cases a with
    | data F =>
      rw [Block.grow,interpret,Instance.grow,interpGrow,worldGrow h old full ih]
      rfl
    | codata B =>
      rw [Block.grow,interpret,receiverInterpGrow h (catalog es) (receiver_formed old ha).1,
        worldGrow h old full ih]
      rfl

/-- Even a prospective data family outside the table has the same
interpretation in both worlds after equally many approximation passes. -/
theorem familyGrow (old : load ds = true) (full : load (relocate h ds ++ es) = true)
    (k : Nat) (F : Family d) :
    GraphBuild.interp (F.grow h) (world (relocate h ds ++ es) (approx (relocate h ds ++ es) k)) =
      GraphBuild.interp F (world ds (approx ds k)) := by
  rw [interpGrow,worldGrow h old full (approxGrow h old full k)]

include h in
theorem later (old : admit ds = true) {a : Block d} (ha : a ∈ ds) :
    approx ds e (Graph.typeLevel a) = codes ds (Graph.typeLevel a) := by
  induction h with
  | refl => rfl
  | step hk ih =>
    exact (fixedBelow old _ a ha (Nat.lt_of_lt_of_le (Graph.typeLevel a).isLt hk)).symm.trans ih

theorem codesAgree (old : admit ds = true) (full : load (relocate h ds ++ es) = true) :
    Graph.CodesAgree h ds (codes ds) (codes (relocate h ds ++ es)) :=
  fun a ha => (approxGrow h (loaded old) full e a ha).trans (later h old ha)

theorem coherent (old : admit ds = true) (full : admit (relocate h ds ++ es) = true) :
    restrict (n := 0) h (vals (relocate h ds ++ es)) = vals ds :=
  worldGrow h (loaded old) (loaded full) (codesAgree h old (loaded full))

/-- Local values can be arbitrary graphs. All declaration codes are
computed from the two admitted tables. -/
theorem openTerm (old : admit ds = true) (full : admit (relocate h ds ++ es) = true)
    (t : Term (d+n)) (locals : Val n) :
    den (t.grow h) (Slot.split locals (Graph.globals (relocate h ds ++ es)
      (codes (relocate h ds ++ es)))) =
    den t (Slot.split locals (Graph.globals ds (codes ds))) :=
  Graph.open_term h (loaded old) (loaded full) (codesAgree h old (loaded full)) t locals

theorem realizedExtension (old : admit ds = true) (full : admit (relocate h ds ++ es) = true) :
    Operations.Real (types (relocate h ds ++ es)) (vals (relocate h ds ++ es)) ∧
    Operations.Real (types ds) (restrict (n := 0) h (vals (relocate h ds ++ es))) := by
  rw [coherent h old full]
  exact ⟨real full,real old⟩

end Linea.Core.Mixed.Real
