import Linea.Core.Mixed.SpecBase
import Linea.Core.Scheme

/-! Symbolic sorting and smallness for a mixed table. In
`sortedSmall_sound` each method uses the receiver level as a bound,
including under its optional index and any request binders. -/
namespace Linea.Core.Mixed.Spec
open Scheme
variable {p n d k : Nat} {b : Bool}

/-- Check v ≤ u as max v u = u so path equalities can justify the bound. -/
private def fits (es : Equalities p) (v u : Level p) := es.equal (v.max u) u

private def typeOK (L : Labels p) (es : Equalities p) (Γ : Context n) (u : Nat)
    (a : Term n) : Bool :=
  match Expr.infer (fun j => Expr.read L (Γ j)) (Expr.read L a) with
  | some (.univ v) => fits es v (L u)
  | _ => false

private def resultOK (L : Labels p) (es : Equalities p) (cat : Catalog d)
    {k : Nat} (Γ : Context (d+k)) (u : Nat) : Result d b k → Bool
  | .fixed a => typeOK L es Γ u a
  | .direct _ => true
  | .layer l =>
    match resolve cat l.target with
    | some F => fits es (L F.universeLevel) (L u)
    | none => false
  | .request _ a r => typeOK L es Γ u a &&
      resultOK L es cat (k := k+1) (Context.push Γ a) u r

private def methodsOK (L : Labels p) (es : Equalities p) (cat : Catalog d)
    (Γ : Context (d+k)) (u : Nat) :
    (a : Option (Term (d+k))) → List (Method d a.isSome (depth k a.isSome)) → Bool
  | none, ms => ms.all fun m => resultOK L es cat Γ u m.result
  | some a, ms => typeOK L es Γ u a &&
      ms.all fun m => resultOK L es cat (k := k+1) (Context.push Γ a) u m.result

private def blockOK (L : Labels p) (es : Equalities p) (ds : Library d) : Block d → Bool
  | .data a =>
    a.family.annotations && a.family.erasedOK && Scheme.smallOK L (types ds) a.family es
  | .codata B =>
    methodsOK L es (catalog ds) (B.params.context (types ds)) B.level B.index B.methods

def sortedSmall (L : Labels p) (es : Equalities p) (ds : Library d) : Bool :=
  decide (∀ i, Scheme.rowsOK L (types ds) i = true) && ds.all (blockOK L es ds)

variable {L : Labels p} {es : Equalities p} {ρ : Val p} {cat : Catalog d} {ds : Library d}

private theorem fits_sound (facts : es.Hold ρ) {v u : Level p} (ok : fits es v u = true) :
    v.eval ρ ≤ u.eval ρ := by
  have e := Equalities.equal_sound facts ok
  rw [Level.eval] at e
  exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_eq e)

private theorem typeOK_sound (facts : es.Hold ρ) {Γ : Context n} {a : Term n} {u : Nat}
    (ok : typeOK L es Γ u a = true) :
    smallType (fun j => (Γ j).levels (assign L ρ)) (assign L ρ u)
      (a.levels (assign L ρ)) = true := by
  unfold typeOK at ok
  split at ok <;> try contradiction
  rename_i v hv
  rw [smallType, Scheme.inferred ρ hv]
  exact decide_eq_true (fits_sound facts ok)

private theorem push_levels (f : Nat → Nat) (Γ : Context n) (a : Term n) :
    Context.push (fun j => (Γ j).levels f) (a.levels f) =
      fun j => (Context.push Γ a j).levels f := by
  funext j
  cases j using Fin.cases <;>
    simp only [Context.push, Slot.cons_zero, Slot.cons_succ, Specialize.weaken]

private theorem resultOK_sound (facts : es.Hold ρ) (h : Stable (assign L ρ) cat)
    {Γ : Context (d+k)} {u : Nat} {r : Result d b k} (ok : resultOK L es cat Γ u r = true) :
    smallResult (cat.map (inst (assign L ρ))) (fun j => (Γ j).levels (assign L ρ))
      (assign L ρ u) (result (assign L ρ) r) = true := by
  induction r with
  | fixed a => exact typeOK_sound facts ok
  | direct => rfl
  | layer l =>
    rw [resultOK] at ok
    split at ok <;> try contradiction
    rename_i F hf
    rw [result, smallResult, layer, h.resolveAt hf]
    simp only [family_univ, decide_eq_true_iff]
    exact fits_sound facts ok
  | request q a r ih =>
    rw [resultOK, Bool.and_eq_true] at ok
    rw [result, smallResult, Bool.and_eq_true, push_levels _ Γ a]
    exact ⟨typeOK_sound facts ok.1, ih ok.2⟩

private theorem receiverSmall (facts : es.Hold ρ) (h : Stable (assign L ρ) (catalog ds))
    {B : Receiver d} (ok : blockOK L es ds (.codata B) = true) :
    smallReceiver ((catalog ds).map (inst (assign L ρ))) (fun j => (types ds j).levels (assign L ρ))
      (receiver (assign L ρ) B) = true := by
  obtain ⟨id, key, k, params, ix, u, ms, roll, intros⟩ := B
  cases ix <;>
    simp only [blockOK, methodsOK, smallReceiver, receiver, smallMethods, Specialize.context,
      List.all_map, Function.comp_def, method, Bool.and_eq_true, List.all_eq_true] at ok ⊢
  · exact fun m hm => resultOK_sound facts h (ok m hm)
  · rename_i ix
    rw [push_levels _ (params.context (types ds)) ix]
    exact ⟨typeOK_sound facts ok.1, fun m hm => resultOK_sound facts h (ok.2 m hm)⟩

theorem sortedSmall_sound (facts : es.Hold ρ)
    (h : Stable (assign L ρ) (catalog ds))
    (md : ∀ D ∈ (catalog ds).map Instance.family, (Specialize.family (assign L ρ) D).modesOK = true)
    (ty : types (table (assign L ρ) ds) = fun i => (types ds i).levels (assign L ρ))
    (ok : sortedSmall L es ds = true) :
    (∀ i, Families.sorted (types (table (assign L ρ) ds)) i = true) ∧
    (∀ B, Block.codata B ∈ ds → smallReceiver (catalog (table (assign L ρ) ds))
      (types (table (assign L ρ) ds)) (receiver (assign L ρ) B) = true) ∧
    (table (assign L ρ) ds).all (admissible (types (table (assign L ρ) ds))) = true := by
  rw [sortedSmall, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true] at ok
  rw [ty, catalog_table]
  refine ⟨fun i => rowsOK_sound ρ (ok.1 i), fun B hb => receiverSmall facts h (ok.2 _ hb), ?_⟩
  apply List.all_eq_true.mpr
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  cases a with
  | codata => rfl
  | data a =>
    have mem : a ∈ catalog ds := List.mem_filterMap.mpr ⟨_, ha, rfl⟩
    have good := ok.2 _ ha
    rw [blockOK, Bool.and_eq_true, Bool.and_eq_true] at good
    simp only [block, inst, admissible, Specialize.annotations, Specialize.erased, Bool.and_eq_true]
    exact ⟨⟨good.1, smallOK_sound facts good.2⟩, md _ (List.mem_map_of_mem mem)⟩

end Linea.Core.Mixed.Spec
