import Linea.Core.Mixed.NormResultTransfer
import Linea.Core.Mixed.NormResultHeader
import Linea.Core.Mixed.NormResultRows
import Linea.Core.Mixed.NormDispatchLayer
import Linea.Core.Mixed.NormDispatchForm

/-! Coverage is available before the receiver slot is interpreted.
Ordinary formation additionally uses a computable carrier and the
data interpretation for each earlier family. -/
namespace Linea.Core.Mixed.Marked
open Dispatch (parameters)
variable {d k n : Nat} {ds : Library d} {M : Atoms ds} {B : Receiver d} {L : Layer d k}
  {e : Subst (d+k) (d+n)} {ps : Parameters d k} {R A : Term (d+k)} {J : Term (d+n)}

def MethodFacts (M : Atoms ds) (B : Receiver d) (R J : Term (d+n))
    (e : Subst (d+k) (d+n)) (res : Result d B.index.isSome k) : Prop :=
  ResultCover (actual M) (fun {_} => G M (· < B.level))
    (indexDomain M B.index.isSome J) R e res ∧
  (∀ (_reads : ∀ D, Declared ds D → D.key.level.val < B.key.level.val → Reads M D)
     (v : Option Nat), (∀ u, v = some u → ∃ a ∈ B.intros, a.level = u) →
    ∀ S, Comp M S (seedTy B.index.isSome J (v.getD B.level)) →
    ResultForm (actual M) v (indexDomain M B.index.isSome J) S e res)

private theorem layerRows {T : Family d}
    (ok : admit ds = true) (target : resolve (catalog ds) L.target = some T)
    (le : T.universeLevel ≤ B.level)
    (len : L.args.length + 1 = T.arity) (bound : L.carrier < T.arity)
    (ctx : Scoped M (T.arity - 1 - L.carrier) (fixedSlot L.carrier T.arity)
      (allowed (fun j => j.val < T.key.level.val)) (T.params.context (types ds))
      (parameters T.arity (L.actuals e (R.subst e))) B.index.isSome J)
    (S : Term (d+n)) (v : Nat) (a : T.Ctor) (ha : a ∈ T.ctors)
    (row : ResponseRow d T.index.isSome B.index.isSome T.arity)
    (hm : mark B.index.isSome L.carrier T a = some row) :
    RowCover (actual M) (fun {_} => G M (· < B.level))
      (indexDomain M B.index.isSome J) row (parameters T.arity (L.actuals e S)) ∧
    (Comp M S (seedTy B.index.isSome J v) →
      RowForm (actual M) (indexDomain M B.index.isSome J) S row
        (parameters T.arity (L.actuals e S))) := by
  obtain ⟨_,_,hm⟩ := Option.bind_eq_some_iff.mp hm
  obtain ⟨a,h,rfl⟩ := Option.map_eq_some_iff.mp target
  have mem := List.mem_of_find?_eq_some h
  exact rowFacts hm (Mixed.Real.body_level ok mem ha) le (Mixed.Real.independent ok mem ha)
    ctx (Layer.actual_pair len bound e (R.subst e) S).1

theorem layerFacts (ok : admit ds = true) (hb : Block.codata B ∈ ds)
    (prior : Prior M B.key.level) (fixed : Fixed e) (fit : ParamComp M ps e)
    (need : Mixed.Real.Needs B (.layer L))
    (good : layerOK (catalog ds) B.key.level B.index.isSome B.level B.intros L = true)
    (bound : smallResult (catalog ds) (ps.context (types ds)) B.level
      (.layer (indexed := B.index.isSome) L) = true)
    (head : ∀ a, Literal.Derives d (ps.context (types ds)) R a →
      a.subst e = seedTy B.index.isSome J B.level)
    (form : Literal.Derives d (ps.context (types ds))
      (resultType (catalog ds) none R Term.var (.layer (indexed := B.index.isSome) L)) A) :
    MethodFacts M B (R.subst e) J e (.layer L) := by
  have okB := (receiver_formed (loaded ok) hb).1
  have site := good
  unfold layerOK at good
  split at good <;> try contradiction
  rename_i T target
  simp only [Bool.and_eq_true,List.all_eq_true] at good
  have len := Nat.eq_of_beq_eq_true good.1.1.1.1.2
  have sel := beq_iff_eq.mp good.1.1.1.2
  have lt := Mixed.Real.layer_before okB need T target
  rw [smallResult,target] at bound
  have le := of_decide_eq_true bound
  have pair (i) (hi : i ∈ B.intros) :
      ∃ D, resolve (catalog ds) (L.source i.level) = some D ∧
        aligned B.index.isSome L.carrier D T i.level B.level = true := by
    have h := good.2 i hi
    split at h <;> try contradiction
    exact ⟨_,by assumption,h⟩
  obtain ⟨i,hi⟩ := Mixed.Real.has_intro okB
  obtain ⟨_,_,alignment⟩ := pair i hi
  have same := selfPair (Layer.matching alignment)
  have ctx := scopeAt ok prior fixed fit site head form target lt len same.bound
  have rows := layerRows ok target le len same.bound ctx
  have marks : ∀ t ∈ T.ctors, ∃ row, mark B.index.isSome L.carrier T t = some row :=
    fun t ht => Option.isSome_iff_exists.mp ((aligned_marks alignment).2 t ht)
  constructor
  · intro D resolved
    cases Option.some.inj (target.symm.trans resolved)
    exact fun a ha row hm => (rows _ B.level a ha row hm).1
  · intro reads v hv S hS
    obtain ⟨D,resolved,before,matching,marked,params⟩ :
        ∃ D, resolve (catalog ds) (match v with | none => L.target | some u => L.source u) = some D ∧
          D.key.level.val < B.key.level.val ∧ Layer.Match L.carrier D T ∧
          (∀ a ∈ D.ctors, ∃ row, mark B.index.isSome L.carrier D a = some row) ∧
          ParamComp M D.params (parameters D.arity (L.actuals e S)) := by
      cases v with
      | none => exact ⟨T,target,lt,same,marks,targetParams alignment len ctx hS⟩
      | some v =>
        obtain ⟨j,hj,rfl⟩ := hv v rfl
        obtain ⟨D,hd,h⟩ := pair j hj
        exact ⟨D,hd,sourceBefore okB need hj hd,Layer.matching h,
          fun a ha => Option.isSome_iff_exists.mp ((aligned_marks h).1 a ha),
          sourceParams h len ctx hS⟩
    have hd := declaredResolve resolved
    have lenD := len.trans matching.arity
    have selD := pairSelector matching sel
    obtain ⟨formed,index⟩ :=
      layerOrdinary ok prior fixed fit site form target resolved before len sel matching params
    exact ⟨D,resolved,hd,formed,index,matching.bound,lenD,selD,marked,
      transferRows matching marks (fun a ha row hm => (rows S _ a ha row hm).2 hS),
      layerRead hd (reads D hd before) params lenD selD marked⟩

end Linea.Core.Mixed.Marked
