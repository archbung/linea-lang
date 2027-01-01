import Linea.Core.Mixed.SemanticRowParams

/-! Decode an earlier data family as a response at each depth. The
same tag and payload witness every depth. For a seed family the field
bound can be raised semantically while the receiver stays at its own
declared level. -/
namespace Linea.Core.Mixed.Real
open Semantics Domain Operations Rows
variable {d k n u : Nat} {ds : Library d} {B : Receiver d} {l : Layer d k}
  {e : Val (d+k)} {v : Val (d+B.arity)} {w : Val d} {Γ : Context (d+k)}
  {R : Term (d+k)} {F T : Family d} {S g x : D} {X : D → D} {i : Intro d}

namespace Rows

structure Resolved (ds : Library d) (B : Receiver d) (l : Layer d k)
    (i : Intro d) (F T : Family d) : Prop where
  target : resolve (catalog ds) l.target = some T
  source : resolve (catalog ds) (l.source i.level) = some F
  matchFT : aligned B.index.isSome l.carrier F T i.level B.level = true
  len : l.args.length + 1 = T.arity
  idx : l.selector.isSome = T.index.isSome
  le : T.universeLevel ≤ B.level

theorem resolveAt (site : LayerSite ds B l e v w Γ R) (hi : i ∈ B.intros) :
    ∃ F T, Resolved ds B l i F T := by
  have h := site.validLayer
  unfold layerOK at h
  split at h <;> try contradiction
  rename_i T target
  simp only [Bool.and_eq_true,List.all_eq_true] at h
  have pair := h.2 _ hi
  split at pair <;> try contradiction
  rename_i F source
  have hu := site.bound
  rw [smallResult,target] at hu
  exact ⟨F,T,target,source,pair,Nat.eq_of_beq_eq_true h.1.1.1.1.2,
    beq_iff_eq.mp h.1.1.1.2,of_decide_eq_true hu⟩

def All (b : Bool) (J : D) (l : Layer d k) (T : Family d)
    (e : Val (d+k)) (A S : D) (Y : D → D) (u : Nat) :=
  ∀ t ∈ T.ctors, ∃ row, mark b l.carrier T t = some row ∧
    Facts J Y (MapGraph.params T.arity l e A) (MapGraph.params T.arity l e S) t.fields row u

theorem describe (site : LayerSite ds B l e v w Γ R) (pair : Resolved ds B l i F T)
    (le : B.level ≤ u) (read : ∀ j, valid B.index v j → atArg B.index.isSome S j = X j)
    (hu : ∀ j, valid B.index v j → H (X j) (atom (.u u))) :
    All B.index.isSome (domain B.index v) l T e (den R e) S X u := by
  have m := Layer.matching pair.matchFT
  have lt : l.carrier < T.arity := m.arity.symm ▸ m.bound
  have ctx := scopeAt site pair.target pair.len lt
  have rep := replace pair.len lt e (den R e) S
    (J := domain B.index v) (fun j hj => read j (valid_iff.mp hj))
  intro t ht
  obtain ⟨row,marked⟩ := Option.isSome_iff_exists.mp ((aligned_marks pair.matchFT).2 t ht)
  refine ⟨row,marked,?_⟩
  obtain ⟨_,_,hm⟩ := Option.bind_eq_some_iff.mp marked
  have small : SmallAt B.index.isSome (domain B.index v) u X :=
    fun j hj => hu j (valid_iff.mp hj)
  have bound := Nat.le_trans pair.le le
  obtain ⟨a,ha,eq⟩ := Option.map_eq_some_iff.mp pair.target
  subst T
  have mem := List.mem_of_find?_eq_some ha
  exact facts hm (body_level site.ok mem ht) bound (independent site.ok mem ht) ctx rep small

theorem describeTarget (site : LayerSite ds B l e v w Γ R) (pair : Resolved ds B l i F T)
    (hc : Cont X) (hX : ∀ j, valid B.index v j → H (X j) (atom (.u B.level))) :
    All B.index.isSome (domain B.index v) l T e (den R e)
      (carrier B.index.isSome X) X B.level :=
  describe site pair (Nat.le_refl _) (fun _ hj => at_carrier hc hj) hX

variable {b : Bool} {J A : D}

theorem All.small (h : All b J l T e A S X u) :
    GraphCode.Small u T.ctors (MapGraph.params T.arity l e S) := by
  intro t ht
  obtain ⟨_,_,info⟩ := h t ht
  exact info.small

def Tagged (b : Bool) (J : D) (l : Layer d k) (T : Family d)
    (e : Val (d+k)) (A : D) (X : D → D) (x : D) :=
  ∃ (t : T.Ctor), ∃ j p row, T.ctors[j]? = some t ∧ mark b l.carrier T t = some row ∧
    RowH J X row (MapGraph.params T.arity l e A) (select l e) p ∧ x = make t.fields j p

theorem All.decode (h : All b J l T e A S X u) (x : D) :
    H x (GraphCode.code T.ctors (MapGraph.params T.arity l e S) (select l e)) ↔
      Tagged b J l T e A X x := by
  rw [GraphCode.decode h.small]
  constructor
  · rintro ⟨t,j,p,hit,fields,rfl⟩
    obtain ⟨row,hm,info⟩ := h t (List.mem_of_getElem? hit)
    exact ⟨t,j,p,row,hit,hm,(info.decode _ _ _).mp fields,rfl⟩
  · rintro ⟨t,j,p,row,hit,hm,fields,rfl⟩
    obtain ⟨_,hm',info⟩ := h t (List.mem_of_getElem? hit)
    cases Option.some.inj (hm'.symm.trans hm)
    exact ⟨t,j,p,hit,(info.decode _ _ _).mpr fields,rfl⟩

theorem taggedMeet {P : Nat → D → D}
    (meet : ∀ i, Good b J i → ∀ z, H z (X i) ↔ ∀ m, H z (P m i)) :
    Tagged b J l T e A X x ↔ ∀ m, Tagged b J l T e A (P m) x := by
  constructor
  · rintro ⟨t,j,p,row,hit,hm,hp,rfl⟩ m
    exact ⟨t,j,p,row,hit,hm,(rowMeet meet _ _ _ _).mp hp m,rfl⟩
  · intro h
    obtain ⟨t,j,p,row,hit,hm,_,rfl⟩ := h 0
    refine ⟨t,j,p,row,hit,hm,(rowMeet meet _ _ _ _).mpr ?_,rfl⟩
    intro m
    obtain ⟨a,i,q,r,hi,hr,hq,eq⟩ := h m
    have tagEq : tag j p = tag i q := congrArg (fun w => Domain.R (Domain.R w)) eq
    obtain ⟨rfl,rfl⟩ := GraphReal.tagInjective tagEq
    cases Option.some.inj (hi.symm.trans hit)
    cases Option.some.inj (hr.symm.trans hm)
    exact hq

end Rows

namespace LayerSite

theorem smallCode (site : LayerSite ds B l e v w Γ R)
    (hc : Cont X) (hX : ∀ j, valid B.index v j → H (X j) (atom (.u B.level))) :
    H (layerCode (catalog ds) none l e (carrier B.index.isSome X)) (atom (.u B.level)) := by
  obtain ⟨_,hi⟩ := site.intro
  obtain ⟨F,T,pair⟩ := resolveAt site hi
  rw [codeEq site (src := none) pair.target pair.len pair.idx]
  exact GraphCode.codeU (describeTarget site pair hc hX).small _

theorem meetCode (site : LayerSite ds B l e v w Γ R) {P : Nat → D → D}
    (hc : Cont X) (hX : ∀ j, valid B.index v j → H (X j) (atom (.u B.level)))
    (hp : ∀ n, Cont (P n)) (hP : ∀ n j, valid B.index v j → H (P n j) (atom (.u B.level)))
    (meet : ∀ j, valid B.index v j → ∀ z, H z (X j) ↔ ∀ n, H z (P n j)) (x : D) :
    H x (layerCode (catalog ds) none l e (carrier B.index.isSome X)) ↔
      ∀ n, H x (layerCode (catalog ds) none l e (carrier B.index.isSome (P n))) := by
  obtain ⟨_,hi⟩ := site.intro
  obtain ⟨F,T,pair⟩ := resolveAt site hi
  have code := codeEq site (src := none) pair.target pair.len pair.idx
  simp only [code]
  rw [(describeTarget site pair hc hX).decode]
  exact (taggedMeet (fun i h => meet i (valid_iff.mp h))).trans
    (forall_congr' fun n => ((describeTarget site pair (hp n) (hP n)).decode x).symm)

end LayerSite

namespace Rows

variable {b : Bool} {J A : D} {j v' : Nat} {a : F.Ctor} {t : T.Ctor}

private theorem paired (h : aligned b l.carrier F T v' u = true)
    (src : F.ctors[j]? = some a) :
    ∃ t, T.ctors[j]? = some t ∧ HEq a.fields t.fields := by
  have m := Layer.matching h
  have bound : j < T.ctors.length := by
    rw [← aligned_length h]
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp src
    exact lt
  have dst := List.getElem?_eq_getElem bound
  refine ⟨_,dst,?_⟩
  obtain ⟨_,hm⟩ := Option.isSome_iff_exists.mp ((aligned_marks h).1 a (List.mem_of_getElem? src))
  obtain ⟨_,ht⟩ := Option.isSome_iff_exists.mp
    ((aligned_marks h).2 _ (List.mem_of_getElem? dst))
  obtain ⟨_,_,hm⟩ := Option.bind_eq_some_iff.mp hm
  obtain ⟨_,_,ht⟩ := Option.bind_eq_some_iff.mp ht
  obtain ⟨ar,idx,_,_,rows⟩ := m
  cases F
  obtain ⟨_,n,_,ix,_,_,_,_,_⟩ := T
  simp only at ar
  subst n
  simp only at idx
  have eq := eq_of_heq idx
  subst ix
  have shape := congrArg (fun xs => xs[j]?) (eq_of_heq rows)
  simp only [Layer.shapes,List.getElem?_map,src,dst,Option.map_some,Option.some.injEq] at shape
  exact heq_of_eq (marked_inj hm ht shape)

theorem All.source {z : Nat} (h : aligned b l.carrier F T v' u = true)
    (all : All b J l T e A S X z) : All b J l F e A S X z := by
  intro a ha
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp ha
  have src : F.ctors[j]? = some a := List.getElem?_eq_some_iff.mpr ⟨hj,eq⟩
  obtain ⟨t,dst,fields⟩ := paired h src
  obtain ⟨row,hm⟩ := Option.isSome_iff_exists.mp ((aligned_marks h).1 a ha)
  refine ⟨row,hm,?_⟩
  obtain ⟨_,ht,info⟩ := all t (List.mem_of_getElem? dst)
  obtain ⟨_,_,hm⟩ := Option.bind_eq_some_iff.mp hm
  obtain ⟨_,_,ht⟩ := Option.bind_eq_some_iff.mp ht
  have m := Layer.matching h
  obtain ⟨ar,idx,_,_,_⟩ := m
  cases F
  obtain ⟨_,n,_,ix,_,_,_,_,_⟩ := T
  simp only at ar
  subst n
  simp only at idx
  have eq' := eq_of_heq idx
  subst ix
  simp only at ht hm info fields ⊢
  rw [eq_of_heq fields] at hm ⊢
  cases Option.some.inj (hm.symm.trans ht)
  exact info

theorem taggedTarget (h : aligned b l.carrier F T v' u = true)
    (dst : T.ctors[j]? = some t) (fields : HEq a.fields t.fields)
    {row : ResponseRow d F.index.isSome b F.arity}
    (marked : mark b l.carrier F a = some row) {p : D}
    (hp : RowH J X row (MapGraph.params F.arity l e A) (select l e) p) :
    Tagged b J l T e A X (make t.fields j p) := by
  obtain ⟨r,ht⟩ := Option.isSome_iff_exists.mp
    ((aligned_marks h).2 _ (List.mem_of_getElem? dst))
  refine ⟨t,j,p,r,dst,ht,?_,rfl⟩
  obtain ⟨_,_,hm⟩ := Option.bind_eq_some_iff.mp marked
  obtain ⟨_,_,ht⟩ := Option.bind_eq_some_iff.mp ht
  obtain ⟨ar,idx,_,_,_⟩ := Layer.matching h
  cases F
  obtain ⟨_,n,_,ix,_,_,_,_,_⟩ := T
  simp only at ar
  subst n
  simp only at idx
  have eq := eq_of_heq idx
  subst ix
  simp only at ht hm hp fields ⊢
  rw [eq_of_heq fields] at hm
  cases Option.some.inj (hm.symm.trans ht)
  exact hp

end Rows

/-- Mapping a transition changes only the marked fields. Its input
is decoded at the common semantic bound, using the same row as the
target. The generated data constructors may occupy different slots. -/
theorem LayerSite.actCode (site : LayerSite ds B l e v w Γ R) (hi : i ∈ B.intros)
    (hS : ∀ j, valid B.index v j → H (atArg B.index.isSome S j) (atom (.u i.level)))
    (hc : Cont X) (hX : ∀ j, valid B.index v j → H (X j) (atom (.u B.level)))
    (hg : ∀ j, valid B.index v j → ∀ y, H y (atArg B.index.isSome S j) →
      H (app (atArg B.index.isSome g j) y) (X j))
    (hx : H x (layerCode (catalog ds) (some i.level) l e S)) :
    H (MapGraph.act (catalog ds) i.level (.layer (indexed := B.index.isSome) l) e S g x)
      (layerCode (catalog ds) none l e (carrier B.index.isSome X)) := by
  obtain ⟨F,T,pair⟩ := resolveAt site hi
  have src := All.source pair.matchFT (describe site pair (S := S)
    (X := atArg B.index.isSome S) (Nat.le_max_left B.level i.level)
    (fun _ _ => rfl) (fun j hj => Rows.raise (hS j hj) (Nat.le_max_right _ _)))
  have dst := describeTarget site pair hc hX
  obtain ⟨arity,idx⟩ := MapGraph.header_shape pair.matchFT
  rw [codeEq site (src := some i.level) pair.source (pair.len.trans arity.symm)
    (pair.idx.trans idx.symm),src.decode] at hx
  obtain ⟨a,j,p,row,hit,hm,hp,rfl⟩ := hx
  obtain ⟨t,found,fields⟩ := paired pair.matchFT hit
  obtain ⟨_,marked,info⟩ := src a (List.mem_of_getElem? hit)
  cases Option.some.inj (marked.symm.trans hm)
  rw [codeEq site (src := none) pair.target pair.len pair.idx,dst.decode,MapGraph.act,
    MapGraph.layer_tag (ordered (loaded site.ok)) pair.source pair.target pair.matchFT hit
      found hm e S g (p := p) rfl]
  exact taggedTarget pair.matchFT found fields hm
    (info.act (fun j hj => hg j (valid_iff.mp hj)) _ _ hp)

end Linea.Core.Mixed.Real
