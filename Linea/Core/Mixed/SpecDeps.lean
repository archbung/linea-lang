import Linea.Core.Mixed.SpecMark

/-! Transport receiver formation through specialization. In `receiverOK_map`,
each concrete demand comes from a symbolic one, even when specialization
identifies two demands before duplicate removal. -/
namespace Linea.Core.Mixed.Spec
variable {d k : Nat} {f : Nat → Nat} {b : Bool} {cat : Catalog d}

private def demand (f : Nat → Nat) (a : Demand) : Demand :=
  ⟨ident f a.target, ident f a.source, a.carrier⟩

private theorem result_demand (f : Nat → Nat) (v : Nat) (r : Result d b k) :
    (result f r).demand (f v) = (r.demand v).map (demand f) := by
  induction r with
  | layer L =>
    rw [result, Result.demand, source]
    rfl
  | request _ _ _ ih => exact ih
  | fixed | direct => rfl

private theorem demands_origin (f : Nat → Nat) (D : Receiver d) {a : Demand}
    (ha : a ∈ demands (receiver f D)) : ∃ x ∈ demands D, demand f x = a := by
  obtain ⟨_,_,_,_,ix,_,_,_,_⟩ := D
  cases ix <;> simp only [demands, receiver, List.mem_eraseDups, List.mem_flatMap,
    List.mem_filterMap, List.mem_map] at ha ⊢
  all_goals
    obtain ⟨_,⟨i,hi,rfl⟩,_,⟨m,hm,rfl⟩,found⟩ := ha
    change (result f m.result).demand (f i.level) = some a at found
    rw [result_demand] at found
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨x,⟨i,hi,m,hm,hx⟩,rfl⟩

private theorem demandOK_map (h : Stable f cat)
    (modes : ∀ F ∈ cat.map Instance.family, (Specialize.family f F).modesOK = true)
    {j : Fin d} {a : Demand} (ok : demandOK cat j a = true) :
    demandOK (cat.map (inst f)) j (demand f a) = true := by
  unfold demandOK at ok
  split at ok
  · contradiction
  next s t eq =>
    obtain ⟨T,ht,rest⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨S,hs,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨r,hr,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨q,hq,ends⟩ := Option.bind_eq_some_iff.mp rest
    cases ends
    have src := resolve_mem hs
    have tgt := resolve_mem ht
    have ownS := S.owns (List.mem_of_find?_eq_some hr)
    have ownT := T.owns (List.mem_of_find?_eq_some hq)
    simp only [demandOK, resolveDemand, demand, h.resolveAt ht, h.resolveAt hs,
      Option.bind_eq_bind, Option.bind_some, family_univ, h.modeAt src hr, h.modeAt tgt hq,
      pure, Specialize.rule, ownS, ownT, List.all_cons, List.all_nil,
      Bool.and_true, Specialize.entries, List.all_map, Function.comp_def, modes _ src,
      modes _ tgt, Specialize.annotations, Bool.and_eq_true]
    simp only [ownS, ownT, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at ok
    exact ⟨⟨ok.1.1.1,ok.1.2⟩,ok.2.1.1,ok.2.2⟩

private theorem layerOK_map (h : Stable f cat) {j : Fin d} {u : Nat}
    {is : List (Intro d)} {L : Layer d k} (ok : layerOK cat j b u is L = true) :
    layerOK (cat.map (inst f)) j b (f u) (is.map (introSlot f)) (layer f L) = true := by
  unfold layerOK at ok
  split at ok
  · contradiction
  next T ht =>
    rw [layerOK, show (layer f L).target = ident f L.target from rfl, h.resolveAt ht]
    obtain ⟨fixed,pairs⟩ := Bool.and_eq_true_iff.mp ok
    apply Bool.and_eq_true_iff.mpr
    constructor
    · have ar : (Specialize.family f T).arity = T.arity := by
        obtain ⟨_,_,_,ix,_,_,_,_,_⟩ := T
        cases ix <;> rfl
      have ix : (Specialize.family f T).index.isSome = T.index.isSome := by
        obtain ⟨_,_,_,i,_,_,_,_,_⟩ := T
        cases i <;> rfl
      letI : LawfulBEq Nat := { rfl := Nat.beq_refl _, eq_of_beq := Nat.eq_of_beq_eq_true }
      simp only [Bool.and_eq_true, beq_iff_eq] at fixed
      obtain ⟨⟨⟨⟨level,size⟩,indexed⟩,argsOK⟩,selectOK⟩ := fixed
      simp only [layer,ident,List.getElem?_map,level,Option.map_some,List.length_map,
        Option.isSome_map,ar,ix,List.all_map,Function.comp_def,Specialize.scope,
        Bool.and_eq_true,beq_iff_eq]
      refine ⟨⟨⟨⟨trivial,size⟩,indexed⟩,argsOK⟩,?_⟩
      cases sel : L.selector with
      | none => rfl
      | some a =>
        rw [sel] at selectOK
        exact (Specialize.scope f _ a).trans selectOK
    · apply List.all_eq_true.mpr
      intro y hy
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
      have pair := List.all_eq_true.mp pairs i hi
      split at pair
      · contradiction
      next S hs =>
        rw [show (introSlot f i).level = f i.level from rfl, source, h.resolveAt hs]
        exact aligned_map f h.zero pair

private theorem resultOK_map (h : Stable f cat) {j : Fin d} {u : Nat}
    {is : List (Intro d)} {r : Result d b k} (ok : resultOK cat j u is r = true) :
    resultOK (cat.map (inst f)) j (f u) (is.map (introSlot f)) (result f r) = true := by
  induction r with
  | layer => exact layerOK_map h ok
  | fixed => simpa only [result, resultOK, Specialize.scope] using ok
  | direct i =>
    cases i with
    | none => rfl
    | atTerm t => exact (Specialize.scope f _ t).trans ok
  | request q a r ih =>
    obtain ⟨ha,hr⟩ := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨(Specialize.scope f _ a).trans ha, ih hr⟩

theorem receiverOK_map {D : Receiver d} (h : Stable f cat)
    (distinct : ((receiver f D).intros.map Intro.level).Nodup)
    (modes : ∀ F ∈ cat.map Instance.family, (Specialize.family f F).modesOK = true)
    (ok : receiverOK cat D = true) :
    receiverOK (cat.map (inst f)) (receiver f D) = true := by
  simp only [receiverOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok ⊢
  obtain ⟨⟨⟨⟨⟨nonempty,_⟩,paramsOK⟩,indexOK⟩,demandsOK⟩,methodsOK⟩ := ok
  refine ⟨⟨?_,?_⟩,?_⟩
  · obtain ⟨_,_,_,_,ix,_,_,_,_⟩ := D
    cases ix <;>
      simp only [receiver, List.isEmpty_map, Specialize.beforeParams, Option.all, Specialize.scope] at indexOK ⊢
    all_goals exact ⟨⟨⟨nonempty,distinct⟩,paramsOK⟩,indexOK⟩
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := demands_origin f D ha
    have key : (receiver f D).key = D.key := by
      obtain ⟨_,_,_,_,ix,_,_,_,_⟩ := D
      cases ix <;> rfl
    rw [key]
    exact demandOK_map h modes (demandsOK x hx)
  · obtain ⟨_,_,_,_,ix,_,_,_,_⟩ := D
    cases ix <;> simp only [receiver]
    all_goals
      intro y hy
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hy
      have valid := methodsOK m hm
      exact ⟨valid.1,resultOK_map h valid.2⟩

end Linea.Core.Mixed.Spec
