import Linea.Core.Mixed.MarkLayerIntro

/-! Read the list of generated methods by constructor ordinal.
Alignment compares entire nonrecursive telescopes at both instances. -/
namespace Linea.Core.Mixed.Marked
open Dispatch (Args applyArgs many parameters)
variable {d k n i : Nat} {ds : Library d} {b : Bool} {D T : Family d} {L : Layer d k}
  {M : Ordinary (program ds)} {I : Indices d n} {X : FamilyAt d n}
  {s : Subst (d+k) (d+n)} {S R f g y : Term (d+n)}

theorem methodList {cs : List D.Ctor} {ts : List T.Ctor}
    (h : methodActions b L.carrier D T (parameters D.arity (L.actuals s S))
      (L.actuals s R) S g cs ts f = some y) :
    ∃ ms, ms.length = cs.length ∧ y = many .one f ms ∧
      ∀ (i : Nat) m, ms[i]? = some m →
        ∃ (a : D.Ctor) (t : T.Ctor) (row : ResponseRow d D.index.isSome b D.arity),
          cs[i]? = some a ∧ ts[i]? = some t ∧ mark b L.carrier D a = some row ∧
          m = rowAction row (parameters D.arity (L.actuals s S)) S g
            (applyArgs t.key.term (L.actuals s R)) := by
  induction cs generalizing ts f with
  | nil =>
    cases ts <;> cases h
    exact ⟨[],rfl,rfl,by simp⟩
  | cons a cs ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      rw [methodActions] at h
      obtain ⟨row,hm,e⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ms,len,out,atM⟩ := ih e
      refine ⟨rowAction row (parameters D.arity (L.actuals s S)) S g
        (applyArgs t.key.term (L.actuals s R)) :: ms,congrArg Nat.succ len,out,?_⟩
      intro i m hin
      cases i with
      | zero => exact ⟨a,t,row,rfl,rfl,hm,(Option.some.inj hin).symm⟩
      | succ i => exact atM i m hin

theorem pairedIntro (ok : load ds = true) (ht : LayerForm M I b L T s R)
    (good : Good (program ds) I X) (matchDT : Layer.Match L.carrier D T)
    {a : D.Ctor} {t : T.Ctor} (ha : D.ctors[i]? = some a) (tt : T.ctors[i]? = some t)
    {row : ResponseRow d D.index.isSome b D.arity} (hm : mark b L.carrier D a = some row)
    {ys : Args (d+n)}
    (hx : rowAt M X row (parameters D.arity (L.actuals s R))
      (applyArgs T.key.term (L.actuals s R)) (L.apply T s R) ys)
    (sn : ∀ z ∈ ys, StronglyNormalizing (program ds) z.2) :
    layer M X b L T s R (applyArgs (applyArgs t.key.term (L.actuals s R)) ys) := by
  obtain ⟨arity,idx,_,_,rows⟩ := matchDT
  cases D
  obtain ⟨_,l,_,j,_,_,_,_,_⟩ := T
  simp only at arity
  subst l
  simp only at idx
  have e := eq_of_heq idx
  subst j
  have atI := congrArg (fun xs => xs[i]?) (eq_of_heq rows)
  simp only [Layer.shapes,List.getElem?_map,ha,tt,Option.map_some,Option.some.injEq] at atI
  have mem := List.mem_of_getElem? tt
  obtain ⟨target,mt⟩ := ht.marks _ mem
  obtain ⟨_,_,src⟩ := Option.bind_eq_some_iff.mp hm
  obtain ⟨_,_,dst⟩ := Option.bind_eq_some_iff.mp mt
  have fields := marked_inj src dst atI
  rw [fields] at src
  rw [dst] at src
  cases src
  exact layerIntro ok ht good mem mt hx sn

end Linea.Core.Mixed.Marked
