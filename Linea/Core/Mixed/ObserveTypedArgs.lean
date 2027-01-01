import Linea.Core.Mixed.Laws
import Linea.Core.Parameters

/-! Partition a producer spine at the actual operation boundaries. Only
the grades are assumed. The index follows all transitions in an intro. -/
namespace Linea.Core.Mixed.Observation
open Dispatch
variable {d k n : Nat} {B : Receiver d}

theorem splitGrades {xs : Args k} {q : Grade} {gs : List Grade} {r : Nat}
    (h : xs.map Prod.fst = List.replicate r q ++ gs) :
    ∃ ps ys, ps.length = r ∧ xs = uniform q ps ++ ys ∧ ys.map Prod.fst = gs := by
  induction r generalizing xs with
  | zero => exact ⟨[],xs,rfl,rfl,h⟩
  | succ r ih =>
    rw [List.replicate_succ,List.cons_append] at h
    cases xs with
    | nil => contradiction
    | cons p xs =>
      obtain ⟨_,x⟩ := p
      obtain ⟨rfl,h⟩ := List.cons.inj h
      obtain ⟨ps,ys,l,rfl,e⟩ := ih h
      exact ⟨x::ps,ys,by simp [l],rfl,e⟩

theorem env_of_grades (p : Parameters d k) {xs : Args (d+n)}
    (h : xs.map Prod.fst = List.replicate k .zero) :
    uniform .zero (p.values (parameters k xs)) = xs := by
  rw [← List.append_nil (List.replicate k Grade.zero)] at h
  obtain ⟨ps,ys,l,rfl,e⟩ := splitGrades h
  simp only [List.map_eq_nil_iff] at e
  rw [e,List.append_nil]
  exact congrArg (uniform .zero) (p.back ps l)

theorem arg_after (xs ys : Args k) (j : Nat) :
    arg (xs ++ ys) (xs.length+j) = arg ys j := by
  rw [arg,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  rfl

theorem splitIntro {ys : Args (d+n)} (h : ys.map Prod.fst = introGrades B) :
    ∃ (ps : Args (d+n)) (S : Term (d+n)) (fs is' : Args (d+n)) (x : Term (d+n)),
      ps.map Prod.fst = List.replicate B.arity .zero ∧
      fs.map Prod.fst = List.replicate B.methods.length .many ∧
      is'.map Prod.fst = (if B.index.isSome then [.zero] else []) ∧
      ys = ((ps ++ [(.zero,S)]) ++ fs) ++ is' ++ [(.one,x)] := by
  rw [introGrades,List.replicate_succ'] at h
  simp only [List.append_assoc] at h
  obtain ⟨ts,us,l,rfl,hu⟩ := splitGrades h
  cases us with
  | nil => contradiction
  | cons pair us =>
    obtain ⟨q,S⟩ := pair
    obtain ⟨rfl,hv⟩ := List.cons.inj hu
    obtain ⟨vs,ws,m,rfl,hw⟩ := splitGrades hv
    refine ⟨uniform .zero ts,S,uniform .many vs,?_⟩
    have grades (q : Grade) (zs : List (Term (d+n))) :
        (uniform q zs).map Prod.fst = List.replicate zs.length q := by
      induction zs with
      | nil => rfl
      | cons _ _ ih => rw [List.length_cons,List.replicate_succ,← ih]; rfl
    rw [grades,grades,l,m]
    obtain ⟨is',x,hx⟩ : ∃ is' x, ws = is' ++ [x] := by
      cases e : ws.reverse with
      | nil =>
        rw [List.reverse_eq_nil_iff.mp e,List.map_nil] at hw
        split at hw <;> contradiction
      | cons x is' => exact ⟨is'.reverse,x,by rw [← List.reverse_reverse ws,e,List.reverse_cons]⟩
    rw [hx,List.map_append,List.map_singleton] at hw
    obtain ⟨e,q⟩ := List.append_inj hw (by
      have r := congrArg List.length hw
      simp only [List.length_append,List.length_singleton] at r
      exact Nat.succ.inj r)
    refine ⟨is',x.2,rfl,rfl,e,?_⟩
    have q' : x.1 = Grade.one := List.cons.inj q |>.1
    rw [hx,← q']
    simp only [List.append_assoc,List.cons_append,List.nil_append]

theorem splitIndex {b : Bool} {is' : Args (d+n)}
    (h : is'.map Prod.fst = (if b then [.zero] else [])) :
    ∃ i : Index d b n, is' = suffix i := by
  cases b with
  | false => exact ⟨.none,by simpa [suffix] using h⟩
  | true =>
    cases is' with
    | nil => contradiction
    | cons p xs =>
      obtain ⟨q,x⟩ := p
      simp at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨.atTerm x,rfl⟩

theorem selected {α : Type} {xs : List α} {p : α × Nat} (hp : p ∈ xs.zipIdx) :
    xs[p.2]? = some p.1 := by
  obtain ⟨_,h,e⟩ := List.mem_zipIdx (x := p.1) (i := p.2) hp
  simpa using (List.getElem?_eq_getElem (show p.2 - 0 < xs.length by omega)).trans
    (congrArg some e.symm)

end Linea.Core.Mixed.Observation
