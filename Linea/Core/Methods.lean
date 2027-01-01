import Linea.Core.Decompose
import Linea.Core.Quantitative

/-! Payment for an entire method block. A recursive block can be copied.
A choice block pays for every possible selection at the same allowance. -/
namespace Linea.Core.Usage
open Budget Dispatch
variable {d n : Nat} {S : Signature d} {ds : Families d} {D : Family d}
  {q : Grade} {a b : Budget n} {f x : Term (d+n)}

def Running (S : Signature d) (x : Term (d+n)) :=
  scan S x = .run (scan S x).out

theorem Demand.running (h : Demand S x a) : Running S x := State.ready h

theorem Running.app (h : Running S f) (q) (x : Term (d+n)) :
    Running S (.app q f x) := by
  unfold Running at *
  rw [scan,h]
  rfl

theorem Demand.app (h : Demand S f a) (p : q ≠ .zero → Demand S x b) :
    Demand S (.app q f x) (add a (scale q b)) := by
  unfold Demand
  rw [scan,h.running]
  apply Paid.seq h
  by_cases e : q = .zero
  · subst q; exact Paid.erase
  · rw [ite_eq_right e]; exact Paid.pay (p e) _

theorem Demand.erased (h : Demand S f a) (x : Term (d+n)) :
    Demand S (.app .zero f x) a := by
  simpa only [scale_zero,add_empty] using
    h.app (q := .zero) (b := empty) (x := x) (fun k => (k rfl).elim)

theorem Running.split (r : Running S f) (h : Demand S (.app q f x) a) :
    ∃ c b, Demand S f c ∧ (q ≠ .zero → Demand S x b) ∧ Fits (add c (scale q b)) a := by
  unfold Demand at h
  rw [scan,r] at h
  obtain ⟨c,e,hf,hx,k⟩ := Paid.split h
  obtain ⟨b,hb,l⟩ := Paid.unpay hx
  exact ⟨c,b,hf,fun z => by simpa only [ite_eq_right z,Demand,Paid] using hb z,
    (fits_self.add l).trans k⟩

theorem Running.unerase (r : Running S f) (h : Demand S (.app .zero f x) a) : Demand S f a := by
  obtain ⟨_,_,p,_,e⟩ := r.split h
  exact Paid.widen p (by simpa only [scale_zero,add_empty] using e)

theorem Running.many (r : Running S f) (q) (ps : List (Term (d+n))) :
    Running S (Dispatch.many q f ps) := by
  induction ps generalizing f with
  | nil => exact r
  | cons x _ ih => exact ih (r.app q x)

theorem Running.parameters (r : Running S f) (ps : List (Term (d+n)))
    (h : Demand S (Dispatch.many .zero f ps) a) : Demand S f a := by
  induction ps generalizing f with
  | nil => exact h
  | cons x _ ih => exact r.unerase (ih (r.app .zero x) h)

abbrev Reusable (a : Budget n) := Fits empty a

private theorem unbounded (ms : List (Term (d+n))) (r : Running S f)
    (init : ∀ {u}, Demand S f u → Reusable u)
    (h : Demand S (many .many f ms) a) :
    Reusable a ∧ Demand S f a ∧ ∀ x ∈ ms, Demand S x a := by
  induction ms generalizing f with
  | nil => exact ⟨init h,h,by simp⟩
  | cons x ms ih =>
    have aux : ∀ {u}, Demand S (.app .many f x) u →
        Reusable u ∧ Demand S f u ∧ Demand S x u := by
      intro u p
      obtain ⟨v,b,hv,hb,l⟩ := r.split p
      have sat : Reusable (scale .many b) := fun j => by
        show Grade.zero ≤ Grade.times .many (b j)
        cases b j <;> decide
      have vl := init hv
      have small : Fits b (scale .many b) := fun j => by
        show b j ≤ Grade.times .many (b j)
        cases b j <;> decide
      exact ⟨(vl.add sat).trans l,
        Paid.widen hv (by simpa only [add_empty] using (fits_self.add sat).trans l),
        Paid.widen (hb (by decide)) ((vl.add small).trans l)⟩
    obtain ⟨sat,ht,hh⟩ := ih (r.app .many x) (fun h => (aux h).1) h
    obtain ⟨_,ht,hx⟩ := aux ht
    exact ⟨sat,ht,by simpa only [List.forall_mem_cons] using And.intro hx hh⟩

private theorem pass (ps : List (Term (d+n))) {k : Nat}
    (h : scan S f = .pending ps.length k) :
    scan S (many .zero f ps) = .pending 0 k := by
  induction ps generalizing f with
  | nil => exact h
  | cons x ps ih =>
    apply ih (f := .app .zero f x)
    rw [scan,h]; rfl

private theorem gather (y : Term (d+n)) (ms : List (Term (d+n))) {v : Cost (d+n)}
    (h : scan S f = .collecting ms.length v) :
    Running S (many .one f (y::ms)) ∧ ∀ {a}, Demand S (many .one f (y::ms)) a →
      Paid v a ∧ ∀ x ∈ y::ms, Demand S x a := by
  induction ms generalizing y f v with
  | nil =>
    change Running S (.app .one f y) ∧ ∀ {a}, Demand S (.app .one f y) a → _
    unfold Running Demand
    rw [scan,h]
    exact ⟨rfl,fun p => ⟨(Paid.arms p).1,fun _ e => by
      cases List.mem_singleton.mp e; exact (Paid.arms p).2⟩⟩
  | cons m ms ih =>
    obtain ⟨r,k⟩ := ih m (f := .app .one f y) (v := .alt v (scan S y).out)
      (by rw [scan,h]; rfl)
    refine ⟨r,fun p => ?_⟩
    obtain ⟨e,l⟩ := k p
    obtain ⟨e,g⟩ := Paid.arms e
    exact ⟨e,by rw [List.forall_mem_cons]; exact ⟨g,l⟩⟩

theorem methodBlock {r : Rule d} {ps ms : List (Term (d+n))} {P : Term (d+n)}
    (hd : find ds r.key.level = some r) (hp : ps.length = r.scheme.arity)
    (hm : ms.length = r.scheme.ctors.length) (hf : f ∈ ms) :
    Running ds.signature (block r.scheme ps P ms) ∧ ∀ {a}, Demand ds.signature (block r.scheme ps P ms) a →
      Demand ds.signature f a ∧ (r.scheme.recursive = true → Reusable a) := by
  let D := r.scheme
  change ps.length = D.arity at hp
  change ms.length = D.ctors.length at hm
  have choice : ds.signature.choice r.key.level = r.owner.group := by
    simp [Families.signature,hd]
  change ds.signature.choice D.elim.level = D.group at choice
  let b := Term.app .zero (many .zero D.elim.term ps) P
  have ordinary (e : D.group = none) :
      Running ds.signature b ∧ ∀ {a}, Demand ds.signature b a → Reusable a := by
    have eq : scan (n := n) ds.signature D.elim.term = .run (.var (Slot.decl D.elim.level)) := by
      simp [Key.term,scan,Slot.split_decl,start,choice,e]
    have r : Running (n := n) ds.signature D.elim.term := by unfold Running; rw [eq]; rfl
    refine ⟨(r.many _ ps).app _ _, fun p => ?_⟩
    have h := r.parameters ps ((r.many _ ps).unerase p)
    unfold Demand at h
    rw [eq] at h
    exact Paid.global_bound _ h
  unfold block Family.methodGrade
  cases rec : D.recursive with
  | true =>
    obtain ⟨r,k⟩ := ordinary (by simp [Family.group,rec])
    refine ⟨r.many _ ms,fun p => ?_⟩
    obtain ⟨s,_,h⟩ := unbounded ms r k p
    exact ⟨h f hf,fun _ => s⟩
  | false =>
    cases ms with
    | nil => contradiction
    | cons x ms =>
      cases ms with
      | nil =>
        obtain ⟨r,k⟩ := ordinary (by simp [Family.group,rec,← hm])
        cases List.mem_singleton.mp hf
        refine ⟨r.app .one _,fun p => ?_⟩
        obtain ⟨_,_,hb,hx,l⟩ := r.split (q := .one) (x := f) p
        rw [scale_one] at l
        exact ⟨Paid.widen (hx (by decide)) (((k hb).add fits_self).trans l),by simp⟩
      | cons y ys =>
        have startEq : scan (n := n) ds.signature D.elim.term = .pending (ps ++ [P]).length ys.length := by
          simp [Key.term,scan,Slot.split_decl,start,choice,Family.group,rec,hp,← hm,show ¬ys.length + 1 + 1 < 2 by omega]
        have passed := pass (ps ++ [P]) startEq
        unfold many uniform at passed
        rw [List.map_append,Dispatch.append] at passed
        have first : scan ds.signature b = .pending 0 ys.length := passed
        obtain ⟨r,k⟩ := gather y ys (f := .app .one b x) (S := ds.signature)
          (v := (scan ds.signature x).out) (by rw [scan,first]; rfl)
        refine ⟨r,fun p => ⟨?_,by simp⟩⟩
        obtain ⟨hx,rest⟩ := k p
        rcases List.mem_cons.mp hf with rfl|mem
        · exact hx
        · exact rest _ mem

end Linea.Core.Usage
