import Linea.Core.Telescope

/-! Recover parameter images and the optional index from convertible
applications of a rigid family. Lookup always uses the allocated level. -/
namespace Linea.Core
open Dispatch
variable {d n k : Nat} {ds : Families d} {Γ : Context (d+n)}
  {s t : Subst (d+k) (d+n)} {x y : Term (d+n)}

def Related (ds : Families d) (s t : Subst (d+k) (d+n)) := ∀ i, Conv ds (s i) (t i)

theorem Related.push (r : Related ds s t) (h : Conv ds x y) :
    Related ds (k := k+1) (Slot.cons x s) (Slot.cons y t) := by
  intro i
  cases i using Fin.cases; exact h; exact r _

theorem Related.lift (r : Related ds s t) :
    Related ds (k := k+1) (n := n+1) (Subst.lift s) (Subst.lift t) := by
  intro i
  cases i using Fin.cases
  · exact .refl _
  · exact (r _).rename Ren.fixed_succ

theorem Related.sub {k n} {s t : Subst (d+k) (d+n)}
    (r : Related ds s t) (a : Term (d+k)) : Conv ds (a.subst s) (a.subst t) := by
  cases a with
  | var => exact r _
  | univ => exact .refl _
  | app q f x => exact .app q (sub r f) (sub r x)
  | pi q a b => exact .pi q (sub r a) (sub (k := k+1) (n := n+1) r.lift b)
  | lam q a b => exact .lam q (sub r a) (sub (k := k+1) (n := n+1) r.lift b)
termination_by sizeOf a

theorem Related.index {b} (r : Related ds s t) (i : Index d b k) (e : Conv ds x y) :
    Conv ds (i.applyTo x s) (i.applyTo y t) := by
  cases i with
  | none => exact e
  | atTerm i => exact .app _ e (r.sub i)

def Parameters.values {k} : Parameters d k → Subst (d+k) (d+n) → List (Term (d+n))
  | .nil,_ => []
  | .snoc p _,s => p.values (fun i => s i.succ) ++ [s 0]

theorem Parameters.back (p : Parameters d k) (xs : List (Term (d+n))) (h : xs.length = k) :
    p.values (env k xs) = xs := by
  induction p generalizing xs with
  | nil => exact (List.length_eq_zero_iff.mp h).symm
  | @snoc k p a ih =>
    obtain ⟨ys,x,rfl⟩ : ∃ ys x, xs = ys ++ [x] := by
      cases e : xs.reverse with
      | nil => rw [List.reverse_eq_nil_iff.mp e,List.length_nil] at h; contradiction
      | cons x ys => exact ⟨ys.reverse,x,by rw [← List.reverse_reverse xs,e,List.reverse_cons]⟩
    rw [List.length_append,List.length_singleton] at h
    replace h := Nat.succ.inj h
    have H : (fun i : Fin (d+k) => env (k+1) (ys ++ [x]) i.succ) = env k ys := by
      funext i
      cases i using Slot.cases (d := d) (n := k) with
      | g j => rw [← Slot.decl_succ,env_fixed _ j,env_fixed _ j]
      | l j =>
        change env (k+1) (ys ++ [x]) (Slot.loc j.succ) = _
        simp only [env,parameters,Subst.ofLocals_loc,arg,uniform,List.getElem?_map,
          Fin.val_succ,Nat.add_sub_cancel]
        rw [List.getElem?_append_left (by omega),show k - (j.val+1) = k-1-j.val by omega]
    rw [values,H,ih _ h]
    change ys ++ [env (k+1) (ys ++ [x]) (Slot.loc 0)] = _
    simp only [env,parameters,Subst.ofLocals_loc,arg,uniform,List.getElem?_map,
      Fin.val_zero,Nat.add_sub_cancel,Nat.sub_zero]
    rw [List.getElem?_append_right (by omega),h,Nat.sub_self]
    rfl

theorem Parameters.applied (p : Parameters d k) (f : Term (d+k)) (s : Subst (d+k) (d+n)) :
    (p.applyTo f (fun i => .var (Slot.loc i))).subst s = many .zero (f.subst s) (p.values s) := by
  suffices aux : ∀ {m} (s : Subst (d+m) (d+n)) (z : Term (d+m)) (u : Fin k → Term (d+m)) (r : Subst (d+k) (d+n)),
      (∀ i, (u i).subst s = r (Slot.loc i)) →
      (p.applyTo z u).subst s = many .zero (z.subst s) (p.values r) by
    exact aux s _ _ s (fun _ => rfl)
  clear f s
  induction p with
  | nil => intros; rfl
  | @snoc k p a ih =>
    intro m s z u r h
    rw [applyTo,Term.subst,values,ih s _ _ (fun i => r i.succ) (fun i => h i.succ),h 0]
    unfold many uniform
    rw [List.map_append,Dispatch.append]
    rfl

theorem Family.head_sub (D : Family d) (key : Key d) {s : Subst (d+D.arity) (d+n)}
    (p : Fixed s) :
    (D.head key).subst s = many .zero key.term (D.params.values s) := by
  rw [Family.head,Parameters.applied,Key.term,Term.subst,p key.level]
  rfl

theorem Parameters.principal (w : Ready ds Γ) (p : Parameters d k)
    {key : Key d} {A : Term (d+k)} (fixed : Fixed s) (mem : (key,p.bind A) ∈ ds.entries)
    (h : Has ds Γ (many .zero key.term (p.values s))) :
    Principal ds Γ (many .zero key.term (p.values s)) (A.subst s) := by
  induction p with
  | nil =>
    rw [Parameters.bind] at mem
    rw [← w.lookup mem fixed]
    exact ⟨.var,fun h => h.var_inv⟩
  | @snoc k p a ih =>
    simp only [values,many,uniform,List.map_append,Dispatch.append] at h ⊢
    let r : Subst (d+k) (d+n) := fun i => s i.succ
    have q : Fixed r := by
      intro j
      unfold r
      rw [← Slot.decl_succ]
      exact fixed j
    have e := ih (A := .pi .zero a A) q mem (Has.fn h)
    rw [Term.subst] at e
    have pr := (e.advance w h).2
    rw [Term.open_sub] at pr
    have back : Slot.cons (s 0) r = s := by funext i; cases i using Fin.cases <;> rfl
    rw [back] at pr
    exact pr

theorem Parameters.inject (p : Parameters d k) {xs ys : Args (d+n)}
    (hs : Fixed s) (ht : Fixed t)
    (e : ArgsRel (Conv ds) (uniform .zero (p.values s) ++ xs) (uniform .zero (p.values t) ++ ys)) :
    Related ds s t ∧ ArgsRel (Conv ds) xs ys := by
  induction p generalizing xs ys with
  | nil =>
    refine ⟨?_,e⟩
    intro i
    cases i using Slot.cases (d := d) (n := 0) with
    | l i => exact Fin.elim0 i
    | g j => rw [hs j,ht j]; exact .refl _
  | @snoc k p a ih =>
    simp only [values,uniform,List.map_append,List.map_singleton,List.append_assoc,
      List.cons_append,List.nil_append] at e
    have tail {r : Subst (d+(k+1)) (d+n)} (v : Fixed r) :
        Fixed (n := k) (fun i => r i.succ) := by
      intro j; dsimp only; rw [← Slot.decl_succ]; exact v j
    obtain ⟨r,rest⟩ := ih (tail hs) (tail ht) e
    cases rest with
    | cons h z =>
      refine ⟨?_,z⟩
      intro i
      cases i using Fin.cases; exact h; exact r _

theorem Family.inject (D : Family d) (ok : ds.load = true) (mem : D ∈ ds)
    {s t : Subst (d+D.arity) (d+n)} (hs : Fixed s) (ht : Fixed t)
    {i j : Index d D.index.isSome n}
    (e : Conv ds (indexed ((D.head D.key).subst s) i) (indexed ((D.head D.key).subst t) j)) :
    Related ds s t ∧ ∀ P : Term (d+n), Conv ds (indexed P i) (indexed P j) := by
  have eq (f : Term (d+n)) {b} (i : Index d b n) :
      indexed f i = applyArgs f (suffix i) := by cases i <;> rfl
  rw [D.head_sub _ hs,D.head_sub _ ht,eq,eq,many,many,← Dispatch.append,← Dispatch.append] at e
  have rigid := disjoint ok mem (.head _)
  obtain ⟨r,h⟩ := D.params.inject hs ht (Conv.apps_inj ok rigid rigid e).2
  refine ⟨r,?_⟩
  generalize D.index.isSome = b at i j
  cases i with
  | none => cases j; exact fun _ => .refl _
  | atTerm =>
    cases j
    cases h with
    | cons e _ => exact fun P => .app _ (.refl P) e

end Linea.Core
