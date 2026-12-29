import Linea.Core.Spine

/-! Parallel contraction on open terms. In a parallel ι contraction both
the initial and final spines dispatch. The proof below reconstructs the
second dispatch, including each substituted child index. -/
namespace Linea.Core
open Dispatch
variable {d n m : Nat}

inductive Par (ds : Library d) : {n : Nat} → Term (d+n) → Term (d+n) → Prop where
  | var : Par ds (.var i) (.var i)
  | univ : Par ds (.univ j) (.univ j)
  | pi {n : Nat} {A A' : Term (d+n)} {B B' : Term (d+(n+1))} {q} :
      Par ds A A' → Par ds B B' → Par ds (.pi q A B) (.pi q A' B')
  | lam {n : Nat} {A A' : Term (d+n)} {B B' : Term (d+(n+1))} {q} :
      Par ds A A' → Par ds B B' → Par ds (.lam q A B) (.lam q A' B')
  | app {n : Nat} {f g x y : Term (d+n)} {q} :
      Par ds f g → Par ds x y → Par ds (.app q f x) (.app q g y)
  | beta {n : Nat} {b e : Term (d+(n+1))} {x y : Term (d+n)} {q a} :
      Par ds b e → Par ds x y → Par ds (.app q (.lam q a b) x) (e.instantiate y)
  | iota : step ds (.app q f x) = some t → Par ds f g → Par ds x y →
      step ds (.app q g y) = some u → Par ds (.app q f x) u

variable {ds : Library d} {a c x y : Term (d+n)} {b e : Term (d+(n+1))}

theorem Par.refl {n : Nat} (t : Term (d+n)) : Par ds t t := by
  cases t with
  | var => exact .var
  | univ => exact .univ
  | pi _ a b => exact .pi (refl a) (refl (n := n+1) b)
  | lam _ a b => exact .lam (refl a) (refl (n := n+1) b)
  | app _ f x => exact .app (refl f) (refl x)
termination_by sizeOf t

private theorem renamed {r : Ren (d+n) (d+m)} (p : Ren.Fixed r) (h : step ds x = some y) :
    step ds (x.rename r) = some (y.rename r) := by
  rw [Term.rename_eq_subst, Term.rename_eq_subst]
  exact step_subst p.images h

theorem Par.rename (h : Par ds a c) {r : Ren (d+n) (d+m)} (p : Ren.Fixed r) :
    Par ds (a.rename r) (c.rename r) := by
  induction h generalizing m with
  | var => exact .var
  | univ => exact .univ
  | pi _ _ ha hb => exact .pi (ha p) (hb p.lift)
  | lam _ _ ha hb => exact .lam (ha p) (hb p.lift)
  | app _ _ ha hb => exact .app (ha p) (hb p)
  | beta _ _ hb hx => rw [Term.rename_instantiate]; exact .beta (hb p.lift) (hx p)
  | iota z _ _ t hf hx => exact .iota (renamed p z) (hf p) (hx p) (renamed p t)

private theorem lifted {s t : Subst (d+n) (d+m)} (h : ∀ j, Par ds (s j) (t j))
    (j : Fin (d+(n+1))) : Par ds (n := m+1) (Subst.lift s j) (Subst.lift t j) := by
  cases j using Fin.cases with
  | zero => exact .var
  | succ j => exact (h j).rename Ren.fixed_succ

theorem Par.subst (h : Par ds a c) {s t : Subst (d+n) (d+m)}
    (p : Fixed s) (q : Fixed t) (r : ∀ j, Par ds (s j) (t j)) :
    Par ds (a.subst s) (c.subst t) := by
  induction h generalizing m with
  | var => exact r _
  | univ => exact .univ
  | pi _ _ ha hb => exact .pi (ha p q r) (hb p.lift q.lift (lifted r))
  | lam _ _ ha hb => exact .lam (ha p q r) (hb p.lift q.lift (lifted r))
  | app _ _ ha hb => exact .app (ha p q r) (hb p q r)
  | beta _ _ hb hx =>
    rw [Term.subst_instantiate]
    exact .beta (hb p.lift q.lift (lifted r)) (hx p q r)
  | iota l _ _ z hf hx =>
    exact .iota (step_subst p l) (hf p q r) (hx p q r) (step_subst q z)

theorem Par.inst (h : Par ds b e) (g : Par ds x y) :
    Par ds (b.instantiate x) (e.instantiate y) := by
  apply h.subst (Subst.preserves_instantiate x) (Subst.preserves_instantiate y)
  intro j
  cases j using Fin.cases with
  | zero => exact g
  | succ => exact .var

inductive ArgsRel {k} (F : Term k → Term k → Prop) : Args k → Args k → Prop where
  | nil : ArgsRel F [] []
  | cons {q x y xs ys} (h : F x y) (hs : ArgsRel F xs ys) :
      ArgsRel F ((q,x)::xs) ((q,y)::ys)

variable {j : Fin d} {xs ys zs : Args (d+n)}

theorem ArgsRel.snoc {F : Term (d+n) → Term (d+n) → Prop} (e : ArgsRel F xs ys) (q : Grade)
    (h : F x y) : ArgsRel F (xs ++ [(q,x)]) (ys ++ [(q,y)]) := by
  induction e with
  | nil => exact .cons h .nil
  | cons p _ ih => exact .cons p ih

theorem Par.spine_inv (H : ∀ (zs : Args (d+n)), zs.length ≤ xs.length →
    ∀ v, step ds (applyArgs (head j) zs) ≠ some v)
    (r : Par ds (applyArgs (head j) xs) y) :
    ∃ ys, y = applyArgs (head j) ys ∧ ArgsRel (Par ds) xs ys := by
  rw [← List.reverse_reverse xs] at H r ⊢
  generalize xs.reverse = rs at H r ⊢
  induction rs generalizing y with
  | nil =>
    change Par ds (.var _) y at r
    cases r
    exact ⟨[],rfl,.nil⟩
  | cons p rs ih =>
    obtain ⟨q,x⟩ := p
    rw [List.reverse_cons] at H r ⊢
    rw [Dispatch.append] at r
    change Par ds (.app q (applyArgs (head j) rs.reverse) x) y at r
    generalize he : applyArgs (head j) rs.reverse = f at r
    cases r with
    | app h g =>
      subst f
      obtain ⟨ys,rfl,w⟩ := ih (fun zs l => H zs (by simp at l ⊢; omega)) h
      exact ⟨ys ++ [(q,_)],by rw [Dispatch.append]; rfl, w.snoc q g⟩
    | beta => exact (no_lam he).elim
    | iota r _ _ _ =>
      subst f
      apply False.elim
      apply H _ (Nat.le_refl _) _
      rw [Dispatch.append]
      exact r

namespace ArgsRel
variable {us vs : Args (d+n)}

theorem grades (h : ArgsRel (Par ds) xs ys) : xs.map Prod.fst = ys.map Prod.fst := by
  induction h <;> simp_all

theorem take (h : ArgsRel (Par ds) xs ys) (k : Nat) :
    ArgsRel (Par ds) (xs.take k) (ys.take k) := by
  induction h generalizing k with
  | nil => simp; exact .nil
  | cons p _ ih => cases k; exact .nil; exact .cons p (ih _)

theorem drop (h : ArgsRel (Par ds) xs ys) (k : Nat) :
    ArgsRel (Par ds) (xs.drop k) (ys.drop k) := by
  induction h generalizing k with
  | nil => simp; exact .nil
  | cons p r ih => cases k; exact .cons p r; exact ih _

theorem argAt (h : ArgsRel (Par ds) xs ys) (k : Nat) :
    Par ds (arg xs k) (arg ys k) := by
  induction h generalizing k with
  | nil => exact .univ
  | cons p _ ih => cases k; exact p; exact ih _

theorem apps (h : ArgsRel (Par ds) xs ys) (p : Par ds x y) :
    Par ds (applyArgs x xs) (applyArgs y ys) := by
  induction h generalizing x y with
  | nil => exact p
  | cons r _ ih => exact ih (.app p r)

private theorem supply_rel (D : Family d) {k l} (fs : Fields d l k)
    {s t : Subst (d+k) (d+n)} (p : Fixed s) (q : Fixed t)
    (e : ∀ i, Par ds (s i) (t i)) (h : ArgsRel (Par ds) xs ys)
    (r : Par ds a c) (g : Par ds x y) :
    Par ds (supply D a x s fs xs) (supply D c y t fs ys) := by
  have up {k} {s t : Subst (d+k) (d+n)} {x y} (e : ∀ i, Par ds (s i) (t i))
      (g : Par ds x y) (i : Fin (d+(k+1))) :
      Par ds (Slot.cons x s i) (Slot.cons y t i) := by
    cases i using Fin.cases; exact g; exact e _
  have fixed {k} {s : Subst (d+k) (d+n)} (x) (p : Fixed s) :
      Fixed (n := k+1) (Slot.cons x s) := by
    intro i; rw [Slot.decl_succ]; exact p i
  induction fs generalizing x y xs ys with
  | result => cases h <;> exact g
  | field _ _ _ ih | child _ ix _ ih =>
    cases h with
    | nil => exact g
    | cons w v =>
      apply ih (fixed _ p) (fixed _ q) (up e w) v
      first
      | exact .app g w
      | apply Par.app (.app g w)
        apply Par.app _ w
        cases ix
        · exact r
        · exact .app r ((Par.refl _).subst p q e)

theorem contract_rel (D : Family d) (c : D.Ctor)
    (h : ArgsRel (Par ds) xs ys) (g : ArgsRel (Par ds) us vs) :
    Par ds (contract D.rule c xs us) (contract D.rule c ys vs) := by
  dsimp only [contract,Family.rule,Rule.key]
  apply supply_rel D c.fields (Subst.preserves_ofLocals _ _) (Subst.preserves_ofLocals _ _)
    _ (g.drop _) ((h.take _).apps .var) (h.argAt _)
  intro i
  cases i using Slot.cases (d := d) (n := D.arity) with
  | l i => simp only [Subst.ofLocals_loc]; exact g.argAt _
  | g i => simp only [Subst.ofLocals,Slot.split_decl]; exact .var

end ArgsRel
end Linea.Core
