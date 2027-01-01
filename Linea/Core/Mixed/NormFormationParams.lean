import Linea.Core.Mixed.NormGraph
import Linea.Core.Mixed.MarkReduction
import Linea.Core.Parameters

/-! Open a uniform parameter telescope over a mixed table. The declaration
order counts levels from the first slot, in reverse variable order. -/
namespace Linea.Core.Mixed.Marked

abbrev Application.interpret {d n : Nat} {ds : Library d} (M : Atoms ds)
    (a t : Term (d+n)) := Comp M t a

/-- Computability of the local parameter slots, with no requirement on other entries. -/
abbrev ParamComp {d k n : Nat} {ds : Library d} (M : Atoms ds) (p : Parameters d k)
    (s : Subst (d+k) (d+n)) :=
  ∀ i : Fin k, Comp M (s (Slot.loc i)) (((p.context (types ds)) (Slot.loc i)).subst s)

open Dispatch
variable {d k n m : Nat} {ds : Library d} {M : Atoms ds} {p : Parameters d k}
  {s : Subst (d+k) (d+n)} {r : Ren (d+n) (d+m)}

theorem valuesLen (p : Parameters d k) (s : Subst (d+k) (d+n)) :
    (p.values s).length = k := by
  induction p with
  | nil => rfl
  | snoc _ _ ih => rw [Parameters.values,List.length_append,ih,List.length_singleton]

theorem valuesMove (p : Parameters d k) (s : Subst (d+k) (d+n)) (r : Ren (d+n) (d+m)) :
    (p.values s).map (Term.rename r) = p.values (fun i => (s i).rename r) := by
  induction p with
  | nil => rfl
  | snoc _ _ ih => rw [Parameters.values,Parameters.values,List.map_append,ih]; rfl

theorem manyMove {l j : Nat} (q : Grade) (t : Term l) (xs : List (Term l)) (r : Ren l j) :
    (many q t xs).rename r = many q (t.rename r) (xs.map (Term.rename r)) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => exact ih (.app q t x)

private theorem fixedTail {s : Subst (d+(k+1)) (d+n)} (h : Fixed s) :
    Fixed (d := d) (n := k) (m := n) (fun i => s i.succ) := by
  intro j
  change s (Slot.decl j).succ = _
  rw [← Slot.decl_succ]
  exact h j

private theorem valuesInj (p : Parameters d k) {t : Subst (d+k) (d+n)}
    (hs : Fixed s) (ht : Fixed t) (e : p.values s = p.values t) : s = t := by
  induction p with
  | nil =>
    funext i
    cases i using Slot.cases (d := d) (n := 0) with
    | g j => exact (hs j).trans (ht j).symm
    | l j => exact Fin.elim0 j
  | @snoc k p a ih =>
    rw [Parameters.values,Parameters.values] at e
    replace e := List.append_inj e (by rw [valuesLen,valuesLen])
    have eq := ih (fixedTail hs) (fixedTail ht) e.1
    funext i
    cases i using Fin.cases with
    | zero => exact (List.cons.inj e.2).1
    | succ j => exact congrFun eq j

theorem envValues (p : Parameters d k) (hs : Fixed s) : env k (p.values s) = s :=
  valuesInj p (env_fixed _) hs (p.back _ (valuesLen p s))

theorem fixedMove (hs : Fixed s) (u : LocalRen r) :
    Fixed (d := d) (n := k) (m := m) (fun i => (s i).rename r) :=
  fun j => (congrArg (Term.rename r) (hs j)).trans (congrArg Term.var (u.fixed _))

theorem ParamComp.move (h : ParamComp M p s) (u : LocalRen r) :
    ParamComp M p (fun i => (s i).rename r) := by
  intro i
  rw [← Term.rename_subst]
  exact (h i).move u

theorem ParamComp.push (h : ParamComp M p s) {a : Term (d+k)} {x : Term (d+n)}
    (v : Comp M x (a.subst s)) :
    ParamComp M (.snoc p a) (Slot.cons x s) := by
  have e (t : Term (d+k)) : t.weaken.subst (Slot.cons x s) = t.subst s := by
    rw [Term.weaken,Term.subst_rename]
    rfl
  intro i
  cases i using Fin.cases with
  | zero =>
    change Comp M x (a.weaken.subst (Slot.cons x s))
    rw [e]
    exact v
  | succ i =>
    change Comp M (s (Slot.loc i)) (((p.context (types ds)) (Slot.loc i)).weaken.subst (Slot.cons x s))
    rw [e]
    exact h i

theorem ParamComp.sn (h : ParamComp M p s) :
    ∀ x ∈ p.values s, StronglyNormalizing (program ds) x := by
  have all (i : Fin k) := (h i).sn
  clear h
  induction p with
  | nil => simp [Parameters.values]
  | snoc p a ih =>
    intro x hx
    rw [Parameters.values,List.mem_append,List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ih (s := fun i => s i.succ) (fun i => all i.succ) x hx
    · exact all 0

theorem ParamComp.prefix (h : ParamComp M p s) (key : Key d)
    (short : Short (program ds) key.level k) :
    Prefix (program ds) key.level k (many .zero key.term (p.values s)) := by
  have all := h.sn
  clear h
  induction p with
  | nil => exact Prefix.head _
  | @snoc k p a ih =>
    rw [Parameters.values] at all ⊢
    have prev := ih (s := fun i => s i.succ)
      (fun D e => Nat.le_of_succ_le (short D e))
      (fun x hx => all x (List.mem_append_left _ hx))
    rw [many,uniform,List.map_append,Dispatch.append]
    exact prev.arg short .zero (all _ (List.mem_append_right _ (List.mem_singleton_self _)))

/-- To introduce a declaration at a parameter telescope, check the full
application in every local context. Strict prefixes only require that
dispatch cannot fire before the next parameter. -/
theorem introParams (M : Atoms ds) (p : Parameters d k) (A : Term (d+k)) (key : Key d)
    (g : ∃ P, Top M (n := 0) (p.bind A) P)
    (short : ∀ j, j < k → Short (program ds) key.level j)
    (body : ∀ {n} (s : Subst (d+k) (d+n)), Fixed s → ParamComp M p s →
      (∃ P, Top M (A.subst s) P) →
      Comp M (many .zero key.term (p.values s)) (A.subst s)) :
    Comp M (n := 0) key.term (p.bind A) := by
  induction p with
  | nil =>
    rw [Parameters.bind] at g
    have e := body (n := 0) Term.var (fun _ => rfl) (fun i => Fin.elim0 i)
      (by rw [Term.subst_var]; exact g)
    rw [Term.subst_var] at e
    exact e
  | @snoc k p a ih =>
    refine ih (.pi .zero a A) g (fun j hj => short j (Nat.lt_succ_of_lt hj)) ?_
    intro n s hs h top
    rw [Term.subst] at top ⊢
    refine introAction top (h.prefix key (short k (Nat.lt_succ_self k))).sn ?_
    intro m r u x hx gx
    rw [Term.rename_subst] at hx
    rw [Term.rename_subst,← Subst.lift_rename,Term.open_sub] at gx ⊢
    have hs' : Fixed (d := d) (n := k+1) (m := m) (Slot.cons x (fun i => (s i).rename r)) := by
      intro j
      rw [Slot.decl_succ,Slot.cons_succ]
      exact fixedMove hs u j
    have y := body _ hs' ((h.move u).push hx) gx
    rw [manyMove,valuesMove,Key.term,Term.rename,u.fixed]
    rw [Parameters.values,many,uniform,List.map_append,Dispatch.append] at y
    exact y

/-- Every declaration strictly before the given level is computable. -/
abbrev Prior (M : Atoms ds) (l : Fin d) := ∀ i : Fin d, i.rev.val < l.val →
    Comp M (n := 0) (.var i) (types ds i)

def GoodAt (M : Atoms ds) {k : Nat} (s : Subst (d+k) (d+n)) :
    (a : Option (Term (d+k))) → Index d a.isSome n → Prop
  | none, .none => True
  | some A, .atTerm x => Comp M x (A.subst s)

abbrev GoodIndex (M : Atoms ds) (D : Family d) (s : Subst (d+D.arity) (d+n)) :=
  GoodAt M s D.index

end Linea.Core.Mixed.Marked
