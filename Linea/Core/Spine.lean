import Linea.Core.Reduction

/-! Inversion of generated dispatch. Each successful step has two saturated
declaration spines. Levels, rather than external names, select the rules. -/
namespace Linea.Core.Dispatch
variable {d n k : Nat} {ds : Library d} {x y : Term (d+n)}
  {D : Family d} {c : D.Ctor} {j : Fin d} {xs ys : Args (d+n)}

abbrev head (j : Fin d) : Term (d+n) := .var (Slot.decl j)

theorem append (f : Term k) (xs ys : Args k) :
    applyArgs f (xs ++ ys) = applyArgs (applyArgs f xs) ys := List.foldl_append

theorem view_args (j : Fin d) (xs ys : Args (d+n)) :
    view (applyArgs (head j) xs) ys = some (j, xs ++ ys) := by
  suffices h : ∀ (f : Term (d+n)), spine (applyArgs f xs) ys = spine f (xs ++ ys) by
    simp only [view, h, head, spine, Slot.split_decl]
  intro f
  induction xs generalizing f with
  | nil => rfl
  | cons p _ ih => exact ih _

theorem from_view {x : Term (d+n)} {ys : Args (d+n)} (e : view x ys = some (j,xs)) :
    applyArgs x ys = applyArgs (head j) xs := by
  cases x with
  | var i =>
    cases i using Slot.cases (d := d) (n := n) with
    | l i => simp [view,spine,Slot.split_loc] at e
    | g i =>
      simp [view,spine,Slot.split_decl] at e
      obtain ⟨rfl,rfl⟩ := e
      rfl
  | app q f z => exact from_view (x := f) (ys := (q,z)::ys) e
  | _ => simp [view,spine] at e
termination_by sizeOf x

def find (ds : Library d) (j : Fin d) :=
  ds.find? (fun D => D.elim.level.val == j.val)

def pick (D : Family d) (j : Fin d) :=
  D.ctors.find? (fun c => c.key.level.val == j.val)

structure Match (ds : Library d) (D : Family d) (c : D.Ctor) (xs ys : Args (d+n)) : Prop where
  elim : find ds D.elim.level = some D
  ctor : pick D c.key.level = some c
  methods : xs.map Prod.fst = elimGrades D
  fields : ys.map Prod.fst = ctorGrades D c

def call (D : Family d) (c : D.Ctor) (xs ys : Args (d+n)) :=
  Term.app D.scrut (applyArgs (head D.elim.level) xs) (applyArgs (head c.key.level) ys)

theorem Match.step (h : Match ds D c xs ys) :
    step ds (call D c xs ys) = some (contract D c xs ys) := by
  rw [call,Dispatch.step,view_args,view_args,List.append_nil,List.append_nil]
  obtain ⟨e,k,hx,hy⟩ := h
  unfold find at e
  unfold pick at k
  simp only [e,k,hx,hy,and_self,ite_true]

theorem parts (h : step ds x = some y) :
    ∃ (D : Family d) (c : D.Ctor) (xs ys : Args (d+n)), Match ds D c xs ys ∧
      x = call D c xs ys ∧ y = contract D c xs ys := by
  cases x with
  | app q f z =>
    rw [step] at h
    split at h <;> try contradiction
    rename_i e xs a ys hf hz
    split at h <;> try contradiction
    rename_i D hd
    split at h <;> try contradiction
    rename_i c hc
    split at h <;> try contradiction
    rename_i ok
    obtain ⟨rfl,hx,hy⟩ := ok
    have he : D.elim.level = e := by
      have z := List.find?_some hd
      exact Fin.ext (Nat.eq_of_beq_eq_true z)
    have ha : c.key.level = a := by
      have z := List.find?_some hc
      exact Fin.ext (Nat.eq_of_beq_eq_true z)
    subst e a
    exact ⟨D,c,xs,ys,⟨hd,hc,hx,hy⟩,by
      change Term.app _ (applyArgs f []) (applyArgs z []) = _
      rw [from_view hf,from_view hz]; rfl,
      (Option.some.inj h).symm⟩
  | _ => simp [step] at h

theorem head_inj {i : Fin d} (h : applyArgs (head i) xs = applyArgs (head j) ys) :
    i = j ∧ xs = ys := by
  have e := congrArg (fun t => view (d := d) t []) h
  simpa only [view_args, List.append_nil, Option.some.injEq, Prod.mk.injEq] using e

theorem no_lam {q a b} (e : applyArgs (head j) xs = .lam q a b) : False := by
  have h := view_args j xs []
  rw [e] at h
  contradiction

theorem step_head (r : step ds (applyArgs (head j) xs) = some y) :
    ∃ D, find ds j = some D ∧ xs.length = (elimGrades D).length + 1 := by
  obtain ⟨D,c,us,vs,h,e,_⟩ := parts r
  have eq : applyArgs (head j) xs = applyArgs (head D.elim.level)
      (us ++ [(D.scrut,applyArgs (head c.key.level) vs)]) := by rw [append]; exact e
  obtain ⟨rfl,rfl⟩ := head_inj eq
  exact ⟨_,h.elim,by simp [← h.methods]⟩

def keys (B : Family d) := B.entries.map (fun p => p.1.level.val)

theorem layout (B : Family d) : keys B =
    (B.key.level.val :: B.ctors.map (fun c => c.key.level.val)) ++ [B.elim.level.val] := by
  simp [keys,Family.entries,List.map_map,Function.comp_def]

theorem nodup (ok : ds.load = true) : (ds.flatMap keys).Nodup := by
  unfold keys
  rw [← List.map_flatMap]
  have eq := (Library.layout ok).1
  unfold Library.entries at eq
  rw [eq]
  suffices ∀ k : Nat, (List.range k).Nodup from this d
  intro k
  induction k with
  | zero => exact .nil
  | succ k ih =>
    rw [List.range_succ,List.nodup_append]
    refine ⟨ih,by simp,?_⟩
    intro i hi j hj eq
    have lt := List.mem_range.mp hi
    have same := List.mem_singleton.mp hj
    omega

/-- Loading makes family and constructor levels disjoint from all eliminators. -/
theorem disjoint (ok : ds.load = true) (hd : D ∈ ds)
    (hj : j ∈ D.key.level :: D.ctors.map (fun c => c.key.level)) : find ds j = none := by
  have nd := nodup ok
  have m : j.val ∈ D.key.level.val :: D.ctors.map (fun c => c.key.level.val) := by
    simpa [List.map_map,Function.comp_def] using List.mem_map_of_mem (f := Fin.val) hj
  apply List.find?_eq_none.mpr
  intro B hb e
  have ej : B.elim.level.val = j.val := Nat.eq_of_beq_eq_true e
  have a : j.val ∈ keys D := by rw [layout]; exact List.mem_append_left _ m
  have b : j.val ∈ keys B := by simp [layout,ej]
  clear ok
  induction ds with
  | nil => contradiction
  | cons F ds ih =>
    rw [List.flatMap_cons, List.nodup_append] at nd
    rcases List.mem_cons.mp hd with h1|h1 <;> rcases List.mem_cons.mp hb with h2|h2 <;> subst_vars
    · have u := nd.1
      rw [layout,List.nodup_append] at u
      exact u.2.2 _ m _ (.head _) ej.symm
    · exact nd.2.2 _ a _ (List.mem_flatMap.mpr ⟨_,h2,b⟩) rfl
    · exact nd.2.2 _ b _ (List.mem_flatMap.mpr ⟨_,h1,a⟩) rfl
    · exact ih h1 nd.2.1 h2

end Linea.Core.Dispatch
