import Linea.Core.Admission

/-! Root ι for a saturated eliminator and constructor. Indices on recursive
calls come from the constructor's field environment. The eliminator retains
its own parameters, even when the two spellings differ by conversion. -/
namespace Linea.Core.Dispatch

abbrev Args (k : Nat) := List (Grade × Term k)
variable {d n m k : Nat} {b : Bool}

def spine : Term k → Args k → Option (Fin k × Args k)
  | .app q f x, xs => spine f ((q,x) :: xs)
  | .var i, xs => some (i, xs)
  | _, _ => none

def view (t : Term (d+n)) (xs : Args (d+n)) : Option (Fin d × Args (d+n)) :=
  match spine t xs with
  | some (i, ys) => Slot.split (fun _ => none) (fun c => some (c, ys)) i
  | none => none

def applyArgs (f : Term k) (xs : Args k) : Term k :=
  xs.foldl (fun t arg => .app arg.1 t arg.2) f

def fieldGrades {k} : Fields d b k → List Grade
  | .result _ => []
  | .field q _ rest | .child q _ rest => q :: fieldGrades rest

def elimGrades (D : Family d) :=
  List.replicate (D.arity+1) Grade.zero ++ List.replicate D.ctors.length D.methodGrade ++
    (if D.index.isSome then [.zero] else [])

def ctorGrades (D : Family d) (c : D.Ctor) :=
  List.replicate D.arity Grade.zero ++ fieldGrades c.fields

def supply (D : Family d) {k} (recursor method : Term (d+n)) (env : Subst (d+k) (d+n)) :
    Fields d b k → Args (d+n) → Term (d+n)
  | .field q _ rest, (_,x) :: xs =>
    supply D (k := k+1) recursor (.app (D.fieldGrade q) method x) (Slot.cons x env) rest xs
  | .child q i rest, (_,x) :: xs =>
    let answer := Term.app D.scrut (i.applyTo recursor env) x
    supply D (k := k+1) recursor (.app (D.fieldGrade q) (.app (D.childGrade q) method x) answer)
      (Slot.cons x env) rest xs
  | _, _ => method

/-- For a missing parameter or method the argument count check in step
fails before contract is called. -/
def arg (xs : Args k) (i : Nat) := (xs[i]?.map Prod.snd).getD (.univ 0)

def parameters (k : Nat) (xs : Args (d+n)) : Subst (d+k) (d+n) :=
  Subst.ofLocals (Nat.le_refl d) (fun j => arg xs (k-1-j.val))

def contract (r : Rule d) (c : r.owner.Ctor) (xs ys : Args (d+n)) : Term (d+n) :=
  let D := r.owner
  let recursor := applyArgs r.key.term (xs.take (D.arity+1+D.ctors.length))
  let choice := D.ctors.findIdx (fun a => a.key.level.val == c.key.level.val)
  let method := arg xs (D.arity+1+choice)
  supply r.scheme recursor method (parameters D.arity ys) c.fields (ys.drop D.arity)

def pick (D : Family d) (j : Fin d) :=
  D.ctors.find? (fun c => c.key.level.val == j.val)

def fire (r : Rule d) (a : Fin d) (q : Grade) (xs ys : Args (d+n)) :=
  match pick r.owner a with
  | none => none
  | some c =>
    if q = r.scrut ∧ xs.map Prod.fst = elimGrades r.owner ∧ ys.map Prod.fst = ctorGrades r.owner c
    then some (contract r c xs ys)
    else none

def step (ds : Library d) : Term (d+n) → Option (Term (d+n))
  | .app q f x =>
    match view (d := d) f [], view (d := d) x [] with
    | some (e, xs), some (a, ys) =>
      match find ds e with
      | none => none
      | some r => fire r a q xs ys
    | _, _ => none
  | _ => none

def replace (s : Subst n m) (xs : Args n) : Args m :=
  xs.map (fun a => (a.1, a.2.subst s))

variable {s : Subst (d+n) (d+m)}

theorem view_subst (p : Subst.Preserves (Nat.le_refl d) s) (t : Term (d+n))
    (xs : Args (d+n)) {c : Fin d} {ys : Args (d+n)} (e : view t xs = some (c, ys)) :
    view (t.subst s) (replace s xs) = some (c, replace s ys) := by
  cases t with
  | var i =>
    induction i using Slot.cases (d := d) (n := n) with
    | l i => simp [view, spine, Slot.split_loc] at e
    | g j =>
      simp [view, spine, Slot.split_decl] at e
      obtain ⟨rfl, rfl⟩ := e
      simp only [Term.subst, p j, view, spine, Slot.split_decl]
      rfl
  | app q f x =>
    exact view_subst p f ((q,x) :: xs) e
  | _ => simp [view, spine] at e
termination_by sizeOf t

theorem apply_subst {j} (r : Subst k j) (xs : Args k) (f : Term k) :
    (applyArgs f xs).subst r = applyArgs (f.subst r) (replace r xs) := by
  induction xs generalizing f with
  | nil => rfl
  | cons a xs ih => exact ih (.app a.1 f a.2)

theorem arg_subst {j} (r : Subst k j) (xs : Args k) (i : Nat) :
    (arg xs i).subst r = arg (replace r xs) i := by
  simp only [arg, replace, List.getElem?_map]
  cases xs[i]? <;> rfl

theorem parameters_subst (p : Subst.Preserves (Nat.le_refl d) s) (xs : Args (d+n)) :
    (fun i => (parameters (d := d) k xs i).subst s) = parameters k (replace s xs) := by
  funext i
  induction i using Slot.cases (d := d) (n := k) with
  | l i => simp only [parameters, Subst.ofLocals_loc, arg_subst]
  | g c =>
    simp only [parameters, Subst.ofLocals, Slot.split_decl, Term.subst]
    exact p c

theorem index_subst (i : Index d b k) (r : Term (d+n)) (env : Subst (d+k) (d+n)) :
    (i.applyTo r env).subst s = i.applyTo (r.subst s) (fun j => (env j).subst s) := by
  cases i <;> simp only [Index.applyTo, Term.subst, Term.subst_subst]

theorem extend_subst (x : Term (d+n)) (env : Subst (d+k) (d+n)) :
    (fun j => (Slot.cons x env j).subst s) = Slot.cons (x.subst s) (fun j => (env j).subst s) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem supply_subst (D : Family d) (fs : Fields d b k) (r f : Term (d+n))
    (env : Subst (d+k) (d+n)) (xs : Args (d+n)) :
    (supply D r f env fs xs).subst s =
    supply D (r.subst s) (f.subst s) (fun j => (env j).subst s) fs (replace s xs) := by
  induction fs generalizing f xs with
  | result => cases xs <;> rfl
  | field _ _ _ ih | child _ _ _ ih =>
    cases xs with
    | nil => rfl
    | cons a xs =>
      rw [supply, ih]
      simp only [Term.subst, index_subst, replace, List.map_cons, supply]
      congr 1
      exact extend_subst (s := s) a.2 env

theorem contract_subst (p : Subst.Preserves (Nat.le_refl d) s) (r : Rule d)
    (c : r.owner.Ctor) (xs ys : Args (d+n)) :
    (contract r c xs ys).subst s = contract r c (replace s xs) (replace s ys) := by
  dsimp only [contract]
  rw [supply_subst, apply_subst, arg_subst, parameters_subst p]
  simp only [Key.term, Term.subst, p r.key.level, replace, List.map_take, List.map_drop]
  rfl

/-- A successful root step survives any substitution that fixes the
declaration prefix. A substitution can also expose a new redex. -/
theorem step_subst {ds : Library d} {t u : Term (d+n)}
    (p : Subst.Preserves (Nat.le_refl d) s) (h : step ds t = some u) :
    step ds (t.subst s) = some (u.subst s) := by
  cases t with
  | app q f x =>
    rw [step] at h
    split at h <;> try contradiction
    rename_i e xs a ys hf hx
    split at h <;> try contradiction
    rename_i D hd
    rw [fire] at h
    split at h <;> try contradiction
    rename_i c hc
    split at h <;> try contradiction
    rename_i ok
    cases h
    rw [Term.subst, step]
    have vf := view_subst p f [] hf
    have vx := view_subst p x [] hx
    rw [show replace s [] = [] from rfl] at vf vx
    rw [vf, vx, contract_subst p]
    simp only [hd, fire, hc]
    have grades (zs : Args (d+n)) : (replace s zs).map Prod.fst = zs.map Prod.fst := by
      rw [replace, List.map_map]
      rfl
    rw [grades, grades, ite_eq_left ok]
  | _ => simp [step] at h

end Linea.Core.Dispatch

namespace Linea.Core.Program
variable {d n m : Nat}

def step (p : Program d) (t : Term (d+n)) := Dispatch.step p.families t

theorem step_subst (p : Program d) {s : Subst (d+n) (d+m)} {t u : Term (d+n)}
    (hs : Subst.Preserves (Nat.le_refl d) s) (h : p.step t = some u) :
    p.step (t.subst s) = some (u.subst s) := Dispatch.step_subst hs h

end Linea.Core.Program
