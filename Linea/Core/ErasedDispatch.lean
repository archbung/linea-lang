import Linea.Core.Erasure

/-! Use the existing dispatcher on erased spines. For erased scrutiny
reconstruct the only possible constructor from the selected head. No
runtime inspection of the missing argument or index is needed. -/
namespace Linea.Core.Runtime
open Dispatch
variable {d n k : Nat} {b : Bool} {ds : Families d} {r : Rule d}
  {c : r.owner.Ctor} {xs ys : Args (d+n)} {x y : Term (d+n)}

def patch (ds : Families d) : Term (d+n) → Term (d+n)
  | .app .zero f _ =>
    let tag := do
      let (j,_) ← view (d := d) f []
      let rule ← find ds j
      let ctor ← rule.owner.ctors.head?
      return applyArgs (head ctor.key.level) (List.replicate rule.owner.arity (.zero,dummy))
    .app .zero f (tag.getD dummy)
  | t => t

theorem patch_same (ds : Families d) (x : Term (d+n)) :
    erase (patch ds x) = erase x := by
  cases x with
  | app q => cases q <;> rfl
  | _ => rfl

def root (ds : Families d) (x : Term (d+n)) : Option (Term (d+n)) :=
  (Dispatch.step ds (patch ds x)).map erase

/-- Preserve each slot and its grade, masking only the erased arguments. -/
def eraseArg (p : Grade × Term k) := (p.1,mask p.1 (erase p.2))

theorem eraseApplyArgs (f : Term k) (xs : Args k) :
    erase (applyArgs f xs) = applyArgs (erase f) (xs.map eraseArg) := by
  induction xs generalizing f with
  | nil => rfl
  | cons p ps ih => exact ih (.app p.1 f p.2)

theorem eraseArg_grades (xs : Args k) : (xs.map eraseArg).map Prod.fst = xs.map Prod.fst := by
  rw [List.map_map]; rfl

private theorem selectedMethod {D : Family d} {i : Nat}
    (h : xs.map Prod.fst = elimGrades D) (hi : i < D.ctors.length) :
    arg (xs.map eraseArg) (D.arity+1+i) = erase (arg xs (D.arity+1+i)) := by
  have e : (xs.map Prod.fst)[D.arity+1+i]? = some D.methodGrade := by
    rw [h,elimGrades,List.append_assoc,List.getElem?_append_right (by simp),
      List.length_replicate,Nat.add_sub_cancel_left,List.getElem?_append_left (by simpa),
      List.getElem?_replicate_of_lt hi]
  rw [List.getElem?_map] at e
  simp only [arg,List.getElem?_map]
  cases h : xs[D.arity+1+i]? with
  | none => simp [h] at e
  | some p =>
    obtain ⟨q,t⟩ := p
    simp [h] at e
    subst q
    simp only [eraseArg,Option.map_some,Option.getD_some,mask,Family.methodGrade]
    split <;> rfl

private theorem fields (D : Family d) (recursor f : Term (d+n))
    (s t : Subst (d+k) (d+n)) (fs : Fields d b k) (us : Args (d+n))
    (h : us.map Prod.fst = fieldGrades fs) :
    ∀ g, erase g = erase f → erase (supply D (erase recursor) g t fs (us.map eraseArg)) =
      erase (supply D recursor f s fs us) := by
  intro g hg
  induction fs generalizing f g us with
  | result => cases us <;> simp [supply,hg]
  | field q A fs ih =>
    cases us with
    | nil => contradiction
    | cons p us =>
      obtain ⟨w,x⟩ := p
      obtain ⟨rfl,tail⟩ := List.cons.inj h
      rw [List.map_cons,supply,supply]
      have eq : erase (.app (D.fieldGrade w) g (eraseArg (w,x)).2) =
          erase (.app (D.fieldGrade w) f x) := by
        cases e : D.scrut <;> cases w <;> simp [Family.fieldGrade,e,Grade.times,eraseArg,mask,erase,hg]
      apply ih <;> assumption
  | child q i fs ih =>
    cases us with
    | nil => contradiction
    | cons p us =>
      obtain ⟨w,x⟩ := p
      obtain ⟨rfl,tail⟩ := List.cons.inj h
      rw [List.map_cons,supply,supply]
      let m := Term.app (D.fieldGrade w) (.app (D.childGrade w) f x)
        (.app D.scrut (i.applyTo recursor s) x)
      generalize ht : (eraseArg (w,x)).2 = z
      have eq : erase (.app (D.fieldGrade w) (.app (D.childGrade w) g z)
          (.app D.scrut (i.applyTo (erase recursor) t) z)) = erase m := by
        subst z
        cases i <;> cases e : D.scrut <;> cases w <;>
          simp [m,Family.childGrade,Family.fieldGrade,e,Grade.times,eraseArg,mask,erase,Index.applyTo,hg]
      apply ih
      · exact tail
      · exact eq

/-- A matched data rule computes the same erased answer on masked spines. -/
theorem eraseContract (h : Match ds r c xs ys) :
    erase (contract r c (xs.map eraseArg) (ys.map eraseArg)) = erase (contract r c xs ys) := by
  have hit := List.find?_some h.ctor
  have bound : r.owner.ctors.findIdx (fun a => a.key.level.val == c.key.level.val)
      < r.owner.ctors.length :=
    List.findIdx_lt_length_of_exists ⟨c,List.mem_of_find?_eq_some h.ctor,hit⟩
  have rest : (ys.drop r.owner.arity).map Prod.fst = fieldGrades c.fields := by
    rw [List.map_drop,h.fields,ctorGrades,List.drop_left' (by simp)]
  dsimp only [contract]
  rw [← List.map_take,← List.map_drop,selectedMethod h.methods bound]
  have recEq (us : Args (d+n)) :
      applyArgs r.key.term (us.map eraseArg) = erase (applyArgs r.key.term us) := by
    rw [eraseApplyArgs]; rfl
  rw [recEq]
  apply fields _ _ _ _ _ _ _ rest
  exact again _

/-- Admission applies to every slot of a family, including an additional
erased rule alongside the linear and unrestricted rules. -/
theorem singleton (ok : ds.admit = true) {j : Fin d} (e : find ds j = some r)
    (z : r.scrut = .zero) : ∃ key ix, r.owner.ctors = [⟨key,.result ix⟩] := by
  obtain ⟨D,hd,hr⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some e)
  rw [D.owns hr]
  exact Families.erased ok hd hr z

theorem eraseArg_parameters (us : Args k) (l : Nat)
    (h : us.map Prod.fst = List.replicate l Grade.zero) :
    us.map eraseArg = List.replicate l (.zero,dummy) := by
  induction l generalizing us with
  | zero => simp at h; simp [h]
  | succ l ih =>
    rw [List.replicate_succ] at h ⊢
    cases us with
    | nil => contradiction
    | cons p ps =>
      obtain ⟨q,x⟩ := p
      simp only [List.map_cons,List.cons.injEq] at h
      rw [List.map_cons,ih _ h.2]
      simp [eraseArg,mask,h.1]

private theorem restore (ok : ds.admit = true) (h : Match ds r c xs ys) :
    patch ds (erase (call r c xs ys)) = call r c (xs.map eraseArg) (ys.map eraseArg) := by
  rw [call,erase,eraseApplyArgs,eraseApplyArgs,call]
  have hd (i : Fin d) : erase (head (n := n) i) = head (n := n) i := rfl
  rw [hd,hd]
  cases e : r.scrut with
  | one | many => rfl
  | zero =>
    obtain ⟨key,ix,unique⟩ := singleton ok h.elim e
    have mem := List.mem_of_find?_eq_some h.ctor
    rw [unique] at mem
    have eq := List.mem_singleton.mp mem
    subst c
    have params := h.fields
    simp only [ctorGrades,fieldGrades,List.append_nil] at params
    simp [patch,view_args,h.elim,unique,eraseArg_parameters _ _ params]

/-- A successful generated step computes on the erased arguments. -/
theorem forwardRoot (ok : ds.admit = true) (h : Dispatch.step ds x = some y) :
    root ds (erase x) = some (erase y) := by
  obtain ⟨r,c,xs,ys,p,rfl,rfl⟩ := parts h
  have q : Match ds r c (xs.map eraseArg) (ys.map eraseArg) :=
    ⟨p.elim,p.ctor,(eraseArg_grades xs).trans p.methods,(eraseArg_grades ys).trans p.fields⟩
  rw [root,restore ok p,q.step,Option.map_some,eraseContract p]

end Linea.Core.Runtime
