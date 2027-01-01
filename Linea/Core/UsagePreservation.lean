import Linea.Core.Methods

/-! Charge fields sequentially and carry the branch allowance separately.
Only a recursive block needs to fund both a selected method and its
recursive calls. -/
namespace Linea.Core.Usage
open Budget Dispatch
variable {d n k : Nat} {b : Bool} {S : Signature d} {ds : Families d} {D : Family d}
  {a v : Budget n} {r f x t : Term (d+n)}

private theorem erasedSupply (off : D.scrut = .zero) (hf : Demand S f a)
    (r : Term (d+n)) (s : Subst (d+k) (d+n)) (fs : Fields d b k) (xs : Args (d+n)) :
    Demand S (supply D r f s fs xs) a := by
  induction fs generalizing f xs with
  | result => cases xs <;> exact hf
  | field _ _ _ ih =>
    cases xs with
    | nil => exact hf
    | cons y ys =>
      simp only [supply, Family.fieldGrade, off, Grade.times]
      exact ih (hf.erased _) _ _
  | child _ _ _ ih =>
    cases xs with
    | nil => exact hf
    | cons y ys =>
      simp only [supply, Family.childGrade, Family.fieldGrade, off, Grade.times, reduceCtorEq, ite_false]
      exact ih ((hf.erased _).erased _) _ _

/-- The method budget is separate from the scaled cost of the scrutinee. -/
private def Funds (D : Family d) (S : Signature d) (a : Budget n) (t f : Term (d+n)) :=
  ∀ {v}, Demand S t v → Demand S f (add a (scale D.scrut v))

private theorem needed {q : Grade} (h : D.fieldGrade q ≠ .zero) : q ≠ .zero := by
  rintro rfl
  unfold Family.fieldGrade at h
  apply h
  cases D.scrut <;> rfl

private theorem fieldCost (D : Family d) (a v u : Budget n) (q : Grade) :
    add (add a (scale D.scrut v)) (scale (D.fieldGrade q) u) =
      add a (scale D.scrut (add v (scale q u))) := by
  funext i
  simp only [add,scale,Family.fieldGrade]
  cases D.scrut <;> cases a i <;> cases v i <;> cases u i <;> cases q <;> decide

-- The same method can occur again in the answer. Reusability pays for it.
private theorem childCost (D : Family d) (sat : Reusable a) (v u : Budget n) (q : Grade) :
    add (add (add a (scale D.scrut v)) (scale (D.childGrade q) u))
      (scale (D.fieldGrade q) (add a (scale D.scrut u))) =
      add a (scale D.scrut (add v (scale q u))) := by
  funext i
  have p : Grade.zero ≤ a i := sat i
  simp only [add,scale,Family.childGrade,Family.fieldGrade]
  revert p
  cases D.scrut <;> cases a i <;> cases v i <;> cases u i <;> cases q <;> decide

private theorem Funds.field {q} (h : Funds D S a t f) (p : Running S t) :
    Funds D S a (.app q t x) (.app (D.fieldGrade q) f x) := by
  intro v hv
  obtain ⟨_,_,ht,hx,l⟩ := p.split hv
  apply Paid.widen ((h ht).app (fun z => hx (needed z)))
  rw [fieldCost]
  exact fits_self.add (l.scale _)

private theorem Funds.child {q} (h : Funds D S a t f) (p : Running S t)
    (hr : Demand S r a) (sat : Reusable a) :
    Funds D S a (.app q t x)
      (.app (D.fieldGrade q) (.app (D.childGrade q) f x) (.app D.scrut r x)) := by
  intro v hv
  obtain ⟨_,_,ht,hx,l⟩ := p.split hv
  have child (z : D.childGrade q ≠ .zero) := hx (needed (D := D) (by
    unfold Family.childGrade at z
    split at z <;> first | assumption | contradiction))
  apply Paid.widen (((h ht).app child).app (fun z => hr.app (fun _ => hx (needed z))))
  rw [childCost D sat]
  exact fits_self.add (l.scale _)

private theorem liveSupply (hr : Demand S r a)
    (p : Running S t) (h : Funds D S a t f) (s : Subst (d+k) (d+n))
    (fs : Fields d b k) (xs : Args (d+n)) (grades : xs.map Prod.fst = fieldGrades fs)
    (sat : fs.recursive = true → Reusable a) (pay : Demand S (applyArgs t xs) v) :
    Demand S (supply D r f s fs xs) (add a (scale D.scrut v)) := by
  induction fs generalizing t f xs with
  | result =>
    cases xs with
    | nil => exact h pay
    | cons => contradiction
  | field q _ fs ih =>
    cases xs with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨_,x⟩ := y
      obtain ⟨rfl,e⟩ := List.cons.inj grades
      exact ih (p.app _ x) (h.field p) _ ys e sat pay
  | child q i fs ih =>
    cases xs with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨_,x⟩ := y
      obtain ⟨rfl,e⟩ := List.cons.inj grades
      have hi : Demand S (i.applyTo r s) a := by
        cases i with
        | none => exact hr
        | atTerm => exact hr.erased _
      exact ih (p.app _ x) (h.child p hi (sat rfl)) _ ys e (fun _ => sat rfl) pay

private theorem indexRun (p : Running S r) (i : Index d b n) :
    Running S (indexed r i) ∧ ∀ {a}, Demand S (indexed r i) a → Demand S r a := by
  cases i with
  | none => exact ⟨p,fun h => h⟩
  | atTerm => exact ⟨p.app _ _,fun h => p.unerase h⟩

/-- A successful root dispatch completes the method group and preserves
every accepted budget. Distinct levels prevent the scanner from treating
simultaneous constructor fields as mutually exclusive methods. -/
theorem distinctIota (nd : (ds.flatMap keys).Nodup) (e : step ds x = some t) :
    Running ds.signature x ∧ ∀ {a}, Demand ds.signature x a → Demand ds.signature t a := by
  obtain ⟨rule,c,ps,qs,P,ms,i,fs,f,hd,hc,hp,_,hm,hg,hf,rfl,rfl⟩ := decompose e
  obtain ⟨r,paid⟩ := methodBlock (P := P) hd hp hm (List.mem_of_getElem? hf)
  obtain ⟨p,k⟩ := indexRun r i
  refine ⟨p.app _ _,?_⟩
  intro a h
  obtain ⟨u,v,hu,hv,l⟩ := p.split h
  obtain ⟨method,sat⟩ := paid (k hu)
  apply Paid.widen _ l
  by_cases on : rule.scheme.scrut = .zero
  · rw [on,scale_zero,add_empty]
    exact erasedSupply on method _ _ _ _
  · have mem := List.mem_of_find?_eq_some hc
    have sep := disjoint_of_nodup nd (selected hd).1
      (.tail _ (List.mem_map_of_mem mem))
    have startEq : scan (n := n) ds.signature c.key.term = .run (.var (Slot.decl c.key.level)) := by
      simp [Key.term,scan,Slot.split_decl,start,Families.signature,sep]
    have run : Running (n := n) ds.signature c.key.term := by
      unfold Running; rw [startEq]; rfl
    have use := hv on
    refine liveSupply (k hu) (run.many .zero qs) ?_ _ _ _ hg ?_ use
    · intro w hw
      have z := run.parameters qs hw
      unfold Demand at z
      rw [startEq] at z
      apply Paid.widen method
      have small := (Paid.global_bound _ z).scale rule.scheme.scrut
      have eq : scale rule.scheme.scrut (empty : Budget n) = empty := by
        cases rule.scheme.scrut <;> rfl
      rw [eq] at small
      simpa only [add_empty] using (fits_self (a := u)).add small
    · intro recurs
      exact sat (List.any_eq_true.mpr ⟨c,mem,recurs⟩)

theorem iota (ok : ds.load = true) (e : step ds x = some t) :
    Running ds.signature x ∧ ∀ {a}, Demand ds.signature x a → Demand ds.signature t a :=
  distinctIota (nodup ok) e

theorem Demand.steps (ok : ds.load = true) (h : Demand ds.signature x a) (e : Steps ds x t) :
    Demand ds.signature t a := by
  induction e with
  | nil => exact h
  | snoc _ r ih =>
    exact (compatible (S := ds.signature) (fun e => iota ok e) r a).out (.refl _) ih

end Linea.Core.Usage
