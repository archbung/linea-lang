import Linea.Core.Methods

/-! Charge fields sequentially and carry the branch allowance separately.
Only a recursive block needs to fund both a selected method and its
recursive calls. -/
namespace Linea.Core.Usage
open Budget Dispatch
variable {d n k : Nat} {b : Bool} {S : Signature d} {ds : Library d} {D : Family d}
  {a v : Budget n} {r f x t : Term (d+n)}

private theorem reuse (h : Reusable a) (v w : Budget n) (q : Grade) :
    add (add a v) (scale q (add a w)) = add a (add v (scale q w)) := by
  funext j
  have p : Grade.zero ≤ a j := h j
  simp only [add,scale]
  revert p
  cases a j <;> cases v j <;> cases w j <;> cases q <;> decide

private theorem erasedSupply (off : D.live = false) (hf : Demand S f a)
    (r : Term (d+n)) (s : Subst (d+k) (d+n)) (fs : Fields d b k) (xs : Args (d+n)) :
    Demand S (supply D r f s fs xs) a := by
  induction fs generalizing f xs with
  | result => cases xs <;> exact hf
  | field _ _ _ ih =>
    cases xs with
    | nil => exact hf
    | cons y ys =>
      simp only [supply, Family.fieldGrade, off, Bool.false_eq_true, ite_false]
      exact ih (hf.erased _) _ _
  | child _ _ _ ih =>
    cases xs with
    | nil => exact hf
    | cons y ys =>
      simp only [supply, Family.fieldGrade, off, Bool.false_eq_true, ite_false]
      exact ih ((hf.erased _).erased _) _ _

private def Funds (S : Signature d) (a : Budget n) (t f : Term (d+n)) :=
  ∀ {v}, Demand S t v → Demand S f (add a v)

private theorem Funds.field {q} (h : Funds S a t f) (p : Running S t) :
    Funds S a (.app q t x) (.app q f x) := by
  intro v hv
  obtain ⟨_,_,ht,hx,l⟩ := p.split hv
  apply Paid.widen ((h ht).app hx)
  rw [add_assoc]
  exact fits_self.add l

private theorem Funds.child {q} (h : Funds S a t f) (p : Running S t)
    (hr : Demand S r a) (sat : Reusable a) :
    Funds S a (.app q t x) (.app q (.app .zero f x) (.app .one r x)) := by
  intro v hv
  obtain ⟨_,w,ht,hx,l⟩ := p.split hv
  have pay (nz : q ≠ .zero) : Demand S (.app .one r x) (add a w) := by
    simpa only [scale_one] using hr.app (q := .one) (fun _ => hx nz)
  apply Paid.widen (((h ht).erased x).app pay)
  rw [reuse sat]
  exact fits_self.add l

private theorem liveSupply (on : D.live = true) (hr : Demand S r a)
    (p : Running S t) (h : Funds S a t f) (s : Subst (d+k) (d+n))
    (fs : Fields d b k) (xs : Args (d+n)) (grades : xs.map Prod.fst = fieldGrades fs)
    (sat : fs.recursive = true → Reusable a) (pay : Demand S (applyArgs t xs) v) :
    Demand S (supply D r f s fs xs) (add a v) := by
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
      simp only [supply,Family.fieldGrade,on,ite_true]
      exact ih (p.app _ x) (h.field p) _ ys e sat pay
  | child q i fs ih =>
    cases xs with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨_,x⟩ := y
      obtain ⟨rfl,e⟩ := List.cons.inj grades
      simp only [supply,Family.fieldGrade,Family.scrut,on,ite_true]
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

theorem iota (ok : ds.load = true) (e : step ds x = some t) :
    Running ds.signature x ∧ ∀ {a}, Demand ds.signature x a → Demand ds.signature t a := by
  obtain ⟨D,c,ps,qs,P,ms,i,fs,f,hd,hc,hp,_,hm,hg,hf,rfl,rfl⟩ := decompose e
  obtain ⟨r,paid⟩ := methodBlock (P := P) hd hp hm (List.mem_of_getElem? hf)
  obtain ⟨p,k⟩ := indexRun r i
  refine ⟨p.app _ _,?_⟩
  intro a h
  obtain ⟨u,v,hu,hv,l⟩ := p.split h
  obtain ⟨method,sat⟩ := paid (k hu)
  apply Paid.widen _ l
  cases on : D.live with
  | false =>
    rw [Family.scrut,on,ite_eq_right (by decide),scale_zero,add_empty]
    exact erasedSupply on method _ _ _ _
  | true =>
    have mem := List.mem_of_find?_eq_some hc
    have sep := disjoint ok (List.mem_of_find?_eq_some hd)
      (.tail _ (List.mem_map_of_mem mem))
    have startEq : scan (n := n) ds.signature c.key.term = .run (.var (Slot.decl c.key.level)) := by
      unfold find at sep
      simp [Key.term,scan,Slot.split_decl,start,Library.signature,sep]
    have run : Running (n := n) ds.signature c.key.term := by
      unfold Running; rw [startEq]; rfl
    have use := hv (by simp [Family.scrut,on])
    simp only [Family.scrut,on,ite_true,scale_one]
    refine liveSupply on (k hu) (run.many .zero qs) ?_ _ _ _ hg ?_ use
    · intro w hw
      have z := run.parameters qs hw
      unfold Demand at z
      rw [startEq] at z
      apply Paid.widen method
      simpa only [add_empty] using (fits_self (a := u)).add (Paid.global_bound _ z)
    · intro recurs
      exact sat (List.any_eq_true.mpr ⟨c,mem,recurs⟩)

theorem Demand.steps (ok : ds.load = true) (h : Demand ds.signature x a) (e : Steps ds x t) :
    Demand ds.signature t a := by
  induction e with
  | nil => exact h
  | snoc _ r ih =>
    exact (compatible (S := ds.signature) (fun e => iota ok e) r a).out (.refl _) ih

end Linea.Core.Usage
