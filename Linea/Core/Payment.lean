import Linea.Core.Matrix

/-! Invert usage derivations after projecting away unrestricted declarations.
Keeping the original allowance at alternatives is important when two
variables are later replaced by the same term. -/
namespace Linea.Core.Usage
open Budget
variable {d n : Nat} {u v : Cost (d+n)} {a b : Budget n} {q : Grade}

abbrev Paid (u : Cost (d+n)) (a : Budget n) := Use u (allowance a)

private theorem cover {c : Budget (d+n)} (h : ∀ i : Fin n, c (Slot.loc i) ≤ a i) :
    Fits c (allowance a) := by
  intro i
  cases i using Slot.cases (d := d) (n := n) with
  | l i => rw [allowance, Slot.split_loc]; exact h i
  | g i => rw [allowance, Slot.split_decl]; exact .inr rfl

private def localPart (c : Budget (d+n)) : Budget n := fun i => c (Slot.loc i)

private theorem project {c : Budget (d+n)} (h : Fits c (allowance a)) :
    Fits (localPart c) a := by
  intro i
  simpa only [localPart, allowance, Slot.split_loc] using h (Slot.loc i)

private theorem toPaid {c : Budget (d+n)} (h : Use u c) : Paid u (localPart c) :=
  h.widen (cover fun _ => .inl rfl)

theorem Paid.widen (h : Paid u a) (k : Fits a b) : Paid u b :=
  Use.widen h (cover fun i => by rw [allowance, Slot.split_loc]; exact k i)

theorem Paid.seq (h : Paid u a) (k : Paid v b) : Paid (.seq u v) (add a b) :=
  Use.widen (.seq h k) (cover fun i => by simp only [add, allowance, Slot.split_loc]; exact .inl rfl)

theorem Paid.pay (h : Paid u a) (q) : Paid (.pay q u) (scale q a) :=
  Use.widen (.pay q h) (cover fun i => by simp only [scale, allowance, Slot.split_loc]; exact .inl rfl)

theorem Paid.erase : Paid (.pay .zero u) empty :=
  Use.widen .erase (cover fun _ => .inl rfl)

theorem Paid.atom : Paid (d := d) (n := n) .atom empty :=
  Use.widen .atom (cover fun _ => .inl rfl)

theorem Paid.decl (c : Fin d) : Paid (n := n) (.var (Slot.decl c)) empty := by
  apply Use.widen (.var _) (cover _)
  intro i
  have ne : Slot.loc (d := d) i ≠ Slot.decl c := by
    intro e
    have := congrArg Fin.val e
    simp only [Slot.loc, Slot.decl] at this
    omega
  rw [single, ite_eq_right ne]
  exact .inl rfl

theorem Paid.localVar (i : Fin n) : Paid (d := d) (.var (Slot.loc i)) (single i) := by
  apply Use.widen (.var _) (cover _)
  intro j
  have e : Slot.loc (d := d) j = Slot.loc i ↔ j = i := by simp [Slot.loc, Fin.ext_iff]
  simp only [single, e]
  exact .inl rfl

theorem allowance_extend (q) (a : Budget n) :
    allowance (d := d) (extend q a) = extend q (allowance a) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change allowance (d := d) (extend q a) i.succ = allowance (d := d) a i
    cases i using Slot.cases (d := d) (n := n) with
    | l i =>
      change allowance (d := d) (extend q a) (Slot.loc i.succ) = _
      rw [allowance, Slot.split_loc, allowance, Slot.split_loc]
      rfl
    | g i => rw [← Slot.decl_succ, allowance, Slot.split_decl, allowance, Slot.split_decl]

theorem Paid.bind {w : Cost (d+(n+1))} (h : Paid w (extend q a)) :
    Paid (.bind q w) a := by
  apply Use.bind
  rwa [← allowance_extend]

theorem Paid.split (h : Paid (.seq u v) a) :
    ∃ b c, Paid u b ∧ Paid v c ∧ Fits (add b c) a := by
  obtain ⟨_, e, k⟩ := Use.principal h
  cases x : u.infer <;> cases y : v.infer <;> simp [Cost.infer, x, y] at e
  subst_vars
  exact ⟨_, _, toPaid (Cost.sound x), toPaid (Cost.sound y), project k⟩

theorem Paid.arms (h : Paid (.alt u v) a) : Paid u a ∧ Paid v a := by
  obtain ⟨_, e, k⟩ := Use.principal h
  cases x : u.infer <;> cases y : v.infer <;> simp [Cost.infer, x, y] at e
  subst_vars
  exact ⟨(Cost.sound x).widen ((covers _ _).1.trans k),
    (Cost.sound y).widen ((covers _ _).2.trans k)⟩

theorem Paid.unpay (h : Paid (.pay q u) a) :
    ∃ b, (q ≠ .zero → Paid u b) ∧ Fits (scale q b) a := by
  obtain ⟨_, e, k⟩ := Use.principal h
  by_cases z : q = .zero
  · subst q
    simp [Cost.infer] at e
    subst_vars
    exact ⟨empty, by simp, project k⟩
  cases x : u.infer <;> simp [Cost.infer, z, x] at e
  subst_vars
  exact ⟨_, fun _ => toPaid (Cost.sound x), project k⟩

theorem Paid.unbind {w : Cost (d+(n+1))} (h : Paid (.bind q w) a) :
    Paid w (extend q a) := by
  obtain ⟨_, e, k⟩ := Use.principal h
  cases x : w.infer with
  | none => simp [Cost.infer, x] at e
  | some b =>
    by_cases hq : b 0 ≤ q <;> simp [Cost.infer, x, hq] at e
    subst_vars
    unfold Paid
    rw [allowance_extend]
    apply (Cost.sound x).widen
    intro i
    cases i using Fin.cases
    · exact hq
    · exact k _

theorem Paid.var_bound (i : Fin n) (h : Paid (d := d) (.var (Slot.loc i)) a) : Fits (single i) a := by
  obtain ⟨_, e, k⟩ := Use.principal h
  simp [Cost.infer] at e
  subst_vars
  intro j
  have t := project k j
  have e : Slot.loc (d := d) j = Slot.loc i ↔ j = i := by simp [Slot.loc, Fin.ext_iff]
  simpa only [localPart, single, e] using t

theorem Paid.global_bound (i : Fin d) (h : Paid (.var (Slot.decl i)) a) : Fits empty a := by
  obtain ⟨_, e, k⟩ := Use.principal h
  simp [Cost.infer] at e
  subst_vars
  intro j
  have t := project k j
  have ne : Slot.loc (d := d) j ≠ Slot.decl i := by
    intro e
    have := congrArg Fin.val e
    simp only [Slot.loc, Slot.decl] at this
    omega
  simpa only [localPart, single, ite_eq_right ne, empty] using t

theorem Paid.atom_bound (h : Paid (d := d) .atom a) : Fits empty a := by
  obtain ⟨_, e, k⟩ := Use.principal h
  simp [Cost.infer] at e
  subst_vars
  exact project k

theorem State.ready {s : State (d+n)} (h : Paid s.out a) : s = .run s.out := by
  cases s <;> first | rfl | exact (Cost.invalid_rejected _ h).elim

end Linea.Core.Usage
