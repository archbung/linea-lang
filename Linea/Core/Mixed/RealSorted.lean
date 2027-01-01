import Linea.Core.Mixed.ObserveTypedObserver
import Linea.Core.Mixed.ActionTypedBase

/-! Opening literal signatures gives the sorts of the actual observer
answers. The receiver itself is absent from the answer, so its binder
can be dropped without supplying a receiver inhabitant. -/
namespace Linea.Core.Mixed.Real
open Observation
variable {d n k : Nat} {ds : Library d}

theorem sorted_entry (ok : load ds = true) (i : Fin d) :
    Literal.inScope (earlier (k := 0) i.rev) (types ds i) = true ∧
    ∃ j, Literal.Derives d (n := 0) (types ds) (types ds i) (.univ j) := by
  have all := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  obtain ⟨scope, h⟩ := Bool.and_eq_true_iff.mp (all i)
  refine ⟨scope, ?_⟩
  split at h <;> try contradiction
  exact ⟨_, Literal.derives (by assumption)⟩

-- Invert renaming along a retraction. No typing of images outside
-- the range of the renaming is required.
private theorem retract {Γ : Context (d+n)} {t a : Term (d+n)}
    (h : Literal.Derives d Γ t a) {Δ : Context (d+k)} {u : Term (d+k)}
    {r : Ren (d+k) (d+n)} {s : Subst (d+n) (d+k)}
    (hr : Literal.Respects Δ Γ r) (hs : ∀ j, s (r j) = .var j) (ht : t = u.rename r) :
    Literal.Derives d Δ u (a.subst s) := by
  induction h generalizing k with
  | var =>
    cases u <;> simp only [Term.rename] at ht <;> try contradiction
    cases ht
    rw [hr, Term.subst_rename, funext hs, Term.subst_var]
    exact .var
  | univ =>
    cases u <;> simp only [Term.rename] at ht <;> try contradiction
    cases ht
    exact .univ
  | pi _ _ ih jh | lam _ _ ih jh =>
    cases u <;> simp only [Term.rename] at ht <;> try contradiction
    cases ht
    have sym : ∀ j, Subst.lift s (Ren.lift r j) = .var j := by
      intro j
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact congrArg Term.weaken (hs j)
    first
    | exact .pi (ih hr hs rfl) (jh (hr.lift _) sym rfl)
    | rw [Term.subst,Term.subst_rename,funext hs,Term.subst_var]
      exact .lam (ih hr hs rfl) (jh (hr.lift _) sym rfl)
  | app _ _ ih jh =>
    cases u <;> simp only [Term.rename] at ht <;> try contradiction
    cases ht
    rw [Term.subst_instantiate,Term.subst_rename,funext hs,Term.subst_var]
    exact .app (ih hr hs rfl) (jh hr hs rfl)

theorem unweaken {Γ : Context (d+n)} {a x : Term (d+n)} {v}
    (h : Literal.Derives d (n := n+1) (Context.push Γ x) a.weaken (.univ v)) :
    Literal.Derives d Γ a (.univ v) :=
  retract h (r := Fin.succ) (s := Slot.cons (.univ 0) Term.var) (fun _ => rfl) (fun _ => rfl) rfl

private theorem open_params (ps : Parameters d k) {Γ : Context d} {t : Term (d+k)} {v : Nat}
    (h : Literal.Derives d (n := 0) Γ (ps.bind t) (.univ v)) :
    ∃ j, Literal.Derives d (ps.context Γ) t (.univ j) := by
  induction ps generalizing v with
  | nil => exact ⟨_,h⟩
  | snoc ps a ih =>
    obtain ⟨_, body⟩ := ih (t := .pi .zero a t) h
    cases body with
    | pi _ ht => exact ⟨_,ht⟩

variable {B : Receiver d} {m : Method d B.index.isSome (depth B.arity B.index.isSome)}

theorem answer_sorted (ok : load ds = true) (hb : Block.codata B ∈ ds) (hm : m ∈ B.methods) :
    ∃ v, Literal.Derives d ((formals B.params B.index).context (types ds))
      (answer (catalog ds) B m) (.univ v) := by
  have eq : types ds (Slot.decl (n := 0) m.key.level) = _ :=
    entry (ordered ok) (observerEntry hb hm)
  obtain ⟨_,h⟩ := (sorted_entry ok (Slot.decl (n := 0) m.key.level)).2
  rw [eq] at h
  obtain ⟨_,body⟩ := open_params _ h
  cases body with
  | pi _ ht => exact ⟨_,unweaken ht⟩

variable {Γ : Context (d+k)} {m : Nat}

private theorem reindex {Δ : Context (d+m)} {r : Ren (d+k) (d+m)} {t a : Term (d+k)}
    (h : Literal.Derives d Γ t a) (hr : Literal.Respects Γ Δ r) :
    Literal.Derives d Δ (t.rename r) (a.rename r) := by
  induction h generalizing m with
  | var => rw [← hr]; exact .var
  | univ => exact .univ
  | pi _ _ ih jh => exact .pi (ih hr) (jh (hr.lift _))
  | lam _ _ ih jh => exact .lam (ih hr) (jh (hr.lift _))
  | app _ _ ih jh => rw [Term.rename_instantiate]; exact .app (ih hr) (jh hr)

theorem underField {t a : Term (d+k)}
    (h : Literal.Derives d Γ t a) (b : Term (d+k)) :
    Literal.Derives d (n := k+1) (Context.push Γ b) t.weaken a.weaken :=
  reindex (m := k+1) (Δ := Context.push Γ b) (r := Fin.succ) h (fun _ => rfl)

private theorem weakenApplied (ps : Parameters d k) (f : Term (d+m)) (u : Fin k → Term (d+m)) :
    (ps.applyTo f u).weaken = ps.applyTo (n := m+1) f.weaken (fun i => (u i).weaken) := by
  induction ps with
  | nil => rfl
  | snoc ps a ih =>
    rw [Parameters.applyTo,Parameters.applyTo]
    change Term.app .zero (ps.applyTo f (fun i => u i.succ)).weaken (u 0).weaken = _
    rw [ih]

/-- Opening the parameter telescope by the corresponding local variables
recovers its literal body, even when the index type depends on them. -/
private theorem appliedType (ps : Parameters d k) {Δ : Context d} {key : Key d}
    (B : Term (d+k)) (e : Δ (Slot.decl (n := 0) key.level) = ps.bind B) :
    Literal.Derives d (ps.context Δ)
      (ps.applyTo key.term (fun i => .var (Slot.loc i))) B := by
  induction ps with
  | nil =>
    rw [Parameters.bind] at e
    rw [← e]
    exact .var
  | @snoc k ps a ih =>
    have v := underField (ih (.pi .zero a B) e) a
    rw [weakenApplied] at v
    have arg : Literal.Derives d (n := k+1) (Context.push (ps.context Δ) a)
        (.var 0) a.weaken := .var
    have out := Literal.Derives.app v arg
    change Literal.Derives d (n := k+1) _ _ ((B.rename (Ren.lift Fin.succ)).instantiate (.var 0)) at out
    have cancel : (B.rename (Ren.lift Fin.succ)).instantiate (.var 0) = B := by
      rw [Term.instantiate,Term.subst_rename]
      refine Eq.trans ?_ B.subst_var
      apply congrArg (fun r => B.subst r)
      funext i
      cases i using Fin.cases <;> rfl
    rw [cancel] at out
    rw [Parameters.context,Parameters.applyTo,Key.term,Slot.decl_succ]
    exact out

theorem head_sorted (ok : load ds = true) (hb : Block.codata B ∈ ds) :
    Literal.Derives d ((formals B.params B.index).context (types ds))
      (underMethodIndex (d := d) B.index.isSome B.head)
      (seedTy B.index.isSome (underMethodIndex (d := d) B.index.isSome
        (B.index.getD (.univ 0))) B.level) := by
  have eq : types ds (Slot.decl (n := 0) B.key.level) =
      B.params.bind (seedTy B.index.isSome (B.index.getD (.univ 0)) B.level) := by
    have e : types ds (Slot.decl (n := 0) B.key.level) = receiverType B :=
      entry (ordered ok) (List.mem_flatMap.mpr ⟨_,hb,List.mem_cons_self⟩)
    rw [e]
    cases B with
    | mk _ _ _ _ idx _ _ _ _ => cases idx <;> rfl
  have head := appliedType B.params (key := B.key) _ eq
  generalize B.index = idx at head ⊢
  cases idx with
  | none => exact head
  | some J => exact underField head J

end Linea.Core.Mixed.Real
