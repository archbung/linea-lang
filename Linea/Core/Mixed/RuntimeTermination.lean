import Linea.Core.Mixed.Observe
import Linea.Core.Mixed.RuntimeTransport

/-! Termination of weak execution. Each contraction projects to a nonempty
path from a checked source representative. A read leaves the representative
unchanged and consumes one exposed occurrence of a local. -/
namespace Linea.Core.Mixed.Runtime
open Dispatch (head)
open Usage
open Linea.Core.Runtime (erase mask dummy subst Funded funded split instantiate)

variable {d n : Nat} {ds : Library d} {ρ : Store d n} {x y : Term (d+n)}
  {e : Event n} {t A : Term d} {u : Budget 0}

private theorem app_inv {q : Grade} {f a : Term d}
    (eq : .app q f a = erase t) :
    ∃ g z, t = .app q g z ∧ f = erase g ∧ a = mask q (erase z) := by
  cases t <;> simp [erase,dummy] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  exact ⟨_,_,rfl,rfl,rfl⟩

private theorem lam_inv {q : Grade} {b : Term (d+1)}
    (eq : .lam q dummy b = erase t) :
    ∃ a z, t = .lam q a z ∧ b = erase z := by
  cases t <;> simp [erase,dummy] at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact ⟨_,_,rfl,rfl⟩

private theorem project_app (ρ : Store d n) (q : Grade) (f x : Term (d+n)) :
    project ρ (.app q f x) = .app q (project ρ f) (mask q (project ρ x)) := rfl

private theorem project_beta (ρ : Store d n) (q : Grade) (b : Term (d+(n+1))) (x : Term (d+n)) :
    project ρ (b.instantiate (mask q x)) =
      (erase (b.subst (Subst.lift (close ρ)))).instantiate (mask q (project ρ x)) := by
  rw [project,Term.subst_instantiate,Term.instantiate,subst,Term.instantiate]
  apply congrArg (fun s => (erase (b.subst (Subst.lift (close ρ)))).subst s)
  funext i
  cases i using Fin.cases with
  | zero => cases q <;> rfl
  | succ => rfl

private theorem project_rule (ok : admit ds = true) (h : root ds x = some y) :
    root ds (n := 0) (project ρ x) = some (project ρ y) := by
  have fixed : Fixed (close ρ) := Subst.preserves_ofLocals _ _
  obtain ⟨w,r,rfl⟩ := Option.map_eq_some_iff.mp h
  have k := forwardRoot ok (step_subst fixed r)
  have eq : project ρ (patch ds x) = project ρ x := by
    rw [← projectErase ρ (patch ds _),patch_same,projectErase]
  change root ds (project ρ _) = some (project ρ w) at k
  rwa [projectErase,← eq]

/-- Upper bound for successive reads before the next contraction.
No occurrence under a binder can be read without a contraction. -/
private def exposed (n : Nat) {k} : Term k → Nat
  | .var i => if i.val < n then 1 else 0
  | .app _ f a => exposed n f + exposed n a
  | _ => 0

private theorem Transition.progress (p : Transition ds ρ x e y)
    (ok : admit ds = true) (ty : Typed ds (n := 0) (types ds) t A)
    (pay : Funded u (scan (signature ds) (n := 0) t)) (eq : project ρ x = erase t) :
    (project ρ y = erase t ∧ exposed n y < exposed n x) ∨
    ∃ m z, Steps (program ds) (n := 0) t m ∧ Step (program ds) (n := 0) m z ∧
      project ρ y = erase z := by
  induction p generalizing t A u with
  | read i =>
    left
    constructor
    · rw [← eq]
      simp only [project,Term.subst,head,close,Subst.ofLocals,Slot.split_loc,
        Slot.split_decl,Fin.castLE_refl]
    · have g : ¬(Slot.decl (n := n) (ρ i)).val < n := Nat.not_lt.mpr (Nat.le_add_right _ _)
      have l : (Slot.loc (d := d) i).val < n := i.isLt
      simp [exposed,g,l]
  | @beta q b x =>
    rw [project_app] at eq
    obtain ⟨g,z,rfl,h,k⟩ := app_inv eq
    change Term.lam q dummy (erase (b.subst (Subst.lift (close ρ)))) = erase g at h
    obtain ⟨a,w,rfl,hw⟩ := lam_inv h
    rw [scan,scan] at pay
    obtain ⟨_,_,hf,_,_⟩ := split pay
    change Paid (d := d) (n := 0) (.bind q (scan (signature ds) (n := 0+1) w).out) _ at hf
    right
    refine ⟨_,_,.nil,.beta,?_⟩
    rw [project_beta,hw,k,instantiate (S := signature ds) (Paid.unbind hf)]
  | rule h =>
    have r := project_rule (ρ := ρ) ok h
    rw [eq] at r
    right
    cases t with
    | app q f x =>
      by_cases live : q ≠ .zero
      · obtain ⟨z,k,e⟩ := liveRootLift (n := 0) ok live r
        exact ⟨_,z,.nil,k,e.symm⟩
      · have z := Decidable.not_not.mp live
        subst q
        obtain ⟨m,z,p,k,e⟩ := erasedRootLift ok ty r
        exact ⟨m,z,p,k,e.symm⟩
    | _ => contradiction
  | @left f g a q _ _ ih =>
    rw [project_app] at eq ⊢
    obtain ⟨s,z,rfl,h,k⟩ := app_inv eq
    obtain ⟨_,_,hf,_,_⟩ := ty.app_inv
    rw [scan] at pay
    obtain ⟨_,_,pf,_,_⟩ := split pay
    rcases ih hf pf h with ⟨v,lt⟩|⟨m,b,p,r,v⟩
    · exact .inl ⟨by rw [v,k]; rfl,Nat.add_lt_add_right lt _⟩
    · exact .inr ⟨_,_,p.map (fun t => Term.app q t z) Step.appL,.appL r,by rw [v,k]; rfl⟩
  | @right f g a q _ live _ ih =>
    rw [project_app] at eq ⊢
    obtain ⟨s,z,rfl,h,k⟩ := app_inv eq
    simp only [mask,ite_eq_right live] at k ⊢
    obtain ⟨_,_,_,hx,_⟩ := ty.app_inv
    rw [scan] at pay
    obtain ⟨_,_,_,_,px⟩ := split pay
    rcases ih hx (funded (px live).1) k with ⟨v,lt⟩|⟨m,b,p,r,v⟩
    · exact .inl ⟨by simp only [h,v,erase,ite_eq_right live],Nat.add_lt_add_left lt _⟩
    · exact .inr ⟨_,_,p.map (Term.app q s) Step.appR,.appR r,
        by simp only [h,v,erase,ite_eq_right live]⟩

/-- The closed representative of a checked term can follow any machine
transition, including a read or an erased singleton dispatch. -/
theorem Transition.lift (p : Transition ds ρ x e y)
    (ok : Checker.Judgment ds .empty t A u) (eq : project ρ x = erase t) :
    ∃ z, Steps (program ds) (n := 0) t z ∧ project ρ y = erase z := by
  rcases p.progress ok.admitted ok.checks.typed (funded ok.checks.usage) eq with ⟨h,_⟩|⟨m,z,h,r,v⟩
  · exact ⟨_,.nil,h⟩
  · exact ⟨z,.snoc h r,v⟩

private theorem advances {m z : Term d} (p : Steps (program ds) (n := 0) t m)
    (r : Step (program ds) (n := 0) m z) :
    Relation.TransGen (fun y x => Step (program ds) (n := 0) x y) z t := by
  induction p generalizing z with
  | nil => exact .single r
  | snoc _ e ih => exact Relation.TransGen.trans (.single r) (ih e)

/-- All weak machine steps, with the successor first for accessibility.
The strategies can choose different paths through this relation. -/
def Next (ds : Library d) (ρ : Store d n) (y x : Term (d+n)) :=
  ∃ e, Transition ds ρ x e y

/-- With a checked closed representative every weak machine path ends.
First induct on positive source paths, then on remaining exposed slots.
This argument never needs to lift a reduction under a lambda. -/
theorem accessible (ok : Checker.Judgment ds .empty t A u) (eq : project ρ x = erase t) :
    Acc (Next ds ρ) x := by
  have sn := Acc.transGen (typedSN ok.admitted ok.checks.valid ok.checks.typed)
  induction sn generalizing x with
  | intro t _ ih =>
    generalize rank : exposed n x = k
    induction k using Nat.strongRecOn generalizing x with
    | ind k smaller =>
      constructor
      rintro y ⟨e,p⟩
      rcases p.progress ok.admitted ok.checks.typed (funded ok.checks.usage) eq with ⟨h,lt⟩|⟨m,z,a,b,v⟩
      · exact smaller _ (rank ▸ lt) h rfl
      · have preserved := Checked.preserve (loaded ok.admitted) ok.checks (.snoc a b)
        exact ih z (advances a b) ⟨ok.admitted,preserved⟩ v

/-- A finite run includes the final probe at a stopped term.
The result and the event sequence are stable at every larger fuel. -/
theorem run_of_accessible (acc : Acc (Next ds ρ) x) (s : Strategy) :
    ∃ r : Trace ds ρ x, ∃ bound, ∀ fuel ≥ bound, run ds s ρ x fuel = some r := by
  induction acc with
  | intro t _ ih =>
    cases e : tick ds s ρ t with
    | none =>
      refine ⟨⟨t,[],fun _ => .nil⟩,1,?_⟩
      rintro (_|fuel) h
      · contradiction
      · rw [run,e]
    | some w =>
      obtain ⟨r,b,h⟩ := ih w.next ⟨_,w.valid⟩
      refine ⟨?_,b+1,?_⟩
      rotate_left
      rintro (_|fuel) k
      · contradiction
      · rw [run,e]
        simp only [h fuel (Nat.le_of_succ_le_succ k),Option.map_some]
        rfl

/-- Any strategy eventually stops on the erasure of a program whose
store closure checks. A decoder is still needed to observe a value. -/
theorem run_eventually {t : Term (d+n)}
    (ok : Checker.Judgment ds .empty (t.subst (close ρ)) A u) (s : Strategy) :
    ∃ r : Trace ds ρ (erase t), ∃ bound, ∀ fuel ≥ bound,
      run ds s ρ (erase t) fuel = some r :=
  run_of_accessible (accessible ok (projectErase ρ t)) s

end Linea.Core.Mixed.Runtime
