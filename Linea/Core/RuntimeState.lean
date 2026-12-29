import Linea.Core.RuntimeForce
import Linea.Core.Canonical

/-! A stopped weak machine need not be in normal form. For a closed
typed representative, a data observation still exposes its constructor. -/
namespace Linea.Core.Runtime
open Dispatch Canonical
variable {d n : Nat} {ds : Library d} {ρ : Store d n} {st : Strategy}
  {t f x : Term (d+n)} {q : Grade} {j : Fin d}

/-- Even a delayed operand must have stopped if this particular application forces it. -/
theorem stoppedApp (h : tick ds st ρ (.app q f x) = none) :
    tick ds st ρ f = none ∧ Runtime.contract ds ρ q f x = none ∧
    (q ≠ .zero → force ds st f = true → tick ds st ρ x = none) := by
  rw [tick] at h
  split at h
  · contradiction
  · refine ⟨by assumption,?_⟩
    split at h
    · split at h
      · contradiction
      · exact ⟨h, fun _ _ => by assumption⟩
    · rename_i bad
      exact ⟨h,fun nz live => (bad ⟨nz,live⟩).elim⟩

private theorem noRoot (h : Runtime.contract ds ρ q f x = none) :
    root ds (.app q f x) = none := by
  unfold Runtime.contract at h
  split at h
  · contradiction
  · assumption

private theorem noBeta {b : Term (d+(n+1))}
    (h : Runtime.contract ds ρ q (.lam q dummy b) x = none) : False := by
  simp [Runtime.contract] at h
  split at h <;> simp at h

private theorem projectedVar (h : tick ds st ρ (.var i) = none) :
    ∃ j : Fin d, Term.var i = head (n := n) j := by
  cases i using Slot.cases (d := d) (n := n) with
  | l i => simp [tick,Slot.loc] at h
  | g j => exact ⟨j,rfl⟩

private theorem eraseArgs {k : Nat} (f : Term k) (xs : Args k) :
    ∃ ys : Args k, erase (applyArgs f xs) = applyArgs (erase f) ys ∧
      ys.map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing f with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons p xs ih =>
    obtain ⟨q,x⟩ := p
    obtain ⟨ys,h,e⟩ := ih (.app q f x)
    exact ⟨(q,mask q (erase x)) :: ys,h,congrArg (q :: ·) e⟩

/-- Projection alone can turn a local into a declaration. A stopped head
cannot be a local, since that would enable a read. -/
private theorem stoppedHead {xs : Args d}
    (stop : tick ds st ρ t = none) (eq : project ρ t = applyArgs (head (n := 0) j) xs) :
    ∃ ts : Args (d+n), t = applyArgs (head j) ts ∧ ts.map Prod.fst = xs.map Prod.fst := by
  rw [← List.reverse_reverse xs] at eq ⊢
  generalize xs.reverse = ys at eq ⊢
  induction ys generalizing t with
  | nil =>
    change project ρ t = head j at eq
    cases t with
    | var i =>
      obtain ⟨a,e⟩ := projectedVar stop
      rw [e] at eq
      simp only [project,head,Term.subst,close,Subst.ofLocals,Slot.split_decl,
        Fin.castLE_refl,erase] at eq
      have aj := (head_inj (n := 0) (i := a) (j := j) (xs := []) (ys := []) eq).1
      subst a
      exact ⟨[],e,rfl⟩
    | _ => simp [project,Term.subst,erase,dummy,head] at eq
  | cons p xs ih =>
    rw [List.reverse_cons] at eq ⊢
    obtain ⟨q,u⟩ := p
    rw [Dispatch.append] at eq
    change project ρ t = .app q (applyArgs (head j) xs.reverse) u at eq
    cases t with
    | var i =>
      obtain ⟨a,e⟩ := projectedVar stop
      rw [e] at eq
      simp [project,head,Term.subst,close,Subst.ofLocals,Slot.split_decl,erase] at eq
    | app w g z =>
      simp only [project,Term.subst,erase,Term.app.injEq] at eq
      obtain ⟨rfl,eq,_⟩ := eq
      obtain ⟨ts,rfl,hs⟩ := ih (stoppedApp stop).1 eq
      exact ⟨ts ++ [(w,z)],by rw [Dispatch.append]; rfl,by simp [hs]⟩
    | _ => simp [project,Term.subst,erase,dummy] at eq

private theorem stoppedSpine {xs : Args d} (stop : tick ds st ρ t = none)
    (eq : project ρ t = erase (applyArgs (head (n := 0) j) xs)) :
    ∃ ts : Args (d+n), t = applyArgs (head j) ts ∧ ts.map Prod.fst = xs.map Prod.fst := by
  obtain ⟨ys,ey,hy⟩ := eraseArgs (head (n := 0) j) xs
  obtain ⟨ts,et,ht⟩ := stoppedHead (j := j) stop (eq.trans ey)
  exact ⟨ts,et,ht.trans hy⟩

private theorem stoppedLam {a : Term d} {b : Term (d+1)} (stop : tick ds st ρ t = none)
    (er : erase t = t) (eq : project ρ t = erase (.lam q a b)) :
    ∃ u, t = .lam q dummy u := by
  cases t with
  | var i =>
    obtain ⟨j,e⟩ := projectedVar stop
    rw [e] at eq
    simp [project,head,Term.subst,close,Subst.ofLocals,Slot.split_decl,erase] at eq
  | lam w A u =>
    simp only [project,Term.subst,erase,Term.lam.injEq] at eq
    rw [← er,erase,eq.1]
    exact ⟨_,rfl⟩
  | _ => simp [project,Term.subst,erase,dummy] at eq

private theorem forced {r : Rule d} {ts : Args (d+n)}
    (sel : find ds r.key.level = some r) (grades : ts.map Prod.fst = elimGrades r.owner)
    (run : Usage.Running ds.signature (applyArgs (head r.key.level) ts)) :
    force ds st (applyArgs (head r.key.level) ts) = true := by
  cases st with
  | eagerArms => rfl
  | strict => rw [force,run]
  | name => simp [force,view_args,sel,grades]

/-- At erased scrutiny, admission gives the fieldless singleton that
`patch` inserts without inspecting the operand. -/
private theorem erasedCall {r : Rule d} {ts : Args (d+n)}
    (ok : ds.admit = true) (sel : find ds r.key.level = some r)
    (grades : ts.map Prod.fst = elimGrades r.owner) (z : r.scrut = .zero)
    (stuck : root ds (.app r.scrut (applyArgs (head r.key.level) ts) x) = none) : False := by
  obtain ⟨key,ix,hc⟩ := singleton ok sel z
  let ys : Args (d+n) := List.replicate r.owner.arity (.zero,dummy)
  have m : Match ds r ⟨key,.result ix⟩ ts ys :=
    ⟨sel,picked (Library.loaded ok) (selected sel).1 (by rw [hc]; exact .head _),
      grades,by simp [ys,ctorGrades,fieldGrades]⟩
  have e : patch ds (.app r.scrut (applyArgs (head r.key.level) ts) x) =
      call r ⟨key,.result ix⟩ ts ys := by
    simp [call,z,patch,view_args,sel,hc,ys]
  rw [root,e,m.step] at stuck
  contradiction

/-- As in `Canonical.Class.apply`, but the argument is classified only
when this strategy actually demands it. A live, saturated eliminator
demands its scrutinee after the whole method group has been supplied. -/
private theorem classifyApp {g y A : Term d} {B : Term (d+1)}
    (ok : ds.admit = true) (hf : Class ds (n := 0) g (.pi q A B))
    (hx : q ≠ .zero → force ds st f = true → Class ds (n := 0) y A)
    (er : erase f = f) (ef : project ρ f = erase g)
    (ex : q ≠ .zero → project ρ x = erase y)
    (stop : tick ds st ρ (.app q f x) = none) :
    Class ds (n := 0) (.app q g y) (B.instantiate y) := by
  obtain ⟨left,stuck,right⟩ := stoppedApp stop
  have load := Library.loaded ok
  cases hf with
  | lam e =>
    cases (e.pi_inj load).1
    obtain ⟨b,rfl⟩ := stoppedLam left er ef
    exact (noBeta stuck).elim
  | spine tr ty e =>
    cases ty with
    | sort => exact (e.univ_pi load).elim
    | data =>
      cases tr with
      | data hd _ _ => exact (e.rigid_pi load (disjoint load hd (.head _))).elim
    | more form =>
      obtain ⟨rfl,_,cod⟩ := e.pi_inj load
      exact .spine (tr.next y) (form.sub (Subst.preserves_instantiate (d := d) (n := 0) y))
        (cod.instantiate (.refl _))
    | scrut =>
      obtain ⟨rfl,dom,_⟩ := e.pi_inj load
      cases tr with
      | @elim r _ us _ hd eq =>
        obtain ⟨ts,rfl,ht⟩ := stoppedSpine left ef
        have grades : ts.map Prod.fst = elimGrades r.owner := by
          rw [ht]; simpa [elimGrades,Rule.scheme,Family.methodGrade,Family.recursive] using eq
        have nr := noRoot stuck
        by_cases z : r.scrut = .zero
        · exact (erasedCall ok hd grades z nr).elim
        have forceEq := forced (st := st) hd grades (runningElim hd grades)
        have mem := (selected hd).1
        obtain ⟨c,hc,ys,rfl,hy⟩ := Class.value load mem ((hx z forceEq).conv dom.symm)
        obtain ⟨vs,rfl,hv⟩ := stoppedSpine (right z forceEq) (ex z)
        have m : Match ds r c ts vs := ⟨hd,picked load mem hc,grades,hv.trans hy⟩
        have patchEq : patch ds (call r c ts vs) = call r c ts vs := by
          rw [call]
          cases h : r.scrut with
          | zero => exact (z h).elim
          | one | many => rfl
        change root ds (call r c ts vs) = none at nr
        rw [root,patchEq,m.step] at nr
        contradiction

private theorem classifyStopped {m : Nat} {Γ : Context (d+m)} {s A : Term (d+m)}
    (ok : ds.admit = true) (typed : Typed ds Γ s A) (empty : m = 0)
    (ctx : HEq Γ ds.types) (er : erase t = t) (proj : HEq (project ρ t) (erase s))
    (stop : tick ds st ρ t = none) : Class ds s A := by
  induction typed generalizing t with
  | var => subst empty; cases ctx; exact globalSlot (Library.loaded ok) _
  | univ | pi => exact .spine .sort .sort (.refl _)
  | lam => exact .lam (.refl _)
  | conv _ _ e ih _ => exact (ih empty ctx er proj stop).conv e
  | @app _ _ _ g y _ _ _ q _ _ _ _ _ _ ih jh =>
    subst empty
    have eq := eq_of_heq proj
    cases t with
    | var i =>
      obtain ⟨j,e⟩ := projectedVar stop
      rw [e] at eq
      simp [project,head,Term.subst,close,Subst.ofLocals,Slot.split_decl,erase] at eq
    | app w f x =>
      simp only [project,Term.subst,erase,Term.app.injEq] at eq
      obtain ⟨rfl,ef,ex⟩ := eq
      simp only [erase,Term.app.injEq] at er
      have arg : w ≠ .zero → project ρ x = erase y :=
        fun nz => by simpa only [ite_eq_right nz,project] using ex
      obtain ⟨left,_,right⟩ := stoppedApp stop
      refine classifyApp ok (ih rfl ctx er.2.1 (heq_of_eq ef) left) ?_ er.2.1 ef arg stop
      intro nz live
      have xe : erase x = x := by simpa only [ite_eq_right nz] using er.2.2
      exact jh rfl ctx xe (heq_of_eq (arg nz)) (right nz live)
    | _ => simp [project,Term.subst,erase,dummy] at eq

variable {D : Family d} {s y : Term d} {xs : Args d}

/-- The stopped machine and every source reduct expose the same constructor.
Only the grades of the field spines are compared here. The strategy may
leave work in a field, even when the source reduct is normal. -/
theorem stoppedAgreement (ok : ds.admit = true) (mem : D ∈ ds)
    (typed : Typed ds (n := 0) ds.types s (applyArgs (head D.key.level) xs))
    (er : erase t = t) (proj : project ρ t = erase s) (stop : tick ds st ρ t = none)
    (path : Steps ds (n := 0) s y) :
    ∃ c ∈ D.ctors, ∃ (ts : Args (d+n)) (ys : Args d),
      t = applyArgs (head c.key.level) ts ∧ y = applyArgs (head (n := 0) c.key.level) ys ∧
      ts.map Prod.fst = ctorGrades D c ∧ ys.map Prod.fst = ctorGrades D c := by
  have load := Library.loaded ok
  have cls := classifyStopped ok typed rfl HEq.rfl er (heq_of_eq proj) stop
  obtain ⟨c,hc,us,rfl,hu⟩ := Class.value load mem cls
  obtain ⟨ts,et,ht⟩ := stoppedSpine stop proj
  have rigid := disjoint load mem (j := c.key.level)
    (.tail _ (List.mem_map_of_mem (f := fun c => c.key.level) hc))
  obtain ⟨ys,ey,hy⟩ := steps_spine rigid path
  refine ⟨c,hc,ts,ys,et,ey,ht.trans hu,?_⟩
  suffices h : us.map Prod.fst = ys.map Prod.fst from h.symm.trans hu
  clear hu ht proj typed path cls ey
  induction hy with
  | nil => rfl
  | cons _ _ ih => exact congrArg (_ :: ·) ih

/-- A weak stop with a closed typed representative at data already
exposes a saturated constructor in the actual, possibly open, term. -/
theorem stoppedValue (ok : ds.admit = true) (mem : D ∈ ds)
    (typed : Typed ds (n := 0) ds.types s (applyArgs (head D.key.level) xs))
    (er : erase t = t) (proj : project ρ t = erase s) (stop : tick ds st ρ t = none) :
    Value D t := by
  obtain ⟨c,hc,ts,_,et,_,ht,_⟩ := stoppedAgreement ok mem typed er proj stop .nil
  exact ⟨c,hc,ts,et,ht⟩

end Linea.Core.Runtime
