import Linea.Core.Mixed.RuntimeForce
import Linea.Core.Mixed.RuntimeTransport
import Linea.Core.Mixed.NormOpsSat

/-! A stopped weak machine need not be in normal form. For a closed
typed representative, the actual machine exposes a constructor or
producer with the correct grades, even with delayed arguments. -/
namespace Linea.Core.Mixed.Runtime
open Dispatch (Args applyArgs head view view_args head_inj ctorGrades elimGrades)
open Mixed.Canonical
open Linea.Core.Runtime (erase dummy eraseApplyArgs eraseArg_grades)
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
  rw [eraseApplyArgs] at eq
  obtain ⟨ts,et,ht⟩ := stoppedHead (j := j) stop eq
  exact ⟨ts,et,ht.trans (eraseArg_grades xs)⟩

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

private theorem forced {r : Code d} {ts : Args (d+n)}
    (ok : load ds = true) (sel : lookup (program ds) r.key = some r)
    (grades : ts.map Prod.fst = r.grades) :
    force ds st (applyArgs (head r.key) ts) = true := by
  cases st with
  | eagerArms => rfl
  | strict => rw [force,runningCode ok sel grades]
  | name => simp [force,view_args,sel,grades]

/-- Every erased input is a data eliminator with one fieldless constructor.
Build its call and erase it. The actual argument is irrelevant to patching. -/
private theorem erasedCall {r : Code d} {ts : Args (d+n)}
    (ok : admit ds = true) (sel : lookup (program ds) r.key = some r)
    (grades : ts.map Prod.fst = r.grades) (z : r.grade = .zero)
    (er : erase (applyArgs (head r.key) ts) = applyArgs (head r.key) ts)
    (stuck : root ds (.app r.grade (applyArgs (head r.key) ts) x) = none) : False := by
  obtain ⟨a,u,hb,hu,rfl⟩ := erasedData (loaded ok) sel z.symm
  have hd : Marked.Declared ds u.owner := ⟨a,hb,(a.family.owns hu).symm⟩
  have unique : ∃ key ix, u.owner.ctors = [⟨key,.result ix⟩] := by
    change u.scrut = .zero at z
    rw [a.family.owns hu]
    have good := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ hb
    simp only [admissible,Bool.and_eq_true] at good
    have single := List.all_eq_true.mp good.1.1.2 u hu
    simp [z,Family.singleton] at single
    split at single <;> try contradiction
    exact ⟨_,_,by assumption⟩
  obtain ⟨key,ix,hc⟩ := unique
  let c : u.owner.Ctor := ⟨key,.result ix⟩
  let ys : Args (d+n) := List.replicate u.owner.arity (.zero,dummy)
  have arm : select (dataCode u) c.key.level = some (dataArm u c) := by
    rw [select_dataCode,hd.pick (loaded ok) (by rw [hc]; exact .head _)]
    rfl
  have m : Match (program ds) (dataCode u) (dataArm u c) ts ys :=
    ⟨sel,arm,grades,by simp [dataArm,c,ys,ctorGrades,Dispatch.fieldGrades]⟩
  have k := forwardRoot ok m.step
  rw [call,erase,z,er,ite_eq_left rfl] at k
  rw [z] at stuck
  change root ds (.app .zero (applyArgs (head (dataCode u).key) ts) dummy) = none at stuck
  rw [stuck] at k
  contradiction

private theorem noLive {y : Term (d+n)} (live : q ≠ .zero)
    (stuck : root ds (.app q f x) = none) (red : step (program ds) (.app q f x) = some y) :
    False := by
  have h : patch ds (.app q f x) = .app q f x := by cases q <;> first | rfl | contradiction
  rw [root,h,red] at stuck
  contradiction

private theorem rigidPi {a : Term d} {b : Term (d+1)} {xs : Args d}
    (ok : load ds = true) (hj : lookup (program ds) j = none)
    (e : Conv (program ds) (n := 0) (.pi q a b) (applyArgs (head j) xs)) : False := by
  obtain ⟨_,s⟩ := Marked.rigidHead ok hj e
  obtain ⟨_,_,eq,_⟩ := pathPi s
  have h := congrArg (fun t => view (d := d) t []) eq
  rw [view_args] at h
  contradiction

private theorem producerSpine {B : Receiver d} {y : Term (d+0)}
    (prod : Producer B (n := 0) y) (stop : tick ds st ρ x = none)
    (proj : project ρ x = erase y) : Producer B x := by
  cases prod with
  | roll h =>
    obtain ⟨ts,rfl,ht⟩ := stoppedSpine stop proj
    exact .roll (ht.trans h)
  | intro hi h =>
    obtain ⟨ts,rfl,ht⟩ := stoppedSpine stop proj
    exact .intro hi (ht.trans h)

/-- A complete observer and a complete eliminator both force the last
operand. Its actual spine has the grades needed to fire the same code. -/
private theorem inputFires {g y : Term d} {xs : Args d}
    (ok : admit ds = true) (tr : Track ds (n := 0) g (.input j q) [])
    (hx : q ≠ .zero → force ds st f = true →
      Class ds (n := 0) y (applyArgs (head j) xs))
    (er : erase f = f) (ef : project ρ f = erase g)
    (ex : q ≠ .zero → project ρ x = erase y)
    (stop : tick ds st ρ (.app q f x) = none) : False := by
  obtain ⟨left,stuck,right⟩ := stoppedApp stop
  have load := loaded ok
  have nr := noRoot stuck
  cases tr with
  | spine slot eq =>
    rw [List.append_nil] at eq
    obtain ⟨ts,rfl,ht⟩ := stoppedSpine left ef
    have grades := ht.trans eq
    cases slot with
    | @elim r hd sel =>
      by_cases z : r.scrut = .zero
      · exact erasedCall (r := dataCode r) ok sel grades z er nr
      have forceEq := forced (r := dataCode r) (st := st) load sel grades
      obtain ⟨c,hc,ys,rfl,hy⟩ := ((hx z forceEq).output load (hd.family load)).value load hd
      obtain ⟨vs,rfl,hv⟩ := stoppedSpine (right z forceEq) (ex z)
      have arm : select (dataCode r) c.key.level = some (dataArm r c) := by
        rw [select_dataCode,hd.pick load hc]
        rfl
      have m : Match (program ds) (dataCode r) (dataArm r c) ts vs :=
        ⟨sel,arm,grades,hv.trans hy⟩
      exact noLive z nr m.step
    | @observer B p hb hp =>
      obtain ⟨r,_,hd,key,_,gs,_⟩ := lookup_method load hb hp
      have live : p.1.grade ≠ .zero := by
        have formed := (receiver_formed load hb).1
        simp only [receiverOK,Bool.and_eq_true,List.all_eq_true] at formed
        have h := (formed.2 _ (List.fst_mem_of_mem_zipIdx hp)).1
        intro e
        rw [e] at h
        contradiction
      rw [← key] at hd
      have forceEq := forced (st := st) load hd (grades.trans gs.symm)
      rw [key] at forceEq
      have prod := ((hx live forceEq).output load (receiver_rigid load hb)).producer load hb
      obtain ⟨_,red⟩ := (producerSpine prod (right live forceEq) (ex live)).observe load hb hp grades
      exact noLive live nr red

private theorem classifyApp {g y A : Term d} {B : Term (d+1)}
    (ok : admit ds = true) (hf : Class ds (n := 0) g (.pi q A B))
    (hx : q ≠ .zero → force ds st f = true → Class ds (n := 0) y A)
    (er : erase f = f) (ef : project ρ f = erase g)
    (ex : q ≠ .zero → project ρ x = erase y)
    (stop : tick ds st ρ (.app q f x) = none) :
    Class ds (n := 0) (.app q g y) (B.instantiate y) := by
  have load := loaded ok
  cases hf with
  | lam e =>
    cases (e.pi_inj (disjoint load)).1
    obtain ⟨b,rfl⟩ := stoppedLam (stoppedApp stop).1 er ef
    exact (noBeta (stoppedApp stop).2.1).elim
  | spine tr ty e =>
    cases ty with
    | sort => exact (Marked.univPi (disjoint load) e).elim
    | output => exact (rigidPi load (tr.output.rigid load) e.symm).elim
    | more form =>
      obtain ⟨rfl,_,cod⟩ := e.pi_inj (disjoint load)
      exact .spine (tr.next y) (form.sub (Subst.preserves_instantiate (d := d) (n := 0) y))
        (cod.instantiate (.refl _))
    | input =>
      obtain ⟨rfl,dom,_⟩ := e.pi_inj (disjoint load)
      exact (inputFires ok tr (fun z h => (hx z h).conv dom.symm) er ef ex stop).elim

private theorem classifyStopped {m : Nat} {Γ : Context (d+m)} {s A : Term (d+m)}
    (ok : admit ds = true) (typed : Typed ds Γ s A) (empty : m = 0)
    (ctx : HEq Γ (types ds)) (er : erase t = t) (proj : HEq (project ρ t) (erase s))
    (stop : tick ds st ρ t = none) : Class ds s A := by
  induction typed generalizing t with
  | var => subst empty; cases ctx; exact globalSlot (loaded ok) _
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

variable {D : Family d} {B : Receiver d} {s y : Term (d+0)} {xs : Args d}

private theorem spineAgreement {us : Args d}
    (rigid : lookup (program ds) j = none) (stop : tick ds st ρ t = none)
    (proj : project ρ t = erase (applyArgs (head (n := 0) j) us))
    (path : Steps (program ds) (n := 0) (applyArgs (head j) us) y) :
    ∃ (ts : Args (d+n)) (ys : Args d),
      t = applyArgs (head j) ts ∧ y = applyArgs (head (n := 0) j) ys ∧
      ts.map Prod.fst = us.map Prod.fst ∧ ys.map Prod.fst = us.map Prod.fst := by
  obtain ⟨ts,et,ht⟩ := stoppedSpine stop proj
  obtain ⟨ys,ey,hy⟩ := steps_spine rigid path
  refine ⟨ts,ys,et,ey,ht,?_⟩
  clear ht proj path ey
  induction hy with
  | nil => rfl
  | cons _ _ ih => exact congrArg (_ :: ·) ih

/-- The stopped machine and every source reduct expose the same constructor.
Only the grades of the field spines are compared here. The strategy may
leave work in a field, even when the source reduct is normal. -/
theorem stoppedAgreement (ok : admit ds = true) (mem : Marked.Declared ds D)
    (typed : Typed ds (n := 0) (types ds) s (applyArgs (head D.key.level) xs))
    (er : erase t = t) (proj : project ρ t = erase s) (stop : tick ds st ρ t = none)
    (path : Steps (program ds) (n := 0) s y) :
    ∃ c ∈ D.ctors, ∃ (ts : Args (d+n)) (ys : Args d),
      t = applyArgs (head c.key.level) ts ∧ y = applyArgs (head (n := 0) c.key.level) ys ∧
      ts.map Prod.fst = ctorGrades D c ∧ ys.map Prod.fst = ctorGrades D c := by
  have load := loaded ok
  have cls := classifyStopped ok typed rfl HEq.rfl er (heq_of_eq proj) stop
  obtain ⟨c,hc,us,rfl,hu⟩ := (cls.output load (mem.family load)).value load mem
  obtain ⟨ts,ys,et,ey,ht,hy⟩ := spineAgreement (mem.ctor load hc) stop proj path
  exact ⟨c,hc,ts,ys,et,ey,ht.trans hu,hy.trans hu⟩

/-- A weak stop with a closed typed representative at data already
exposes a saturated constructor in the actual, possibly open, term. -/
theorem stoppedValue (ok : admit ds = true) (mem : Marked.Declared ds D)
    (typed : Typed ds (n := 0) (types ds) s (applyArgs (head D.key.level) xs))
    (er : erase t = t) (proj : project ρ t = erase s) (stop : tick ds st ρ t = none) :
    Value D t := by
  obtain ⟨c,hc,ts,_,et,_,ht,_⟩ := stoppedAgreement ok mem typed er proj stop .nil
  exact ⟨c,hc,ts,et,ht⟩

/-- Weak execution exposes the same producer slot and argument grades as
every reduct of the typed representative. In particular, different intro
slots for the same receiver stay distinct. -/
theorem stoppedProducerAgreement (ok : admit ds = true) (mem : Block.codata B ∈ ds)
    (typed : Typed ds (n := 0) (types ds) s (applyArgs B.key.term xs))
    (er : erase t = t) (proj : project ρ t = erase s) (stop : tick ds st ρ t = none)
    (path : Steps (program ds) (n := 0) s y) :
    Producer B t ∧ Producer B (n := 0) y ∧
    ∃ (k : Fin d) (ts : Args (d+n)) (ys : Args d), t = applyArgs (head k) ts ∧
      y = applyArgs (head (n := 0) k) ys ∧ ts.map Prod.fst = ys.map Prod.fst := by
  have load := loaded ok
  have cls := classifyStopped ok typed rfl HEq.rfl er (heq_of_eq proj) stop
  have prod := (cls.output load (receiver_rigid load mem)).producer load mem
  refine ⟨producerSpine prod stop proj,?_⟩
  cases prod with
  | roll grades =>
    obtain ⟨ts,ys,et,rfl,ht,hy⟩ := spineAgreement (Marked.rollRigid load mem) stop proj path
    exact ⟨.roll (hy.trans grades),_,ts,ys,et,rfl,ht.trans hy.symm⟩
  | intro hi grades =>
    obtain ⟨ts,ys,et,rfl,ht,hy⟩ := spineAgreement (Marked.introRigid load mem hi) stop proj path
    exact ⟨.intro hi (hy.trans grades),_,ts,ys,et,rfl,ht.trans hy.symm⟩

theorem stoppedProducer (ok : admit ds = true) (mem : Block.codata B ∈ ds)
    (typed : Typed ds (n := 0) (types ds) s (applyArgs B.key.term xs))
    (er : erase t = t) (proj : project ρ t = erase s) (stop : tick ds st ρ t = none) :
    Producer B t :=
  (stoppedProducerAgreement ok mem typed er proj stop .nil).1

end Linea.Core.Mixed.Runtime
