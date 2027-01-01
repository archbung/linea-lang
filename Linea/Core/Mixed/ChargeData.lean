import Linea.Core.Mixed.ChoiceSpines
import Linea.Core.Mixed.DataTypedMatch

/-! Charge a data rule in the full mixed signature. Only the raw match
is restricted to its data block. The method and field arguments can
themselves contain choices from any block in the table. See `chargeData`. -/
namespace Linea.Core.Mixed
open Budget Dispatch Usage

variable {d n k : Nat} {b : Bool} {S : Signature d} {D : Family d}
  {r f t x : Term (d+n)} {a u : Budget n}

private theorem recursiveMethods (ms : List (Term (d+n))) (run : Running S f)
    (start : ∀ {v}, Usage.Demand S f v → Reusable v)
    (pay : Usage.Demand S (many .many f ms) a) :
    Reusable a ∧ Usage.Demand S f a ∧ ∀ m ∈ ms, Usage.Demand S m a := by
  induction ms generalizing f with
  | nil => exact ⟨start pay,pay,by simp⟩
  | cons m ms ih =>
    have next : ∀ {v}, Usage.Demand S (.app .many f m) v →
        Reusable v ∧ Usage.Demand S f v ∧ Usage.Demand S m v := by
      intro v h
      obtain ⟨c,e,hf,hm,fit⟩ := run.split h
      have le : Fits e (scale .many e) := by
        intro i
        change e i ≤ Grade.many.times (e i)
        cases e i <;> decide
      have z := start hf
      exact ⟨(z.add (MapDemand.reusable e)).trans fit,
        Paid.widen hf (by simpa only [add_empty] using
          (fits_self.add (MapDemand.reusable e)).trans fit),
        Paid.widen (hm (by decide)) ((z.add le).trans fit)⟩
    obtain ⟨reuse,h,rest⟩ := ih (run.app .many m) (fun h => (next h).1) pay
    obtain ⟨_,hf,hm⟩ := next h
    refine ⟨reuse,hf,?_⟩
    rw [List.forall_mem_cons]
    exact ⟨hm,rest⟩

private theorem methods {ps ms : List (Term (d+n))} {P : Term (d+n)}
    (choice : S.choice D.elim.level = D.group) (hp : ps.length = D.arity)
    (hm : ms.length = D.ctors.length) (hf : f ∈ ms) :
    Running S (block D ps P ms) ∧ ∀ {a}, Usage.Demand S (block D ps P ms) a →
      Usage.Demand S f a ∧ (D.recursive = true → Reusable a) := by
  have eq : many .zero D.elim.term (ps ++ [P]) =
      Term.app .zero (many .zero D.elim.term ps) P := by
    unfold many uniform
    rw [List.map_append,Dispatch.append]
    rfl
  rw [block, ← eq, Family.methodGrade]
  cases rec : D.recursive with
  | true =>
    have ordinary : S.choice D.elim.level = none := by simp [choice,Family.group,rec]
    have run := (ordinary_paid ordinary (ps ++ [P])).running
    refine ⟨run.many _ _,fun p => ?_⟩
    obtain ⟨reuse,_,h⟩ := recursiveMethods ms run (fun h => ordinary_bound ordinary h) p
    exact ⟨h _ hf,fun _ => reuse⟩
  | false =>
    obtain ⟨run,law⟩ := choice_complete (k := D.elim) (sig := S) (args := ps ++ [P])
      (ms := ms) (by simp [choice,Family.group,rec,hp,hm])
    exact ⟨run,fun p => ⟨((law _).mp p).2 _ hf,by simp⟩⟩

-- Each constructor argument is charged sequentially. Erased scrutiny
-- needs no payment even for a malformed argument or a pending group.
private theorem fieldSplit {q : Grade} (run : Running S t)
    (pay : D.scrut ≠ .zero → Usage.Demand S (.app q t x) u) :
    ∃ v w, (D.scrut ≠ .zero → Usage.Demand S t v) ∧
      (D.fieldGrade q ≠ .zero → Usage.Demand S x w) ∧
      Fits (add (scale D.scrut v) (scale (D.fieldGrade q) w)) (scale D.scrut u) := by
  by_cases live : D.scrut ≠ .zero
  · obtain ⟨v,w,ht,hx,fit⟩ := run.split (pay live)
    refine ⟨v,w,fun _ => ht,fun h => hx ?_,?_⟩
    · rintro rfl
      apply h
      unfold Family.fieldGrade
      cases D.scrut <;> rfl
    · have eq : add (scale D.scrut v) (scale (D.fieldGrade q) w) =
          scale D.scrut (add v (scale q w)) := by
        funext i
        simp only [add,scale,Family.fieldGrade]
        cases D.scrut <;> cases q <;> cases v i <;> cases w i <;> rfl
      rw [eq]
      exact fit.scale _
  · have off := Decidable.byContradiction live
    refine ⟨empty,empty,fun h => (live h).elim,?_,?_⟩
    · simp [Family.fieldGrade,off,Grade.times]
    · simp only [Family.fieldGrade,off,Grade.times,scale_zero,add_empty]
      exact fits_self

-- A live recursive answer spends the method block again. Reusability
-- absorbs that cost even when the method captures alias the child.
private theorem childCost (D : Family d) (q : Grade) (reuse : Reusable a) (v w : Budget n) :
    add (add (add a v) (scale (D.childGrade q) w))
      (scale (D.fieldGrade q) (add a (scale D.scrut w))) =
      add a (add v (scale (D.fieldGrade q) w)) := by
  funext i
  have h : Grade.zero ≤ a i := reuse i
  simp only [add,scale,Family.childGrade,Family.fieldGrade]
  revert h
  cases D.scrut <;> cases a i <;> cases v i <;> cases w i <;> cases q <;> decide

-- After each field, the budget of the selected method plus the scaled
-- cost of the constructor prefix t covers the current application f.
private def Covers (D : Family d) (S : Signature d) (a : Budget n) (t f : Term (d+n)) :=
  ∀ {u}, (D.scrut ≠ .zero → Usage.Demand S t u) →
    Usage.Demand S f (add a (scale D.scrut u))

private theorem fields (hr : Usage.Demand S r a)
    (s : Subst (d+k) (d+n)) (fs : Fields d b k) (xs : Args (d+n))
    (grades : xs.map Prod.fst = fieldGrades fs) (sat : fs.recursive = true → Reusable a)
    (run : Running S t) (h : Covers D S a t f)
    (pay : D.scrut ≠ .zero → Usage.Demand S (applyArgs t xs) u) :
    Usage.Demand S (supply D r f s fs xs) (add a (scale D.scrut u)) := by
  induction fs generalizing t f xs with
  | result =>
    cases xs with
    | nil => exact h pay
    | cons => contradiction
  | field _ _ fs ih =>
    cases xs with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨_,z⟩ := y
      obtain ⟨rfl,e⟩ := List.cons.inj grades
      refine ih _ ys e sat (run.app _ z) ?_ pay
      intro _ p
      obtain ⟨_,_,ht,hz,fit⟩ := fieldSplit run p
      apply Paid.widen ((h ht).app hz)
      rw [add_assoc]
      exact fits_self.add fit
  | child _ i fs ih =>
    cases xs with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨q,z⟩ := y
      obtain ⟨rfl,e⟩ := List.cons.inj grades
      refine ih _ ys e (fun _ => sat rfl) (run.app _ z) ?_ pay
      intro _ p
      obtain ⟨_,w,ht,hz,fit⟩ := fieldSplit run p
      have child (on : D.childGrade q ≠ .zero) : Usage.Demand S z w := by
        apply hz
        unfold Family.childGrade at on
        split at on <;> first | assumption | contradiction
      have hi := MapDemand.applyIndex i s hr
      apply Paid.widen (((h ht).app child).app (fun on => hi.app (fun _ => hz on)))
      rw [childCost D q (sat rfl)]
      exact fits_self.add fit

private theorem indexedRun (run : Running S r) (i : Index d b n) :
    Running S (indexed r i) ∧ ∀ {a}, Usage.Demand S (indexed r i) a → Usage.Demand S r a := by
  cases i with
  | none => exact ⟨run,fun h => h⟩
  | atTerm => exact ⟨run.app _ _,fun h => run.unerase h⟩

/-- Payment of a successful data dispatch uses the selected scheme's
scrutiny grade, including for additional eliminators. -/
theorem chargeData {ds : Library d} (ok : load ds = true) {inst : Instance d}
    (ha : Block.data inst ∈ ds) {y : Term (d+n)}
    (e : Dispatch.step [inst.family] x = some y) :
    Running (signature ds) x ∧ ∀ {a}, Usage.Demand (signature ds) x a →
      Usage.Demand (signature ds) y a := by
  obtain ⟨rule,c,ps,qs,P,ms,i,fs,f,hd,hc,hp,_,hm,hg,hf,rfl,rfl⟩ := decompose e
  have member : rule ∈ inst.family.rules := by
    simpa using List.mem_of_find?_eq_some hd
  have owner := inst.family.owns member
  have choice : (signature ds).choice rule.scheme.elim.level = rule.scheme.group := by
    change (signature ds).choice rule.key.level = rule.owner.group
    rw [owner]
    exact choice_elim (ordered ok) ha member
  have ctor : ∀ c : rule.owner.Ctor, c ∈ rule.owner.ctors →
      (signature ds).choice c.key.level = none := by
    rw [owner]
    exact fun _ h => choice_ctor (ordered ok) ha h
  have mem := List.mem_of_find?_eq_some hc
  have ordinary := ctor c mem
  obtain ⟨run,paid⟩ := methods (D := rule.scheme) (P := P) choice hp hm (List.mem_of_getElem? hf)
  obtain ⟨head,strip⟩ := indexedRun run i
  refine ⟨head.app _ _,?_⟩
  intro a pay
  obtain ⟨u,v,hu,hv,fit⟩ := head.split pay
  obtain ⟨method,reuse⟩ := paid (strip hu)
  apply Paid.widen _ fit
  refine fields (strip hu) _ _ _ hg ?_ (ordinary_paid ordinary qs).running ?_ hv
  · exact fun recurs => reuse (List.any_eq_true.mpr ⟨c,mem,recurs⟩)
  · intro w hw
    apply Paid.widen method
    by_cases live : rule.scheme.scrut ≠ .zero
    · have bound := (ordinary_bound ordinary (hw live)).scale rule.scheme.scrut
      have eq : scale rule.scheme.scrut (empty : Budget n) = empty := by
        cases rule.scheme.scrut <;> rfl
      rw [eq] at bound
      simpa only [add_empty] using (fits_self (a := u)).add bound
    · rw [Decidable.byContradiction live,scale_zero,add_empty]
      exact fits_self

end Linea.Core.Mixed
