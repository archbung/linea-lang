import Linea.Core.Mixed.Choice
import Linea.Core.Mixed.Compile
import Linea.Core.Mixed.MapDemandRows
import Linea.Core.Mixed.Validation

/-! Payment of the generated producer and observer spines. The grades
are checked on the same ordered arguments used by the contraction. -/
namespace Linea.Core.Mixed
open Budget Dispatch Usage
variable {d n k : Nat} {ds : Library d} {B : Receiver d} {I : Intro d}
  {sig : Signature d} {ys : Args (d+n)} {f : Term (d+n)} {u : Budget n}

private def unfinished (k : Nat) : State n → Prop
  | .run _ => False
  | .pending e m => k < e + m + 2
  | .collecting m _ => k < m + 1
  | .failed => True

private theorem advance_short {s : State n} (h : unfinished (k+1) s) (q : Grade) (c : Cost n) :
    unfinished k (s.advance q c) := by
  cases s with
  | run => contradiction
  | failed => trivial
  | pending e m =>
    cases e <;> cases q <;> simp [State.advance, unfinished] at * <;> omega
  | collecting m =>
    cases m <;> cases q <;> simp [State.advance, unfinished] at * <;> omega

private theorem short (h : unfinished ys.length (scan sig f)) :
    ¬ Usage.Demand sig (applyArgs f ys) u := by
  induction ys generalizing f with
  | nil =>
    intro hp
    have r : Running sig f := hp.running
    rw [r] at h
    contradiction
  | cons p ys ih =>
    apply ih (f := .app p.1 f p.2)
    rw [scan]
    exact advance_short h _ _

/-- No shorter spine can finish a group, even with malformed grades. -/
theorem choice_partial {key : Key d} {g : Choice} (h : sig.choice key.level = some g)
    (lt : ys.length < g.erased + g.extra + 2) :
    ¬ Usage.Demand sig (applyArgs key.term ys) u := by
  apply short
  simp only [Key.term, scan, Slot.split_decl, start, h, unfinished]
  exact lt

theorem roll_partial (ok : allocated ds = true) (hb : Block.codata B ∈ ds)
    (grouped : 2 ≤ B.methods.length) (lt : ys.length < (rollGrades B).length) :
    ¬ Usage.Demand (signature ds) (applyArgs B.roll.term ys) u := by
  have h := choice_roll ok hb
  rw [Receiver.group, ite_eq_right (Nat.not_lt.mpr grouped)] at h
  apply choice_partial (key := B.roll) h
  simp only [rollGrades, observerGrades, List.length_append, List.length_replicate] at lt
  dsimp only
  omega

private theorem same_grade {q : Grade} {xs : Args (d+n)}
    (h : xs.map Prod.fst = List.replicate k q) :
    ∃ ts, ts.length = k ∧ xs = uniform q ts := by
  refine ⟨xs.map Prod.snd, ?_, ?_⟩
  · simpa using congrArg List.length h
  · have len : xs.length = k := by simpa using congrArg List.length h
    rw [← len] at h
    rw [uniform, List.map_map]
    conv => lhs; rw [← List.map_id xs]
    exact List.map_congr_left fun x hx => Prod.ext (List.map_eq_replicate_iff.mp h x hx) rfl

private theorem positions {q : Grade} {xs zs : Args (d+n)} {ms : List (Term (d+n))}
    (left : xs.length = k) {m : Nat} (len : ms.length = m) :
    (∀ x ∈ ms, Usage.Demand sig x u) ↔
      (∀ j < m, Usage.Demand sig (arg (xs ++ (uniform q ms ++ zs)) (k+j)) u) := by
  subst k m
  have eq (j) (hj : j < ms.length) :
      arg (xs ++ (uniform q ms ++ zs)) (xs.length+j) = ms[j] := by
    rw [arg, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa [uniform]), uniform, List.getElem?_map,
      List.getElem?_eq_getElem hj]
    rfl
  constructor
  · intro all j hj
    rw [eq j hj]
    exact all _ (List.getElem_mem _)
  · intro all x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [← eq i hi]
    exact all i hi

/-- The nonempty method list can contain just one method. Its
linear application has the same payment law as a completed group. -/
theorem roll_payment (ok : load ds = true) (hb : Block.codata B ∈ ds)
    (hy : ys.map Prod.fst = rollGrades B) :
    Running (signature ds) (applyArgs B.roll.term ys) ∧ ∀ u,
    (Usage.Demand (signature ds) (applyArgs B.roll.term ys) u ↔
      ∀ j < B.methods.length,
        Usage.Demand (signature ds) (arg ys ((observerGrades B).length+j)) u) := by
  have nonempty : B.methods ≠ [] := by
    intro eq
    have good := (receiver_formed ok hb).1
    simp [receiverOK, eq] at good
  obtain ⟨xs, zs, rfl, hx, hz⟩ := List.map_eq_append_iff.mp hy
  obtain ⟨ps, lp, rfl⟩ := same_grade (k := depth B.arity B.index.isSome) hx
  obtain ⟨ms, lm, rfl⟩ := same_grade hz
  have choice := choice_roll (ordered ok) hb
  rw [Receiver.group, ← lm, ← lp] at choice
  rw [append]
  obtain ⟨run, pay⟩ := choice_complete (k := B.roll) (args := ps) (ms := ms) choice
  refine ⟨run,fun u => (pay u).trans ?_⟩
  have ne : ms ≠ [] := by
    intro e
    rw [e, List.length_nil] at lm
    exact nonempty (List.length_eq_zero_iff.mp lm.symm)
  have len : (uniform .zero ps).length = (observerGrades B).length := by
    simp [uniform, observerGrades, lp]
  have hp := positions (sig := signature ds) (q := .one) (zs := []) (u := u) len lm
  simpa only [ne, false_implies, true_and, List.append_nil] using hp

theorem observer_payment (ok : allocated ds = true) (hb : Block.codata B ∈ ds)
    {m : Method d B.index.isSome (depth B.arity B.index.isSome)} (hm : m ∈ B.methods)
    (hy : ys.map Prod.fst = observerGrades B) :
    Running (signature ds) (applyArgs m.key.term ys) ∧ ∀ u,
      (Usage.Demand (signature ds) (applyArgs m.key.term ys) u ↔ Fits empty u) := by
  obtain ⟨ps, _, rfl⟩ := same_grade (k := depth B.arity B.index.isSome) hy
  have ordinary := choice_observer ok hb hm
  have paid := ordinary_paid ordinary ps
  exact ⟨paid.running, fun _ => ⟨ordinary_bound ordinary (args := ps), Paid.widen paid⟩⟩

private theorem reuse_app (r : Running sig f)
    (init : ∀ u, Usage.Demand sig f u → Fits empty u) (x : Term (d+n)) :
    Usage.Demand sig (.app .many f x) u ↔ Usage.Demand sig f u ∧ Usage.Demand sig x u := by
  constructor
  · intro h
    obtain ⟨a,b,hf,hx,fit⟩ := r.split h
    have le : Fits b (scale .many b) := fun i => by
      change b i ≤ Grade.many.times (b i)
      cases b i <;> decide
    exact ⟨Paid.widen hf (by simpa only [add_empty] using
      (fits_self.add (MapDemand.reusable b)).trans fit),
      Paid.widen (hx (by decide)) (((init a hf).add le).trans fit)⟩
  · rintro ⟨hf,hx⟩
    have eq : add u (scale .many u) = u := by
      funext i
      have ok := init _ hf i
      change Grade.zero ≤ u i at ok
      unfold add scale
      revert ok
      cases u i <;> decide
    exact eq ▸ hf.app (q := .many) (fun _ => hx)

private theorem reuse_many (r : Running sig f)
    (init : ∀ u, Usage.Demand sig f u → Fits empty u) (ms : List (Term (d+n))) :
    Usage.Demand sig (many .many f ms) u ↔
      Usage.Demand sig f u ∧ ∀ x ∈ ms, Usage.Demand sig x u := by
  induction ms generalizing f with
  | nil => exact ⟨fun h => ⟨h, by simp⟩, And.left⟩
  | cons x xs ih =>
    have start : ∀ v, Usage.Demand sig (.app .many f x) v → Fits empty v :=
      fun v h => init v ((reuse_app r init x).mp h).1
    refine (ih (r.app .many x) start).trans ?_
    rw [reuse_app r init, and_assoc, List.forall_mem_cons]

/-- Every transition is an ordinary reusable argument. The allowance
must itself permit zero and pay each transition, including on prefixes
ending before the final transition. -/
theorem transitions_payment (ok : allocated ds = true) (hb : Block.codata B ∈ ds)
    (hi : I ∈ B.intros) {m : Nat}
    (hy : ys.map Prod.fst = List.replicate (B.arity+1) Grade.zero ++
      List.replicate m Grade.many) :
    Running (signature ds) (applyArgs I.key.term ys) ∧ ∀ u,
      (Usage.Demand (signature ds) (applyArgs I.key.term ys) u ↔
        Fits empty u ∧ ∀ j < m, Usage.Demand (signature ds) (arg ys (B.arity+1+j)) u) := by
  obtain ⟨xs, zs, rfl, hx, hz⟩ := List.map_eq_append_iff.mp hy
  obtain ⟨ps, lp, rfl⟩ := same_grade hx
  obtain ⟨ms, lm, rfl⟩ := same_grade hz
  have h := choice_intro ok hb hi
  have p := ordinary_paid h ps
  have bound : ∀ v, Usage.Demand (signature ds) (many .zero I.key.term ps) v → Fits empty v :=
    fun _ => ordinary_bound h
  rw [append]
  refine ⟨p.running.many .many ms, fun u => (reuse_many p.running bound ms).trans ?_⟩
  have len : (uniform .zero ps).length = B.arity+1 := by simp [uniform, lp]
  refine and_congr ⟨bound u, Paid.widen p⟩ ?_
  simpa only [List.append_nil] using
    positions (sig := signature ds) (q := .many) (zs := []) (u := u) len lm

private theorem intro_prefix (hy : ys.map Prod.fst = introGrades B) :
    ∃ xs zs, ys = xs ++ zs ∧ xs.length = B.arity+1+B.methods.length ∧
      xs.map Prod.fst = List.replicate (B.arity+1) Grade.zero ++
        List.replicate B.methods.length Grade.many ∧
      zs.map Prod.fst = (if B.index.isSome then [.zero] else []) ++ [.one] := by
  rw [introGrades, List.append_assoc] at hy
  obtain ⟨xs, zs, eq, hx, hz⟩ := List.map_eq_append_iff.mp hy
  exact ⟨xs,zs,eq,by simpa using congrArg List.length hx,hx,hz⟩

theorem callback_payment (ok : allocated ds = true) (hb : Block.codata B ∈ ds)
    (hi : I ∈ B.intros) (hy : ys.map Prod.fst = introGrades B) :
    Running (signature ds) (callback B I ys) ∧ ∀ u,
      (Usage.Demand (signature ds) (callback B I ys) u ↔
        Fits empty u ∧ ∀ j < B.methods.length,
          Usage.Demand (signature ds) (arg ys (B.arity+1+j)) u) := by
  obtain ⟨xs,zs,rfl,len,hx,_⟩ := intro_prefix hy
  obtain ⟨run,pay⟩ := transitions_payment ok hb hi hx
  rw [callback, ← len, List.take_left]
  refine ⟨run, fun u => (pay u).trans (and_congr Iff.rfl ?_)⟩
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [arg, arg, List.getElem?_append_left (by omega)]

private theorem intro_spine (I : Intro d) (hy : ys.map Prod.fst = introGrades B) :
    applyArgs I.key.term ys = .app .one (applyArgs (callback B I ys) (currentIndex B ys))
      (arg ys (depth (B.arity+1+B.methods.length) B.index.isSome)) := by
  obtain ⟨xs,zs,rfl,len,_,hz⟩ := intro_prefix hy
  rw [callback, currentIndex, ← len, List.take_left, append]
  cases b : B.index.isSome <;> rw [b] at hz
  · rcases zs with _ | ⟨⟨q,x⟩, zs⟩
    · contradiction
    simp at hz
    obtain ⟨rfl,rfl⟩ := hz
    rw [show depth xs.length false = xs.length from rfl, arg,
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  · rcases zs with _ | ⟨⟨q,i⟩, _ | ⟨⟨r,x⟩, zs⟩⟩
    · contradiction
    · simp at hz
    simp at hz
    obtain ⟨rfl,rfl,rfl⟩ := hz
    simp only [depth, ↓reduceIte, arg, List.getElem?_append_right (Nat.le_refl _),
      List.getElem?_append_right (Nat.le_succ _), show xs.length.succ - xs.length = 1 by omega,
      Nat.sub_self]
    rfl

private theorem erased_index (B : Receiver d) (ys : Args (d+n)) (r : Running sig f) :
    Running sig (applyArgs f (currentIndex B ys)) ∧ ∀ u,
      (Usage.Demand sig (applyArgs f (currentIndex B ys)) u ↔ Usage.Demand sig f u) := by
  unfold currentIndex
  split
  · exact ⟨r.app .zero _,fun _ => ⟨r.unerase, fun p => p.erased _⟩⟩
  · exact ⟨r,fun _ => Iff.rfl⟩

/-- Split the actual introduction at its seed. The optional state
index is erased and the preceding partial application is the callback. -/
theorem intro_payment (ok : allocated ds = true) (hb : Block.codata B ∈ ds)
    (hi : I ∈ B.intros) (hy : ys.map Prod.fst = introGrades B) :
    Running (signature ds) (applyArgs I.key.term ys) ∧ ∀ u,
      (Usage.Demand (signature ds) (applyArgs I.key.term ys) u ↔
        ∃ a b, Usage.Demand (signature ds) (callback B I ys) a ∧
          Usage.Demand (signature ds) (arg ys (depth (B.arity+1+B.methods.length)
            B.index.isSome)) b ∧ Fits (add a b) u) := by
  obtain ⟨r,eq⟩ := erased_index B ys (callback_payment ok hb hi hy).1
  rw [intro_spine I hy]
  refine ⟨r.app _ _,fun u => ⟨?_,?_⟩⟩
  · intro pay
    obtain ⟨a,b,hc,hx,fit⟩ := r.split pay
    rw [scale_one] at fit
    exact ⟨a,b,(eq a).mp hc,hx (by decide),fit⟩
  · rintro ⟨a,b,hc,hx,fit⟩
    exact Paid.widen (MapDemand.applyOne ((eq a).mpr hc) hx) fit

/-- Reusing all transitions for the callback and applying the selected
one to the seed fits the incoming allowance, even for aliased terms. -/
theorem intro_budget (ok : allocated ds = true) (hb : Block.codata B ∈ ds)
    (hi : I ∈ B.intros) (hy : ys.map Prod.fst = introGrades B) {j : Nat}
    (hj : j < B.methods.length)
    (pay : Usage.Demand (signature ds) (applyArgs I.key.term ys) u) :
    ∃ a b, Usage.Demand (signature ds) (callback B I ys) a ∧
      Usage.Demand (signature ds) (offer B j ys) b ∧ Fits (add (scale .many a) b) u := by
  obtain ⟨a,b,hc,hx,fit⟩ := ((intro_payment ok hb hi hy).2 u).mp pay
  obtain ⟨reuse,all⟩ := ((callback_payment ok hb hi hy).2 a).mp hc
  have hf := all j hj
  have current := ((erased_index B ys hf.running).2 a).mpr hf
  refine ⟨a,add a b,hc,MapDemand.applyOne current hx,?_⟩
  have eq : add (scale .many a) a = a := by
    funext i
    have ok := reuse i
    change Grade.zero ≤ a i at ok
    unfold add scale
    revert ok
    cases a i <;> decide
  rwa [← add_assoc, eq]

end Linea.Core.Mixed
