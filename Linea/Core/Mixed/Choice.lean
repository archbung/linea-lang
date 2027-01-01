import Linea.Core.Mixed.Allocation
import Linea.Core.Methods

/-! Recover the scanner metadata at each operation of an allocated
table. An erased prefix and a complete list of alternatives suffice
for a common payment, whether the head is a roll or an eliminator. -/
namespace Linea.Core.Mixed
open Budget Dispatch Usage
variable {d n : Nat} {ds : Library d}

private theorem choice_levels (ds : Library d) :
    ((ds.flatMap Block.choices).map (fun p => p.1.val)).Sublist
      ((roles ds).map (fun p => p.1.level.val)) := by
  induction ds with
  | nil => exact .slnil
  | cons b ds ih =>
    rw [roles, List.flatMap_cons, List.flatMap_cons, List.map_append, List.map_append]
    refine List.Sublist.append ?_ ih
    cases b <;> simp only [Block.choices, Block.roles, List.map_cons, List.map_nil,
      List.map_append, List.map_map, Function.comp_def]
    · exact List.Sublist.cons _ (List.sublist_append_right _ _)
    · exact List.Sublist.cons _ ((List.Sublist.cons_cons _ (List.nil_sublist _)).trans
        (List.sublist_append_right _ _))

private theorem choice_mem (ok : allocated ds = true) {j : Fin d} {g : Option Choice}
    (mem : (j,g) ∈ ds.flatMap Block.choices) : (signature ds).choice j = g := by
  have nd := List.Nodup.sublist (choice_levels ds) (role_nodup ok)
  change choice ds j = g
  unfold choice
  rw [find_unique_nat _ nd mem]
  rfl

private theorem choice_none (ok : allocated ds = true) {key : Key d} {r : Role}
    (mem : (key,r) ∈ roles ds)
    (ordinary : (match r with | .elim .. | .roll .. => false | _ => true) = true) :
    (signature ds).choice key.level = none := by
  change choice ds key.level = none
  rw [choice, List.find?_eq_none.mpr]
  · rfl
  intro p hp e
  have eq : key.level = p.1 := Fin.ext (Nat.eq_of_beq_eq_true e).symm
  obtain ⟨b,hb,hp⟩ := List.mem_flatMap.mp hp
  cases b with
  | data a =>
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
    have found : (u.key, Role.elim a.id u.scrut u.scheme.resultLevel) ∈ roles ds :=
      List.mem_flatMap.mpr ⟨_, hb, List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_map_of_mem hu))⟩
    cases (unique_role ok mem found eq).symm
    contradiction
  | codata B =>
    cases List.mem_singleton.mp hp
    have found : (B.roll, Role.roll B.id) ∈ roles ds :=
      List.mem_flatMap.mpr ⟨_, hb, List.mem_cons_of_mem _
        (List.mem_append_right _ List.mem_cons_self)⟩
    cases (unique_role ok mem found eq).symm
    contradiction

variable {a : Instance d} {B : Receiver d}

theorem choice_ctor (ok : allocated ds = true) (ha : Block.data a ∈ ds)
    {c : a.family.Ctor} (hc : c ∈ a.family.ctors) :
    (signature ds).choice c.key.level = none :=
  choice_none (r := .ctor a.id) ok (List.mem_flatMap.mpr ⟨_, ha, List.mem_cons_of_mem _
    (List.mem_append_left _ (List.mem_map_of_mem hc))⟩) rfl

theorem choice_elim (ok : allocated ds = true) (ha : Block.data a ∈ ds)
    {r : Rule d} (hr : r ∈ a.family.rules) :
    (signature ds).choice r.key.level = a.family.group := by
  rw [← a.family.owns hr]
  exact choice_mem ok (List.mem_flatMap.mpr ⟨_, ha, List.mem_map_of_mem hr⟩)

theorem choice_roll (ok : allocated ds = true) (hb : Block.codata B ∈ ds) :
    (signature ds).choice B.roll.level = B.group :=
  choice_mem ok (List.mem_flatMap.mpr ⟨_, hb, List.mem_cons_self⟩)

theorem choice_intro (ok : allocated ds = true) (hb : Block.codata B ∈ ds)
    {I : Intro d} (hi : I ∈ B.intros) :
    (signature ds).choice I.key.level = none :=
  choice_none (r := .intro B.id I.level) ok (List.mem_flatMap.mpr ⟨_, hb, List.mem_cons_of_mem _
    (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hi)))⟩) rfl

theorem choice_observer (ok : allocated ds = true) (hb : Block.codata B ∈ ds)
    {m : Method d B.index.isSome (depth B.arity B.index.isSome)} (hm : m ∈ B.methods) :
    (signature ds).choice m.key.level = none :=
  choice_none (r := .observer B.id) ok (List.mem_flatMap.mpr ⟨_, hb, List.mem_cons_of_mem _
    (List.mem_append_left _ (List.mem_map_of_mem hm))⟩) rfl

variable {sig : Signature d} {k : Key d} {f : Term (d+n)} {u : Budget n}

theorem ordinary_paid (h : sig.choice k.level = none) (args : List (Term (d+n))) :
    Demand sig (many .zero k.term args) empty := by
  have head : Demand (n := n) sig k.term empty := by
    simp only [Demand, Key.term, scan, Slot.split_decl, start, h, State.out]
    exact Paid.decl _
  generalize k.term = t at head ⊢
  induction args generalizing t with
  | nil => exact head
  | cons x xs ih => exact ih _ (head.erased x)

theorem ordinary_bound (h : sig.choice k.level = none) {args : List (Term (d+n))}
    (p : Demand sig (many .zero k.term args) u) : Fits empty u := by
  have head : Demand (n := n) sig k.term empty := ordinary_paid h []
  have hp := head.running.parameters args p
  simp only [Demand, Key.term, scan, Slot.split_decl, start, h, State.out] at hp
  exact Paid.global_bound _ hp

theorem choice_pending (args : List (Term (d+n))) {left extra : Nat}
    (h : sig.choice k.level = some ⟨left + args.length, extra⟩) :
    scan sig (many .zero k.term args) = .pending left extra := by
  have pass {f : Term (d+n)} (e : scan sig f = .pending (left + args.length) extra) :
      scan sig (many .zero f args) = .pending left extra := by
    clear h
    induction args generalizing f with
    | nil => exact e
    | cons x xs ih =>
      apply ih (f := .app .zero f x)
      rw [scan, e]
      rfl
  apply pass
  simp only [Key.term, scan, Slot.split_decl, start, h]

private theorem finish (y : Term (d+n)) (ms : List (Term (d+n))) {v : Cost (d+n)}
    (h : scan sig f = .collecting ms.length v) :
    Running sig (many .one f (y::ms)) ∧ ∀ u, (Demand sig (many .one f (y::ms)) u ↔
      Paid v u ∧ ∀ x ∈ y::ms, Demand sig x u) := by
  induction ms generalizing y f v with
  | nil =>
    change Running sig (.app .one f y) ∧ ∀ u, (Demand sig (.app .one f y) u ↔ _)
    unfold Running Demand
    rw [scan, h]
    refine ⟨rfl, fun u => ?_⟩
    simp only [List.forall_mem_singleton]
    exact ⟨Paid.arms, fun p => Use.alt p.1 p.2⟩
  | cons m ms ih =>
    obtain ⟨r,rest⟩ := ih m (f := .app .one f y) (v := .alt v (scan sig y).out)
      (by rw [scan,h]; rfl)
    refine ⟨r,fun u => (rest u).trans ?_⟩
    rw [List.forall_mem_cons (a := y), ← and_assoc]
    exact and_congr ⟨Paid.arms, fun p => Use.alt p.1 p.2⟩ Iff.rfl

variable {args ms : List (Term (d+n))}

/-- At zero methods the head itself must pay. A single method uses
ordinary linear application. Larger lists complete a shared group. -/
theorem choice_complete
    (h : sig.choice k.level = if ms.length < 2 then none else some ⟨args.length, ms.length-2⟩) :
    Running sig (many .one (many .zero k.term args) ms) ∧ ∀ u,
      (Demand sig (many .one (many .zero k.term args) ms) u ↔
        (ms = [] → Fits empty u) ∧ ∀ m ∈ ms, Demand sig m u) := by
  cases ms with
  | nil =>
    change sig.choice k.level = none at h
    have p := ordinary_paid h args
    refine ⟨p.running, fun u => ?_⟩
    exact ⟨fun hp => ⟨fun _ => ordinary_bound h (args := args) hp, by simp⟩,
      fun hp => Paid.widen p (hp.1 rfl)⟩
  | cons x ms =>
    cases ms with
    | nil =>
      change sig.choice k.level = none at h
      have p := ordinary_paid h args
      refine ⟨p.running.app .one x, fun u => ?_⟩
      simp only [List.cons_ne_nil, false_implies, true_and, List.forall_mem_singleton]
      constructor
      · intro hp
        obtain ⟨_,_,hf,hx,l⟩ := p.running.split (q := .one) (x := x) hp
        rw [scale_one] at l
        exact Paid.widen (hx (by decide)) (((ordinary_bound h hf).add fits_self).trans l)
      · intro hx
        have pay := p.app (q := .one) (fun _ => hx)
        rw [scale_one, empty_add] at pay
        exact pay
    | cons y ys =>
      have e := choice_pending (sig := sig) (k := k) args (left := 0) (extra := ys.length)
        (by simpa [show ¬ys.length + 1 + 1 < 2 by omega] using h)
      obtain ⟨r,rest⟩ := finish y ys (sig := sig) (f := .app .one (many .zero k.term args) x)
        (v := (scan sig x).out) (by rw [scan,e]; rfl)
      refine ⟨r,fun u => (rest u).trans ?_⟩
      simp only [List.cons_ne_nil, false_implies, true_and, List.forall_mem_cons]
      rfl

theorem choice_paid
    (h : sig.choice k.level = if ms.length < 2 then none else some ⟨args.length, ms.length-2⟩)
    (methods : ∀ m ∈ ms, Demand sig m u) (reuse : Fits empty u) :
    Demand sig (many .one (many .zero k.term args) ms) u :=
  ((choice_complete (k := k) (args := args) (ms := ms) h).2 u).mpr ⟨fun _ => reuse, methods⟩

end Linea.Core.Mixed
