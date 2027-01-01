import Linea.Core.Mixed.SpecBase

/-! A binding requests an operation of one owner at a particular slot.
`checkBindings_sound` gives both the actual role and an exact criterion
for sharing a slot, including when two symbolic seeds coincide. -/
namespace Linea.Core.Mixed.Spec
open Scheme
variable {p d : Nat} {α β : Type}

/-- Constructors and methods are numbered from zero within their owner. -/
inductive Operation (α : Type) where
  | family
  | ctor (ordinal : Nat)
  | elim (scrut : Grade) (answer : α)
  | receiver
  | observer (ordinal : Nat)
  | roll
  | intro (seed : α)
  deriving DecidableEq

def Operation.map (f : α → β) : Operation α → Operation β
  | .family => .family
  | .ctor n => .ctor n
  | .elim q u => .elim q (f u)
  | .receiver => .receiver
  | .observer n => .observer n
  | .roll => .roll
  | .intro u => .intro (f u)

def Operation.role (owner : InstanceId) : Operation Nat → Role
  | .family => .family owner
  | .ctor _ => .ctor owner
  | .elim q u => .elim owner q u
  | .receiver => .receiver owner
  | .observer _ => .observer owner
  | .roll => .roll owner
  | .intro u => .intro owner u

structure Binding (p d : Nat) where
  owner : Request p
  op : Operation (Level p)
  slot : Fin d

def Binding.key (ρ : Val p) (x : Binding p d) : InstanceId × Operation Nat :=
  (⟨x.owner.origin, x.owner.levels.map (Level.eval ρ)⟩, x.op.map (Level.eval ρ))

private def operations : Block d → List (Key d × InstanceId × Operation Nat)
  | .data a =>
    (a.family.key, a.id, .family) ::
      (a.family.ctors.zipIdx.map (fun (c, n) => (c.key, a.id, .ctor n)) ++
       a.family.rules.map (fun r => (r.key, a.id, .elim r.scrut r.scheme.resultLevel)))
  | .codata B =>
    (B.key, B.id, .receiver) ::
      (B.methods.zipIdx.map (fun (m, n) => (m.key, B.id, .observer n)) ++
       (B.roll, B.id, .roll) :: B.intros.map (fun i => (i.key, B.id, .intro i.level)))

def operationAt (ds : Library d) (j : Fin d) : Option (InstanceId × Operation Nat) :=
  ((ds.flatMap operations).find? fun a => a.1.level.val == j.val).map Prod.snd

private theorem discardIndex (g : α → β) (xs : List α) (n : Nat) :
    (xs.zipIdx n).map (fun x => g x.1) = xs.map g := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => simp only [List.zipIdx_cons, List.map_cons, ih]

private theorem operation_roles (b : Block d) :
    (operations b).map (fun a => (a.1, a.2.2.role a.2.1)) = b.roles := by
  cases b <;> simp only [operations, Block.roles, List.map_cons, List.map_append,
    List.map_map, Function.comp_def, Operation.role]
  case data a => rw [discardIndex (xs := a.family.ctors) (fun c => (c.key, Role.ctor a.id))]
  case codata B => rw [discardIndex (xs := B.methods) (fun m => (m.key, Role.observer B.id))]

theorem role_operationAt (ds : Library d) (j : Fin d) :
    Mixed.role ds j = (operationAt ds j).map (fun a => a.2.role a.1) := by
  have e : roles ds = (ds.flatMap operations).map (fun a => (a.1, a.2.2.role a.2.1)) := by
    simp only [roles, List.map_flatMap, operation_roles]
  rw [Mixed.role, e, List.find?_map, operationAt, Option.map_map, Option.map_map]
  rfl

private theorem operations_map (f : Nat → Nat) (b : Block d) :
    operations (block f b) =
      (operations b).map (fun a => (a.1, ident f a.2.1, a.2.2.map f)) := by
  cases b with
  | data a =>
    obtain ⟨id, key, k, p, ix, u, cs, r, l, more⟩ := a
    simp only [block, inst, operations, Specialize.rules, List.map_cons, List.map_append,
      List.map_map, Function.comp_def, Operation.map, Specialize.scheme, Specialize.resultLevel]
    cases ix <;> simp only [Specialize.family, List.zipIdx_map, List.map_map] <;> rfl
  | codata B =>
    obtain ⟨_, _, _, _, ix, _, _, _, _⟩ := B
    cases ix <;> simp only [block, receiver, operations, List.map_cons, List.map_append,
      List.zipIdx_map, List.map_map] <;> rfl

theorem operationAt_map (f : Nat → Nat) (ds : Library d) (j : Fin d) :
    operationAt (table f ds) j =
      (operationAt ds j).map (fun a => (ident f a.1, a.2.map f)) := by
  have e : (table f ds).flatMap operations =
      (ds.flatMap operations).map (fun a => (a.1, ident f a.2.1, a.2.2.map f)) := by
    simp only [table, List.flatMap_map, List.map_flatMap, operations_map]
  rw [operationAt, e, List.find?_map, operationAt, Option.map_map, Option.map_map]
  rfl

structure BindingsValid (L : Labels p) (ρ : Val p) (ds : Library d)
    (bindings : List (Binding p d)) : Prop where
  exactAt : ∀ x ∈ bindings, operationAt (table (assign L ρ) ds) x.slot = some (x.key ρ)
  roleAt : ∀ x ∈ bindings, Mixed.role (table (assign L ρ) ds) x.slot =
    some ((x.key ρ).2.role (x.key ρ).1)
  alias_iff : ∀ x ∈ bindings, ∀ y ∈ bindings, x.slot = y.slot ↔ x.key ρ = y.key ρ

private def tupleBy (r : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: xs, b :: ys => r a b && tupleBy r xs ys
  | _, _ => false

private def opBy (r : α → α → Bool) : Operation α → Operation α → Bool
  | .family, .family | .receiver, .receiver | .roll, .roll => true
  | .ctor i, .ctor j | .observer i, .observer j => decide (i = j)
  | .elim q u, .elim t v => decide (q = t) && r u v
  | .intro u, .intro v => r u v
  | _, _ => false

private def agree (r : Level p → Level p → Bool) (x : Binding p d)
    (origin : Nat) (levels : List (Level p)) (op : Operation (Level p)) : Bool :=
  decide (x.owner.origin = origin) && tupleBy r x.owner.levels levels && opBy r x.op op

private def slotOK (L : Labels p) (es : Equalities p) (ds : Library d) (x : Binding p d) :=
  match operationAt ds x.slot with
  | none => false
  | some (id, op) => agree es.equal x id.origin (id.levels.map L) (op.map L)

/-- For different slots, require evidence that some part of the
operation or its owner differs throughout this branch. -/
private def separate (xs : Apart p) (x y : Binding p d) : Bool :=
  decide (x.slot = y.slot) ||
    !agree (fun u v => !apart xs u v) x y.owner.origin y.owner.levels y.op

/-- Branches record inequalities between the chosen representatives.
If v aliases u, the request at v and a competing request at w can
therefore use the recorded u ≠ w, even when v ≠ w is absent. -/
private def representative (L : Labels p) (ds : Library d) (x : Binding p d) : Binding p d :=
  match operationAt ds x.slot with
  | none => x
  | some (id, op) => ⟨⟨id.origin,id.levels.map L⟩,op.map L,x.slot⟩

private def disjointSlots (xs : Apart p) (bs : List (Binding p d)) :=
  bs.all fun x => bs.all (separate xs x)

def checkBindings (L : Labels p) (xs : Apart p) (es : Equalities p) (ds : Library d)
    (bindings : List (Binding p d)) : Bool :=
  bindings.all (slotOK L es ds) &&
    (disjointSlots xs bindings || disjointSlots xs (bindings.map (representative L ds)))

variable {L : Labels p} {xs : Apart p} {es : Equalities p} {ρ : Val p}
  {ds : Library d} {bindings : List (Binding p d)}

private theorem tuple_eq (facts : es.Hold ρ) {us vs : List (Level p)}
    (h : tupleBy es.equal us vs = true) :
    us.map (Level.eval ρ) = vs.map (Level.eval ρ) := by
  induction us generalizing vs with
  | nil => cases vs <;> first | rfl | contradiction
  | cons u us ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
      rw [List.map_cons, List.map_cons, Equalities.equal_sound facts a, ih b]

private theorem op_eq (facts : es.Hold ρ) {x y : Operation (Level p)}
    (h : opBy es.equal x y = true) :
    x.map (Level.eval ρ) = y.map (Level.eval ρ) := by
  cases x <;> cases y <;>
    simp only [opBy, Bool.and_eq_true, decide_eq_true_eq, Operation.map] at * <;>
    try first | contradiction | rfl | rw [h]
  · rw [h.1, Equalities.equal_sound facts h.2]
  · rw [Equalities.equal_sound facts h]

private theorem slot_sound (facts : es.Hold ρ) {x : Binding p d}
    (h : slotOK L es ds x = true) :
    operationAt (table (assign L ρ) ds) x.slot = some (x.key ρ) := by
  unfold slotOK at h
  rw [operationAt_map]
  cases e : operationAt ds x.slot with
  | none => rw [e] at h; contradiction
  | some a =>
    obtain ⟨id, op⟩ := a
    rw [e] at h
    simp only [agree, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨origin, levels⟩, operation⟩ := h
    have op_map : (op.map L).map (Level.eval ρ) = op.map (assign L ρ) := by cases op <;> rfl
    rw [Option.map_some, Binding.key, origin, tuple_eq facts levels, op_eq facts operation,
      op_map, List.map_map]
    rfl

private theorem mayAgree (apartOK : Valid xs ρ) {u v : Level p}
    (e : u.eval ρ = v.eval ρ) : (!apart xs u v) = true := by
  have ne : apart xs u v ≠ true := fun h => apart_sound apartOK h e
  rw [Bool.eq_false_iff.mpr ne, Bool.not_false]

private theorem tuple_mayAgree (apartOK : Valid xs ρ) {us vs : List (Level p)}
    (h : us.map (Level.eval ρ) = vs.map (Level.eval ρ)) :
    tupleBy (fun u v => !apart xs u v) us vs = true := by
  induction us generalizing vs with
  | nil => cases vs <;> first | rfl | contradiction
  | cons u us ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨a, b⟩ := List.cons.inj h
      exact Bool.and_eq_true_iff.mpr ⟨mayAgree apartOK a, ih b⟩

private theorem op_mayAgree (apartOK : Valid xs ρ) {x y : Operation (Level p)}
    (h : x.map (Level.eval ρ) = y.map (Level.eval ρ)) :
    opBy (fun u v => !apart xs u v) x y = true := by
  cases x <;> cases y <;>
    simp only [opBy, Bool.and_eq_true, decide_eq_true_eq, Operation.map, Operation.elim.injEq,
      Operation.ctor.injEq, Operation.observer.injEq, Operation.intro.injEq] at * <;>
    try first | contradiction | rfl | exact h
  · exact ⟨h.1, mayAgree apartOK h.2⟩
  · exact mayAgree apartOK h

private theorem separate_sound (apartOK : Valid xs ρ) {x y : Binding p d}
    (h : separate xs x y = true) (e : x.key ρ = y.key ρ) : x.slot = y.slot := by
  simp only [Binding.key, Prod.mk.injEq, InstanceId.mk.injEq] at e
  obtain ⟨⟨origin, levels⟩, operation⟩ := e
  simpa only [separate, agree, origin, decide_true, tuple_mayAgree apartOK levels,
    op_mayAgree apartOK operation, Bool.and_true, Bool.not_true, Bool.or_false,
    decide_eq_true_eq] using h

private theorem representative_eq {x : Binding p d}
    (h : operationAt (table (assign L ρ) ds) x.slot = some (x.key ρ)) :
    (representative L ds x).slot = x.slot ∧ (representative L ds x).key ρ = x.key ρ := by
  rw [operationAt_map] at h
  obtain ⟨⟨id,op⟩,e,key⟩ := Option.map_eq_some_iff.mp h
  rw [representative,e,← key]
  cases op <;> simp only [Binding.key,ident,Operation.map,List.map_map] <;> exact ⟨trivial,rfl⟩

theorem checkBindings_sound (facts : es.Hold ρ) (apartOK : Valid xs ρ)
    (ok : checkBindings L xs es ds bindings = true) : BindingsValid L ρ ds bindings := by
  obtain ⟨slots,distinct⟩ := Bool.and_eq_true_iff.mp ok
  have bound (x) (mem : x ∈ bindings) := slot_sound facts (List.all_eq_true.mp slots x mem)
  simp only [Bool.or_eq_true,disjointSlots,List.all_eq_true] at distinct
  refine ⟨bound, ?_, ?_⟩
  · intro x hx
    rw [role_operationAt, bound x hx]
    rfl
  · intro x hx y hy
    constructor
    · intro same
      have h := bound x hx
      rw [same, bound y hy] at h
      exact (Option.some.inj h).symm
    · intro eq
      rcases distinct with requested | chosen
      · exact separate_sound apartOK (requested x hx y hy) eq
      · obtain ⟨slotX,keyX⟩ := representative_eq (bound x hx)
        obtain ⟨slotY,keyY⟩ := representative_eq (bound y hy)
        rw [← slotX,← slotY]
        exact separate_sound apartOK
          (chosen _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hy))
          (keyX.trans (eq.trans keyY.symm))

/-- First-occurrence resolution identifies owners. Sharing an operation
slot additionally requires agreement on the member, mode or seed. -/
theorem BindingsValid.resolve_iff (h : BindingsValid L ρ ds bindings)
    {x y : Binding p d} (hx : x ∈ bindings) (hy : y ∈ bindings) :
    x.slot = y.slot ↔
      (Choice.resolve x.owner (bindings.map Binding.owner)).run ρ =
        (Choice.resolve y.owner (bindings.map Binding.owner)).run ρ ∧
      x.op.map (Level.eval ρ) = y.op.map (Level.eval ρ) := by
  rw [h.alias_iff x hx y hy,
    Choice.alias_iff ρ (List.mem_map_of_mem hx) (List.mem_map_of_mem hy)]
  simp only [Binding.key, Request.key, Prod.mk.injEq, InstanceId.mk.injEq]

def roleLevels (f : Nat → Nat) : Role → Role
  | .family a => .family (ident f a)
  | .ctor a => .ctor (ident f a)
  | .elim a q u => .elim (ident f a) q (f u)
  | .receiver a => .receiver (ident f a)
  | .observer a => .observer (ident f a)
  | .roll a => .roll (ident f a)
  | .intro a v => .intro (ident f a) (f v)

theorem role_map (f : Nat → Nat) (ds : Library d) (j : Fin d) :
    Mixed.role (table f ds) j = (Mixed.role ds j).map (roleLevels f) := by
  rw [role_operationAt, operationAt_map, role_operationAt]
  cases operationAt ds j with
  | none => rfl
  | some a =>
    obtain ⟨_,op⟩ := a
    cases op <;> rfl

end Linea.Core.Mixed.Spec
