import Linea.Core.Mixed.Declaration
import Linea.Core.Mixed.Signatures

/-! Allocate the literal entries, roles and choice groups of an ordered
table. `roles_keys` relates lookup to the generated types. `signature_data`
recovers the data signature even when allocation fails. -/
namespace Linea.Core.Mixed
variable {d : Nat}

def Block.entries (cat : Catalog d) : Block d → List (Key d × Term d)
  | .data a => a.family.entries
  | .codata D =>
    (D.key, receiverType D) ::
      (D.methods.map (fun m => (m.key, observerType cat D m)) ++
       (D.roll, rollType cat D) :: D.intros.map (fun i => (i.key, introType cat D i)))

def entries (ds : Library d) := ds.flatMap (Block.entries (catalog ds))

/-- The slot key identifies a particular constructor or observer. Retain
the evaluated owner tuple and the additional level of each intro. -/
inductive Role where
  | family (owner : InstanceId)
  | ctor (owner : InstanceId)
  | elim (owner : InstanceId) (scrut : Grade) (answer : Nat)
  | receiver (owner : InstanceId)
  | observer (owner : InstanceId)
  | roll (owner : InstanceId)
  | intro (owner : InstanceId) (seed : Nat)
  deriving DecidableEq

def Block.roles : Block d → List (Key d × Role)
  | .data a =>
    (a.family.key, .family a.id) ::
      (a.family.ctors.map (fun c => (c.key, .ctor a.id)) ++
       a.family.rules.map (fun r => (r.key, .elim a.id r.scrut r.scheme.resultLevel)))
  | .codata D =>
    (D.key, .receiver D.id) ::
      (D.methods.map (fun m => (m.key, .observer D.id)) ++
       (D.roll, .roll D.id) :: D.intros.map (fun i => (i.key, .intro D.id i.level)))

def roles (ds : Library d) := ds.flatMap Block.roles

def role (ds : Library d) (j : Fin d) : Option Role :=
  ((roles ds).find? fun p => p.1.level.val == j.val).map Prod.snd

def resolveName (ds : Library d) (name : Nat) : Option (Fin d) :=
  ((entries ds).find? fun p => p.1.name == name).map fun p => p.1.level

def allocated (ds : Library d) : Bool :=
  decide ((entries ds).map (fun e => e.1.level.val) = List.range d) &&
  decide ((entries ds).map (fun e => e.1.name)).Nodup

def types (ds : Library d) : Context d := fun i =>
  ((entries ds)[i.rev.val]?.map Prod.snd).getD (.univ 0)

def Receiver.group (D : Receiver d) : Option Choice :=
  if D.methods.length < 2 then none
  else some ⟨depth D.arity D.index.isSome, D.methods.length - 2⟩

/-- A roll is rigid but can group alternatives. Keep even ungrouped
eliminators and rolls in the search so a later duplicate cannot supply
a group for the first matching head. -/
def Block.choices : Block d → List (Fin d × Option Choice)
  | .data a => a.family.rules.map fun r => (r.key.level, r.owner.group)
  | .codata D => [(D.roll.level, D.group)]

def choice (ds : Library d) (j : Fin d) : Option Choice :=
  ((ds.flatMap Block.choices).find? fun p => p.1.val == j.val).bind Prod.snd

def signature (ds : Library d) : Signature d := ⟨types ds, choice ds⟩

@[simp] theorem entries_data (xs : Catalog d) :
    entries (xs.map Block.data) = Families.entries (xs.map Instance.family) := by
  simp only [entries, Families.entries, List.flatMap_map]
  rfl

@[simp] theorem resolveName_data (xs : Catalog d) (name : Nat) :
    resolveName (xs.map Block.data) name = Families.resolve (xs.map Instance.family) name := by
  rw [resolveName, entries_data]
  rfl

@[simp] theorem allocated_data (xs : Catalog d) :
    allocated (xs.map Block.data) = Families.allocated (xs.map Instance.family) := by
  simp only [allocated, entries_data, Families.allocated]

@[simp] theorem types_data (xs : Catalog d) :
    types (xs.map Block.data) = Families.types (xs.map Instance.family) := by
  funext i
  simp only [types, entries_data, Families.types]

@[simp] theorem choice_data (xs : Catalog d) (j : Fin d) :
    choice (xs.map Block.data) j = (Families.signature (xs.map Instance.family)).choice j := by
  have rows : (xs.map Block.data).flatMap Block.choices =
      ((xs.map Instance.family).flatMap Family.rules).map (fun r => (r.key.level, r.owner.group)) := by
    simp only [List.flatMap_map, List.map_flatMap]
    rfl
  rw [choice, rows, List.find?_map, Option.bind_map]
  rfl

@[simp] theorem signature_data (xs : Catalog d) :
    signature (xs.map Block.data) = Families.signature (xs.map Instance.family) := by
  rw [signature, types_data, funext (choice_data xs)]
  rfl

theorem Block.roles_keys (cat : Catalog d) (b : Block d) :
    b.roles.map Prod.fst = (b.entries cat).map Prod.fst := by
  cases b <;> simp [Block.roles, Block.entries, Family.entries, Rule.entry, Function.comp_def]

theorem roles_keys (ds : Library d) :
    (roles ds).map Prod.fst = (entries ds).map Prod.fst := by
  simp only [roles, entries, List.map_flatMap, Block.roles_keys (catalog ds)]

variable {ds : Library d}

theorem layout (ok : allocated ds = true) :
    (entries ds).map (fun e => e.1.level.val) = List.range d ∧
    ((entries ds).map (fun e => e.1.name)).Nodup := by
  simpa only [allocated, Bool.and_eq_true, decide_eq_true_eq] using ok

theorem role_levels (ok : allocated ds = true) :
    (roles ds).map (fun p => p.1.level.val) = List.range d := by
  have eq := congrArg (List.map (fun k => k.level.val)) (roles_keys ds)
  simpa only [List.map_map, Function.comp_def, (layout ok).1] using eq

private theorem range_order (n : Nat) : (List.range n).Pairwise (· < ·) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.range_succ, List.pairwise_append]
    refine ⟨ih, by simp, ?_⟩
    intro i hi j hj
    rw [List.mem_singleton.mp hj]
    exact List.mem_range.mp hi

theorem find_unique_nat {α : Type} (f : α → Nat) {xs : List α}
    (nd : (xs.map f).Nodup) {x : α} (mem : x ∈ xs) :
    xs.find? (fun y => f y == f x) = some x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rw [List.find?_cons]
    rcases List.mem_cons.mp mem with rfl | tail
    · rw [show (f x == f x) = true from Nat.beq_refl _]
    · have ne : ¬ (f y == f x) = true := fun e =>
        nd.1 (List.mem_map.mpr ⟨_, tail, (Nat.eq_of_beq_eq_true e).symm⟩)
      rw [Bool.eq_false_iff.mpr ne]
      exact ih nd.2 tail

theorem role_nodup (ok : allocated ds = true) :
    ((roles ds).map (fun e => e.1.level.val)).Nodup := by
  rw [role_levels ok]
  exact (range_order d).imp fun h => Nat.ne_of_lt h

theorem role_eq (ok : allocated ds = true) {key : Key d} {r : Role}
    (p : (key, r) ∈ roles ds) : role ds key.level = some r := by
  have nd := role_nodup ok
  unfold role
  rw [find_unique_nat _ nd p]
  rfl

/-- Even a specialized intro and its owner's roll have distinct levels. -/
theorem unique_role (ok : allocated ds = true) {k l : Key d} {r s : Role}
    (p : (k, r) ∈ roles ds) (q : (l, s) ∈ roles ds) (e : k.level = l.level) :
    r = s := by
  have a := role_eq ok p
  rw [e, role_eq ok q] at a
  exact (Option.some.inj a).symm

theorem covers_role (ok : allocated ds = true) (j : Fin d) :
    ∃ r, role ds j = some r := by
  have mem : j.val ∈ (roles ds).map (fun p => p.1.level.val) := by
    rw [role_levels ok]
    exact List.mem_range.mpr j.isLt
  obtain ⟨⟨k, r⟩, p, e⟩ := List.mem_map.mp mem
  rw [← show k.level = j from Fin.ext e]
  exact ⟨r, role_eq ok p⟩

theorem resolveName_eq (ok : allocated ds = true) {key : Key d} {t : Term d}
    (p : (key, t) ∈ entries ds) : resolveName ds key.name = some key.level := by
  unfold resolveName
  rw [find_unique_nat _ (layout ok).2 p]
  rfl

/-- Entry positions count forward from zero. Context variables count
backwards from the last declaration. -/
theorem entry (ok : allocated ds = true) {key : Key d} {t : Term d}
    (p : (key, t) ∈ entries ds) :
    (signature ds).types (Slot.decl (n := 0) key.level) = t := by
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp p
  have position := congrArg (fun xs => xs[i]?) (layout ok).1
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, eq, Option.map_some] at position
  have bound := congrArg List.length (layout ok).1
  simp only [List.length_map, List.length_range] at bound
  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_range] at position
  have pos : (Slot.decl (n := 0) key.level).rev.val = i := by
    have e : key.level.val = i := Option.some.inj position
    simp [Slot.decl, Fin.rev]
    omega
  simp only [signature, types, pos, List.getElem?_eq_getElem hi, eq, Option.map_some,
    Option.getD_some]

theorem entry_levels_append (xs ys : Library d) :
    (entries (xs ++ ys)).map (fun e => e.1.level.val) =
    (entries xs).map (fun e => e.1.level.val) ++ (entries ys).map (fun e => e.1.level.val) := by
  have keys : (entries (xs ++ ys)).map Prod.fst =
      (entries xs).map Prod.fst ++ (entries ys).map Prod.fst := by
    simp only [← roles_keys, roles, List.flatMap_append, List.map_append]
  simpa only [List.map_append, List.map_map, Function.comp_def] using
    congrArg (List.map (fun k => k.level.val)) keys

/-- A later block cannot claim an earlier slot. The catalog may change
the types of unresolved references but never their slot positions. -/
theorem prefix_order {xs ys : Library d} (ok : allocated (xs ++ ys) = true)
    {k l : Key d} {t u : Term d} (p : (k, t) ∈ entries xs) (q : (l, u) ∈ entries ys) :
    k.level.val < l.level.val := by
  have ordered := range_order d
  rw [← (layout ok).1, entry_levels_append, List.pairwise_append] at ordered
  exact ordered.2.2 _ (List.mem_map_of_mem p) _ (List.mem_map_of_mem q)

theorem block_order (ok : allocated ds = true) {b : Block d} (p : b ∈ ds) :
    (b.roles.map (fun e => e.1.level.val)).Pairwise (· < ·) := by
  have ordered := range_order d
  rw [← role_levels ok, roles, List.map_flatMap] at ordered
  exact (List.pairwise_flatMap.mp ordered).1 b p

end Linea.Core.Mixed
