import Linea.Core.Mixed.Allocation
import Linea.Core.Mixed.Dependencies

/-! Literal sorting uses the generated table directly. Data keeps its
existing admission checks. New formation conditions enter only through
a receiver, so they cannot reject a previously loadable data table. -/
namespace Linea.Core.Mixed
variable {d : Nat}

def Block.id : Block d → InstanceId
  | .data a => a.id
  | .codata D => D.id

def formed (ds : Library d) : Block d → Bool
  | .data _ => true
  | .codata D =>
    decide (ds.map Block.id).Nodup && receiverOK (catalog ds) D &&
      smallReceiver (catalog ds) (types ds) D

def load (ds : Library d) : Bool :=
  allocated ds && decide (∀ i, Families.sorted (types ds) i = true) && ds.all (formed ds)

def admissible (Γ : Context d) : Block d → Bool
  | .data a =>
    let D := a.family
    D.annotations && D.erasedOK && D.small Γ && D.modesOK
  | .codata _ => true

def admit (ds : Library d) : Bool :=
  load ds && ds.all (admissible (types ds))

theorem ordered {ds : Library d} (ok : load ds = true) : allocated ds = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1

theorem loaded {ds : Library d} (ok : admit ds = true) : load ds = true :=
  (Bool.and_eq_true_iff.mp ok).1

theorem receiver_formed {ds : Library d} (ok : load ds = true)
    {D : Receiver d} (hd : Block.codata D ∈ ds) :
    receiverOK (catalog ds) D = true ∧ smallReceiver (catalog ds) (types ds) D = true := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ hd
  simp only [formed, Bool.and_eq_true] at h
  exact ⟨h.1.2,h.2⟩

@[simp] theorem load_data (xs : Catalog d) :
    load (xs.map Block.data) = Families.load (xs.map Instance.family) := by
  have all : (xs.map Block.data).all (formed (xs.map Block.data)) = true := by
    rw [List.all_eq_true]
    intro a ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    rfl
  rw [load, allocated_data, types_data, all, Bool.and_true]
  rfl

@[simp] theorem admit_data (xs : Catalog d) :
    admit (xs.map Block.data) = Families.admit (xs.map Instance.family) := by
  rw [admit, load_data, types_data, Families.admit, List.all_map, List.all_map]
  rfl

end Linea.Core.Mixed
