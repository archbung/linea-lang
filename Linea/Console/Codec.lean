import Linea.Console.Checked

namespace Linea.Console
open Core Core.Checker Core.Dispatch
variable {d : Nat} {ds : Library d}

/-- A codec covers every closed normal inhabitant, even in a larger library. -/
structure Codec (ds : Library d) (α : Type) where
  ty : Term d
  put : α → Term d
  get : Term d → Option α
  checked : ∀ a, Ok ds (put a) ty
  inverse : ∀ a, get (put a) = some a
  covers : ∀ {x}, Ty ds x ty → NF ds x → ∃ a, x = put a

variable {α : Type}

/-- A nullary enumeration. Validate the decoding table in both directions. -/
def enumCodec (ds : Library d) (ok : ds.admit = true) (ty : Fin d)
    (tags : List (Fin d)) (encode : α → Fin d) (decode : Fin d → Option α)
    (roundtrip : ∀ a, decode (encode a) = some a)
    (present : ∀ a, encode a ∈ tags)
    (full : ∀ i ∈ tags, ∃ a, i = encode a)
    (shape : matchesTable ds ty (tags.map (fun i => (i,[]))) = true)
    (typed : ∀ i ∈ tags, tag ds i (slot ty) = true) : Codec ds α where
  ty := slot ty
  put a := slot (encode a)
  get x := (view (n := 0) x []).bind fun p => decode p.1
  checked a := tagOk ok (typed _ (present a))
  inverse a := by
    change (view (n := 0) (applyArgs (slot (encode a)) []) []).bind _ = _
    rw [view_args]
    exact roundtrip a
  covers ht nf := by
    obtain ⟨j,xs,m,rfl⟩ := inspect (us := []) ok shape ht nf
    obtain ⟨i,p,e⟩ := List.mem_map.mp m
    have h := (Prod.mk.inj e).2.symm
    cases List.map_eq_nil_iff.mp h
    obtain ⟨a,rfl⟩ := full i p
    exact ⟨a,congrArg slot (Prod.mk.inj e).1.symm⟩

def pairGet (c : Codec ds α) (x : Term d) : Option (α × α) :=
  match x with
  | .app .one (.app .one _ l) r => do return (← c.get l, ← c.get r)
  | _ => none

def pairCodec (c : Codec ds α) (ok : ds.admit = true) (ty ctor : Fin d)
    (shape : matchesTable ds ty [(ctor,[.one,.one])] = true)
    (typed : tag ds ctor (arrow c.ty (arrow c.ty (slot ty))) = true) :
    Codec ds (α × α) where
  ty := slot ty
  put a := call (call (slot ctor) (c.put a.1)) (c.put a.2)
  get := pairGet c
  checked a := applyOk (applyOk (tagOk ok typed) (c.checked a.1)) (c.checked a.2)
  inverse a := by simp [call,pairGet,c.inverse]
  covers ht nf := by
    obtain ⟨j,xs,m,rfl⟩ := inspect (us := []) ok shape ht nf
    obtain ⟨rfl,h⟩ := Prod.mk.inj (List.mem_singleton.mp m)
    rcases xs with _ | ⟨⟨q,x⟩,_|⟨⟨r,y⟩,_|_⟩⟩ <;> simp at h
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨l,r,_⟩ := twoFields ok (tagOk ok typed).checks.typed ht
    obtain ⟨a,e⟩ := c.covers l (fun _ s => nf (.appL (.appR s)))
    obtain ⟨b,f⟩ := c.covers r (fun _ s => nf (.appR s))
    exact ⟨(a,b), by dsimp at e f; subst x y; rfl⟩

def Codec.map {β : Type} (c : Codec ds α) (f : α → β) (g : β → α)
    (left : ∀ a, g (f a) = a) (right : ∀ b, f (g b) = b) : Codec ds β where
  ty := c.ty
  put b := c.put (g b)
  get x := (c.get x).map f
  checked b := c.checked _
  inverse b := by simp [c.inverse,right]
  covers h nf := by
    obtain ⟨a,rfl⟩ := c.covers h nf
    exact ⟨f a,by rw [left]⟩

abbrev Duo := Bool × Bool
abbrev Nibble := Duo × Duo
abbrev Bits := Nibble × Nibble

def bits (b : UInt8) : Bits :=
  let bit := fun i => b.toNat.testBit i
  (((bit 7,bit 6),(bit 5,bit 4)),((bit 3,bit 2),(bit 1,bit 0)))

def pack (b : Bits) : UInt8 :=
  let duo := fun (p : Duo) => p.1.toNat * 2 + p.2.toNat
  let nibble := fun (p : Nibble) => duo p.1 * 4 + duo p.2
  UInt8.ofNat (nibble b.1 * 16 + nibble b.2)

set_option maxHeartbeats 4000000 in
theorem pack_bits (b : UInt8) : pack (bits b) = b := by
  have h : ∀ i : Fin 256, pack (bits (UInt8.ofFin i)) = UInt8.ofFin i := by decide +kernel
  exact h b.toFin

set_option maxHeartbeats 4000000 in
theorem bits_pack (b : Bits) : bits (pack b) = b := by
  rcases b with ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨e,f⟩,⟨g,h⟩⟩⟩
  revert a b c d e f g h
  decide +kernel

end Linea.Console
