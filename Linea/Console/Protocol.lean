import Linea.Console.Codec

namespace Linea.Console
open Core Core.Checker Core.Dispatch
variable {d : Nat} {ds : Library d}

inductive Outcome where
  | success | ended | readFailed | writeFailed | uncertain
  deriving DecidableEq, Repr, Inhabited

inductive Ack where
  | ok | refused | unknown
  deriving DecidableEq, Repr

inductive Answer where
  | eof | failed | got (byte : UInt8)
  deriving DecidableEq, Repr

/-- Closed reply terms are constructed only by the selected provider. -/
structure Encoder (ds : Library d) (α : Type) where
  ty : Term d
  put : α → Term d
  checked : ∀ a, Ok ds (put a) ty
  cancel : Option {t : Term d // Ok ds t ty}

def mkEnum {α : Type} [DecidableEq α] (ok : ds.admit = true) (ty : Fin d) (all : List α)
    (complete : ∀ a, a ∈ all) (put : α → Fin d) : Option (Codec ds α) := do
  let tags := all.map put
  let get := fun i => all.find? fun a => decide (put a = i)
  if shape : matchesTable ds ty (tags.map (fun i => (i,[]))) = true then
    if typed : tags.all (fun i => tag ds i (slot ty)) = true then
      if inv : ∀ a ∈ all, get (put a) = some a then
        return enumCodec ds ok ty tags put get (fun a => inv a (complete a))
          (fun a => List.mem_map.mpr ⟨a,complete a,rfl⟩)
          (fun i h => by obtain ⟨a,_,rfl⟩ := List.mem_map.mp h; exact ⟨a,rfl⟩)
          shape (List.all_eq_true.mp typed)
  none

def mkPair {α : Type} (ok : ds.admit = true) (c : Codec ds α) (ty ctor : Fin d) :
    Option (Codec ds (α × α)) := do
  if shape : matchesTable ds ty [(ctor,[.one,.one])] = true then
    if typed : tag ds ctor (arrow c.ty (arrow c.ty (slot ty))) = true then
      return pairCodec c ok ty ctor shape typed
  none

def mkAnswer (ok : ds.admit = true) (c : Codec ds UInt8) (ty eof err got : Fin d) :
    Option (Encoder ds Answer) := do
  guard (matchesTable ds ty [(eof, []), (err, []), (got,[.many])])
  if he : tag ds eof (slot ty) = true then
    if hf : tag ds err (slot ty) = true then
      if hg : tag ds got (.pi .many c.ty (slot ty).weaken) = true then
        let put : Answer → Term d
          | .eof => slot eof
          | .failed => slot err
          | .got b => .app .many (slot got) (c.put b)
        return ⟨slot ty,put,by
          intro a
          cases a with
          | eof => exact tagOk ok he
          | failed => exact tagOk ok hf
          | got b =>
            have g := tagOk ok hg
            have x := c.checked b
            have t := (ready ok).apply (b := (slot ty).weaken) g.checks.typed x.checks.typed (.refl _)
            rw [Term.instantiate_weaken] at t
            exact ⟨ok,trivial,t,useApp g.checks.usage x.checks.usage⟩,none⟩
  none

def applied (i : Fin d) (s : Term d) := Term.app .zero (slot i) s

/-- Check both cases at this particular reply type. -/
def decision {α : Type} (enc : Encoder ds α) (owner yes no : Fin d) :
    Option (Encoder ds α) := do
  guard (matchesTable ds owner [(yes,[.zero,.one]),(no,[.zero])])
  let ty := applied owner enc.ty
  let f := applied yes enc.ty
  let stop := applied no enc.ty
  let .isTrue hf := Checker.check ds .empty f (arrow enc.ty ty) Budget.empty | none
  let .isTrue hs := Checker.check ds .empty stop ty Budget.empty | none
  return ⟨ty,fun a => call f (enc.put a),fun a => applyOk hf (enc.checked a),some ⟨stop,hs⟩⟩

def resultBody (i : Fin d) : Term (d+1) :=
  .app .zero (slot i).weaken (.var 0)

def doneBody (i : Fin d) (out : Term d) := arrow out.weaken (resultBody i)
def readBody (i : Fin d) (a : Term d) := arrow (arrow a.weaken (.var 0)) (resultBody i)
def writeBody (i : Fin d) (b a : Term d) := arrow b.weaken (readBody i a)

def stepRows (stop read write : Fin d) : Layout d :=
  [(stop,[.zero,.one]), (read,[.zero,.one]), (write,[.zero,.one,.one])]

structure Protocol (ds : Library d) where
  admitted : ds.admit = true
  byte : Codec ds UInt8
  answer : Encoder ds Answer
  ack : Encoder ds Ack
  outcome : Codec ds Outcome
  family : Fin d
  stop : Fin d
  read : Fin d
  write : Fin d
  shape : matchesTable ds family (stepRows stop read write) = true
  distinct : stop ≠ read
  doneTy : tag ds stop (.pi .zero (.univ 0) (doneBody family outcome.ty)) = true
  readTy : tag ds read (.pi .zero (.univ 0) (readBody family answer.ty)) = true
  writeTy : tag ds write (.pi .zero (.univ 0) (writeBody family byte.ty ack.ty)) = true

/-- A provider can only receive a request at its declared payload type. -/
inductive Stop (d : Nat) where
  | done (result : Outcome)
  | read (k : Term d)
  | write (b : UInt8) (k : Term d)

def decode (p : Protocol ds) : Term d → Option (Stop d)
  | .app .one (.app .zero (.var i) _) x =>
    if i = Slot.decl (n := 0) p.stop then (p.outcome.get x).map .done
    else if i = Slot.decl (n := 0) p.read then some (.read x) else none
  | .app .one (.app .one (.app .zero (.var i) _) b) k =>
    if i = Slot.decl (n := 0) p.write then (p.byte.get b).map (fun x => .write x k) else none
  | _ => none

def encoded (p : Protocol ds) (u : Term d) : Stop d → Term d
  | .done o => call (applied p.stop u) (p.outcome.put o)
  | .read k => call (applied p.read u) k
  | .write b k => call (call (applied p.write u) (p.byte.put b)) k

theorem decode_encoded (p : Protocol ds) (u : Term d) (r : Stop d) :
    decode p (encoded p u r) = some r := by
  have ne : Slot.decl (n := 0) p.read ≠ Slot.decl (n := 0) p.stop :=
    fun e => p.distinct (by simpa only [Slot.decl_rev] using congrArg Fin.rev e.symm)
  cases r <;> simp [encoded,call,applied,slot,head,decode,Codec.inverse,ne]

end Linea.Console
