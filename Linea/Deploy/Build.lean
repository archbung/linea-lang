import Linea.Library
import Linea.Explicit
import Linea.Deploy.Emit

/-! Build-time only. Select a closed entry in the embedded prelude.
The validation executable imports both this module and the generated
constant. Only the constant and runtime go into the delivered program. -/
namespace Linea.Deploy.Build
open Core Surface
local instance : BEq String := ⟨fun a b => decide (a = b)⟩

variable {d : Nat}

private def slot (env : Environment d) (name : String) : Except String (Fin d) := do
  let some key := env.names.lookup name | throw s!"missing prelude name {name}"
  let some level := env.library.resolve key | throw s!"unknown prelude key for {name}"
  return Slot.decl (n := 0) level

private def classify (env : Environment d) (type : Term d) : Except String (Entry d) := do
  let bit := Term.var (← slot env "Bit")
  let bits := Term.pi .one bit (.pi .one bit.weaken bit.weaken.weaken)
  if type == bits then return .bits (← slot env "Bit.Off") (← slot env "Bit.On")
  if type == .var (← slot env "Nat") then
    return .nat (← slot env "Nat.Zero") (← slot env "Nat.Succ")
  throw "unsupported entry type (expected %1 Bit -> %1 Bit -> Bit or Nat)"

private def check (env : Environment d) (req : Explicit.Request d) :
    Except String (Checked env.library) := do
  match Checker.tryCheck env.library 512 .empty req.term req.expected Budget.empty with
  | some (.isTrue ok) => return ⟨req.term,req.expected,ok,[]⟩
  | some (.isFalse _) => throw "Core rejected the type or usage"
  | none => throw "inconclusive: checker fuel exhausted"

structure Selection (d : Nat) where
  env : Environment d
  entry : Entry d
  checked : Checked env.library

def Selection.image (s : Selection d) : Image d :=
  ⟨s.env.library, s.entry, Runtime.erase s.checked.term⟩

private def message (text : String) := (text ++ "\n").toUTF8

def fromFile (lib : Source) (args : List String) (bytes : ByteArray) :
    Except ByteArray (Selection lib.size) := do
  let checked ← match args with
    | ["surface",_,name] => do
      let defs ← (lib.checkBytes bytes).mapError fun e => e.render "input" bytes
      let some c := defs.lookup name | throw (message s!"no definition named {name}")
      pure c
    | ["core",_] => do
      let req ← (Explicit.parse lib.env bytes).mapError fun diag =>
        (Surface.Error.invalid diag).render "input" bytes
      (check lib.env req).mapError message
    | _ => throw (message "expected surface FILE NAME or core FILE")
  return ⟨lib.env,← (classify lib.env checked.type).mapError message,checked⟩

def load (args : List String) : IO (Except ByteArray ((d : Nat) × Selection d)) := do
  let some path := (args[1]? : Option String)
    | return .error (message "expected surface FILE NAME or core FILE")
  let .ok lib := Linea.Library.preludeFile | return .error (message "failed to check the prelude")
  let bytes ← IO.FS.readBinFile path
  return (fromFile lib args bytes).map fun s => ⟨lib.size,s⟩

def report (msg : ByteArray) : IO UInt32 := do
  let stderr ← IO.getStderr
  stderr.write msg
  stderr.flush
  return 1

-- Compare the complete structure, including binder and declaration levels,
-- grades, annotation terms, elimination modes and ordered constructors.
deriving instance DecidableEq for Key, Parameters, Index, Fields, Constructor, ElimMode, Family

def matchesImage (s : Selection d) (v : Image d) : Bool :=
  decide (s.env.library = v.table) && decide (s.entry = v.entry) &&
    Runtime.erase s.checked.term == v.code

private def validateCall (s : Selection d) (v : Image d) (args : List String)
    (term type : Term d) : Except String String := do
  let c ← check s.env ⟨term,type⟩
  unless v.call args == some (Runtime.erase c.term) do throw "application mismatch"
  let some result := Checker.evaluate 4096 c.valid
    | throw "inconclusive: source evaluation fuel exhausted"
  match s.entry with
  | .nat zero succ =>
    let some n := Checker.readNat zero succ result.value | throw "expected a numeral"
    return toString n
  | .bits off on =>
    if result.value == .var off then return "Off"
    if result.value == .var on then return "On"
    throw "expected a bit"

def validate (s : Selection d) (v : Image d) : Except String (List String) := do
  unless matchesImage s v do throw "emitted image differs from checked entry"
  match s.entry with
  | .nat .. => return [← validateCall s v [] s.checked.term s.checked.type]
  | .bits .. =>
    let mut answers := []
    for b in ["Off","On"] do
      for x in ["Off","On"] do
        let selector := Term.var (← slot s.env ("Bit." ++ b))
        let payload := Term.var (← slot s.env ("Bit." ++ x))
        let t := Term.app .one (.app .one s.checked.term selector) payload
        answers := (← validateCall s v [b,x] t (.var (← slot s.env "Bit"))) :: answers
    return answers.reverse

/-- Import the elaborated constant, reread the same source snapshot and
produce a checkable typed record plus the expected observations. -/
def verify (v : Image d) (args : List String) : IO UInt32 := do
  match ← load args with
  | .error msg => report msg
  | .ok ⟨k,s⟩ =>
    if h : k = d then
      match validate s (h.symm ▸ v) with
      | .error msg => IO.eprintln msg; return 1
      | .ok answers =>
        let text := Explicit.printRequest s.env ⟨s.checked.term,s.checked.type⟩ ++ "\n"
        let .ok req := Explicit.parse s.env text.toUTF8
          | IO.eprintln "cannot read back checked Core"; return 1
        unless req.term == s.checked.term && req.expected == s.checked.type do
          IO.eprintln "checked Core record changed on readback"
          return 1
        IO.FS.writeFile "entry.core" text
        for answer in answers do IO.println answer
        return 0
    IO.eprintln "emitted scope differs from checked entry"
    return 1

end Linea.Deploy.Build
