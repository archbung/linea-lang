import Linea.Core.DeclarationEquality
import Linea.Library
import Linea.Surface.Universes
import Linea.Explicit
import Linea.Deploy.Emit

/-! Build-time only. Select a closed entry in an admitted table.
The validation executable imports both this module and the generated
constant. Only the constant and runtime go into the delivered program. -/
namespace Linea.Deploy.Build
open Core Surface
local instance : BEq String := ⟨fun a b => decide (a = b)⟩

variable {d : Nat}

private def slot (env : Environment d) (name : String) : Except String (Fin d) := do
  let some key := env.names.lookup name | throw s!"missing declaration {name}"
  let some level := env.library.resolve key | throw s!"unknown declaration key for {name}"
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

private def select (s : Source) (c : Checked s.env.library) :
    Except ByteArray ((d : Nat) × Selection d) := do
  let entry ← (classify s.env c.type).mapError message
  return ⟨s.size,s.env,entry,c⟩

/-- Higher-level applications may allocate extra prelude slots. Carry
the checked file's entire table through emission and validation. The
launcher still accepts only a concrete entry defined by the client. -/
def fromFile (args : List String) (bytes : ByteArray) :
    Except ByteArray ((d : Nat) × Selection d) := do
  match args with
  | ["surface",_,name] =>
    let report := fun (e : Surface.Error) => e.render "input" bytes
    let ds ← (Universes.declarations bytes).mapError report
    for decl in ds do
      unless decl.kind == .equation do
        throw (report (failure .declaration decl.name.site "expected signed definitions only"))
    let s ← (Linea.Library.checkBytes bytes).mapError report
    unless ds.any fun d => d.vars.isEmpty && d.name.text == name do
      throw (message s!"no definition named {name}")
    let some c := s.definitions.lookup name | throw (message s!"no definition named {name}")
    select s c
  | ["core",_] =>
    let .ok lib := Linea.Library.preludeFile | throw (message "failed to check the prelude")
    let req ← (Explicit.parse lib.env bytes).mapError fun diag =>
      (Surface.Error.invalid diag).render "input" bytes
    select lib (← (check lib.env req).mapError message)
  | _ => throw (message "expected surface FILE NAME or core FILE")

private def lookupEntry (env : Environment d) (type : Term d) : Except String (Entry d) := do
  let scope := Term.var (← slot env "Scope")
  let nat := Term.var (← slot env "Nat")
  let result := Term.var (← slot env "Result")
  let expected := Term.pi .many scope (.pi .many nat.weaken
    (.pi .many nat.weaken.weaken result.weaken.weaken.weaken))
  unless type == expected do throw "expected lookup : Scope -> Nat -> Nat -> Result"
  return .lookup ⟨← slot env "Nat.Zero", ← slot env "Nat.Succ",
    ← slot env "Bit.Off", ← slot env "Bit.On", ← slot env "Scope.End",
    ← slot env "Scope.Bound", ← slot env "Result.Missing", ← slot env "Result.Uses"⟩

/-- Check imports before opening the closed modules. Keep the ordinary
prelude and launcher independent of the worker's data declarations. -/
private def worker (lib : Source) (schema input : ByteArray) :
    Except ByteArray ((d : Nat) × Selection d) := do
  let inputs := Linea.Prelude.sources ++ [⟨"Scope.linea",schema⟩,⟨"input",input⟩]
  let (bundle,s) ← (Modules.bootstrap inputs).mapError fun e =>
    e.error.render e.input.path e.input.bytes
  -- A helper can request a new prelude instance without declaring a new family.
  unless bundle.data.map (·.name.text) == lib.families ++ ["Scope","Result"] do
    throw (message "unexpected lookup declarations")
  unless bundle.concrete.contains "lookup" do throw (message "missing lookup definition")
  let some c := s.definitions.lookup "lookup" | throw (message "missing lookup definition")
  let entry ← (lookupEntry s.env c.type).mapError message
  return ⟨s.size,s.env,entry,c⟩

def load (args : List String) : IO (Except ByteArray ((d : Nat) × Selection d)) := do
  let some path := (args[1]? : Option String)
    | return .error (message "expected surface FILE NAME or core FILE")
  let bytes ← IO.FS.readBinFile path
  if let ["lookup",_] := args then
    let .ok lib := Linea.Library.preludeFile | return .error (message "failed to check the prelude")
    return worker lib (← IO.FS.readBinFile "Scope.linea") bytes
  return fromFile args bytes

def report (msg : ByteArray) : IO UInt32 := do
  let stderr ← IO.getStderr
  stderr.write msg
  stderr.flush
  return 1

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
  | .lookup tags =>
    let some answer := tags.decode result.value | throw "unexpected lookup result"
    return answer
  | .nat zero succ =>
    let some n := Checker.readNat zero succ result.value | throw "expected a numeral"
    return toString n
  | .bits off on =>
    if result.value == .var off then return "Off"
    if result.value == .var on then return "On"
    throw "expected a bit"

/-- Write constructor trees directly, independently of the argv decoder.
A helper call would introduce a beta step before structural comparison. The literal
answers also catch source changes that preserve types and erasure agreement. -/
private def lookupSamples : List (List String × String × String) :=
  [(["0","0"], "End Zero Zero", "Missing 0"),
   (["2","7","2","type","6","3","term","2"], "(Bound two On six (Bound three Off two End)) two seven", "Missing 7"),
   (["2","7","2","type","6","3","term","2","2","term","4","2","term","5"],
    "(Bound two On six (Bound three Off two (Bound two Off four (Bound two Off five End)))) two seven", "Uses 4 7"),
   (["2","7","2","term","5","2","term","4"], "(Bound two Off five (Bound two Off four End)) two seven",
    "Uses 5 7")]

private def validateWorker (s : Selection d) (v : Image d) :
    Except String (List (List String × String)) := do
  let src : Source := ⟨d,s.env,s.checked.valid.admitted,[],[("lookup",s.checked)],[]⟩
  let fixtures := "two : Nat\ntwo = Succ (Succ Zero)\nthree : Nat\nthree = Succ two\n" ++
    "four : Nat\nfour = Succ three\nfive : Nat\nfive = Succ four\n" ++
    "six : Nat\nsix = Succ five\nseven : Nat\nseven = Succ six\n"
  lookupSamples.mapM fun (args,expr,want) => do
    let input := fixtures ++ "answer : Result\nanswer = lookup " ++ expr ++ "\n"
    let defs ← (src.checkBytes input.toUTF8).mapError fun _ => "invalid lookup control"
    let some c := defs.lookup "answer" | throw "missing lookup control"
    let got ← validateCall s v args c.term c.type
    unless got == want do throw s!"lookup {args} returned {got}, expected {want}"
    return (args,got)

def validate (s : Selection d) (v : Image d) : Except String (List (List String × String)) := do
  unless matchesImage s v do throw "emitted image differs from checked entry"
  match s.entry with
  | .lookup .. => validateWorker s v
  | .nat .. => return [([],← validateCall s v [] s.checked.term s.checked.type)]
  | .bits .. =>
    let mut answers := []
    for b in ["Off","On"] do
      for x in ["Off","On"] do
        let selector := Term.var (← slot s.env ("Bit." ++ b))
        let payload := Term.var (← slot s.env ("Bit." ++ x))
        let t := Term.app .one (.app .one s.checked.term selector) payload
        let got ← validateCall s v [b,x] t (.var (← slot s.env "Bit"))
        answers := ([b,x], got) :: answers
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
        for (words, answer) in answers do
          IO.println (String.intercalate " " words ++ "\t" ++ answer)
        return 0
    IO.eprintln "emitted scope differs from checked entry"
    return 1

end Linea.Deploy.Build
