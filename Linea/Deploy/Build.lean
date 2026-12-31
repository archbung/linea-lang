import Linea.Library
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

private def lookupTags (env : Environment d) : Except String (Lookup d) := do
  return ⟨← slot env "Nat.Zero", ← slot env "Nat.Succ",
    ← slot env "Bit.Off", ← slot env "Bit.On", ← slot env "Scope.End",
    ← slot env "Scope.Bound", ← slot env "Result.Missing", ← slot env "Result.Uses"⟩

private def lookupEntry (env : Environment d) (type : Term d) : Except String (Entry d) := do
  let scope := Term.var (← slot env "Scope")
  let nat := Term.var (← slot env "Nat")
  let result := Term.var (← slot env "Result")
  let expected := Term.pi .many scope (.pi .many nat.weaken
    (.pi .many nat.weaken.weaken result.weaken.weaken.weaken))
  unless type == expected do throw "expected lookup : Scope -> Nat -> Nat -> Result"
  return .lookup (← lookupTags env)

private def eventsEntry (env : Environment d) (type : Term d) : Except String (Entry d) := do
  let events := Term.var (← slot env "Events")
  let answers := Term.var (← slot env "Answers")
  unless type == .pi .many events answers.weaken do
    throw "expected resolve : Events -> Answers"
  return .events ⟨← lookupTags env, ← slot env "Events.Done", ← slot env "Events.Enter",
    ← slot env "Events.Use", ← slot env "Events.Leave", ← slot env "Answers.Complete",
    ← slot env "Answers.Invalid", ← slot env "Answers.Answer"⟩

/-- Check imports before opening the closed modules. Keep the ordinary
prelude and launcher independent of the worker's data declarations. -/
private def worker (lib : Source) (deps : List Modules.Input) (input : ByteArray)
    (extra : List String) (name : String)
    (classifyEntry : {n : Nat} → Environment n → Term n → Except String (Entry n)) :
    Except ByteArray ((d : Nat) × Selection d) := do
  let inputs := Linea.Library.sources ++ deps ++ [⟨"input",input⟩]
  let (_,s) ← (Modules.bootstrap inputs).mapError fun e =>
    e.error.render e.input.path e.input.bytes
  unless s.families == lib.families ++ ["Scope","Result"] ++ extra do
    throw (message s!"unexpected {name} declarations")
  let some c := s.definitions.lookup name | throw (message s!"missing {name} definition")
  let entry ← (classifyEntry s.env c.type).mapError message
  return ⟨s.size,s.env,entry,c⟩

private def dependency (name : String) : IO Modules.Input := do
  return ⟨name,← IO.FS.readBinFile name⟩

def load (args : List String) : IO (Except ByteArray ((d : Nat) × Selection d)) := do
  let some path := (args[1]? : Option String)
    | return .error (message "expected surface FILE NAME or core FILE")
  let .ok lib := Linea.Library.preludeFile | return .error (message "failed to check the prelude")
  let bytes ← IO.FS.readBinFile path
  if let ["lookup",_] := args then
    return worker lib [← dependency "Scope.linea"] bytes [] "lookup" lookupEntry
  if let ["events",_] := args then
    return worker lib [← dependency "Scope.linea", ← dependency "Lookup.linea",
      ← dependency "Events.linea"] bytes ["Events","Answers"] "resolve" eventsEntry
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
  | .events tags =>
    let some answer := tags.decode result.value | throw "unexpected event result"
    return answer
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

private def eventSamples : List (List String × String × String) :=
  [([], "Done", "Complete"),
   (["use","2","7"], "(Use two seven Done)", "Missing 7 Complete"),
   (["leave"], "(Leave Done)", "Invalid"),
   (["enter","2","4","enter","2","5","use","2","6","leave","use","2","7","leave"],
    "(Enter two four (Enter two five (Use two six (Leave (Use two seven (Leave Done))))))",
    "Uses 5 6 Uses 4 7 Complete")]

private def validateWorker (s : Selection d) (v : Image d) (name result : String)
    (samples : List (List String × String × String)) :
    Except String (List (List String × String)) := do
  let src : Source := ⟨d,s.env,s.checked.valid.admitted,[],[(name,s.checked)],[]⟩
  let fixtures := "two : Nat\ntwo = Succ (Succ Zero)\nthree : Nat\nthree = Succ two\n" ++
    "four : Nat\nfour = Succ three\nfive : Nat\nfive = Succ four\n" ++
    "six : Nat\nsix = Succ five\nseven : Nat\nseven = Succ six\n"
  samples.mapM fun (args,expr,want) => do
    let input := fixtures ++ s!"answer : {result}\nanswer = {name} " ++ expr ++ "\n"
    let defs ← (src.checkBytes input.toUTF8).mapError fun _ => s!"invalid {name} control"
    let some c := defs.lookup "answer" | throw s!"missing {name} control"
    let got ← validateCall s v args c.term c.type
    unless got == want do throw s!"{name} {args} returned {got}, expected {want}"
    return (args,got)

def validate (s : Selection d) (v : Image d) : Except String (List (List String × String)) := do
  unless matchesImage s v do throw "emitted image differs from checked entry"
  match s.entry with
  | .lookup .. => validateWorker s v "lookup" "Result" lookupSamples
  | .events .. => validateWorker s v "resolve" "Answers" eventSamples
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
