import Linea.Console
import Linea.Explicit
import Linea.Library

/-! Run from the package root. Read one more line than expected to detect trailing output. -/
local instance : BEq String := ⟨fun a b => decide (a = b)⟩

private def check (args : Array String) (code : UInt32) (out err : String) (exe := "core") : IO Unit := do
  let child ← IO.Process.spawn {
    cmd := ".lake/build/bin/" ++ exe, args, stdin := .null, stdout := .piped, stderr := .piped }
  let readLines := fun (h : IO.FS.Handle) (expected : String) => do
    let mut output := ""
    for _ in (expected.toUTF8.data.toList.map fun b => Char.ofNat b.toNat).splitOn '\n' do
      output := output ++ (← h.getLine)
    pure output
  let stdout ← readLines child.stdout out
  let stderr ← readLines child.stderr err
  let actual ← child.wait
  -- Use decidable equality directly to stay within the package axiom audit.
  unless decide (actual = code ∧ stdout = out ∧ stderr = err) do
    throw <| IO.userError s!"unexpected result from {exe}, stdout [{stdout}], stderr [{stderr}]"

open Linea.Core in
-- Observe the same closed request before normalizing its source.
-- Compare the complete strict data here and the weak constructor by
-- name. No claim about external stores follows from these closed calls.
private def sameResult (ds : Library d) (r : Linea.Explicit.Request d) : Bool :=
  match Checker.check ds .empty r.term r.expected Budget.empty with
  | .isFalse _ => false
  | .isTrue ok =>
    let c : Runtime.Closing ds (.empty : Locals d 0) Budget.empty Fin.elim0 :=
      .ofLocals (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    let strict := Runtime.observeTotal .strict ok c
    let weak := Runtime.observeTotal .name ok c
    let answer := Runtime.erase (Checker.evaluateTotal ok).value
    strict.2.isEmpty && weak.2.isEmpty && strict.1 == answer &&
      (Dispatch.view (d := d) (n := 0) weak.1 []).map (fun h => h.1.val) ==
        (Dispatch.view (d := d) (n := 0) answer []).map (fun h => h.1.val)

-- Elaborate a closed call to the actual example, then recheck its
-- expanded Core through both file commands. Keep the files for replay.
private def replay (client : String) (cases : List (String × String)) (calls : String) : IO Unit := do
  let bytes ← IO.FS.readBinFile ("examples/" ++ client ++ ".linea")
  let .ok s := Linea.Library.checkBytes (bytes ++ ("\n" ++ calls).toUTF8)
    | throw <| IO.userError s!"failed to load {client} calls"
  for (name,expected) in cases do
    let some entry := s.definitions.lookup name
      | throw <| IO.userError s!"missing {name} in {client}"
    let text := Linea.Explicit.printRequest s.env ⟨entry.term,entry.type⟩
    let .ok r := Linea.Explicit.parse s.env text.toUTF8
      | throw <| IO.userError s!"failed to parse {name}"
    unless r.term == entry.term && r.expected == entry.type do
      throw <| IO.userError s!"printing changed the call or type of {name}"
    unless sameResult s.env.library r do
      throw <| IO.userError s!"erased execution disagrees on {name}"
    let path := s!".lake/build/explicit/{name}.core"
    IO.FS.writeFile path (text ++ "\n")
    check #["check",path] 0 "accepted\n" ""
    check #["eval",path] 0 (expected ++ "\n") ""

private def clients : IO Unit := do
  IO.FS.createDirAll ".lake/build/explicit"
  replay "fold-nat" [("foldThree", "3")] "
foldThree : Nat
foldThree = add (Succ Zero) (Succ (Succ Zero))
"
  -- Negation after clearing yields On. The reverse order yields Off.
  replay "choice" [("choice","On"), ("other","Off"), ("passedChoice","On"), ("lateChoice","Off")] "
neg : Endo
neg x = Bit.elim (\\_ -> Bit) On Off x
clear : Endo
clear x = Bit.elim (\\_ -> Bit) Off Off x
choice : Bit
choice = direct Off neg clear Off
other : Bit
other = direct Off neg clear On
passedChoice : Bit
passedChoice = passed Off neg clear Off
lateChoice : Bit
lateChoice = late Off neg clear On
"
  let fork := "((((Fork %0 Bit) %0 Zero) %1 (((Tip %0 Bit) %0 Zero) %1 On)) %1 " ++
    "(((Tip %0 Bit) %0 Zero) %1 Off))"
  replay "mirror" [("reflected", fork)] "
reflected : Tree Bit (Succ Zero)
reflected = mirror Bit (Succ Zero) (Fork Zero (Tip Zero Off) (Tip Zero On))
"
  -- Original positions distinguish the two Off rows. Check the entire
  -- vector so either leaving the input alone or reversing a tie fails.
  let row := "((Sigma %0 Bit) %0 (\\ (%0 x0 : Bit) -> Nat))"
  let cons := fun (n bit pos tail : String) =>
    s!"((((Vec.Cons %0 {row}) %0 {n}) %1 " ++
    s!"((((Pack %0 Bit) %0 (\\ (%0 x0 : Bit) -> Nat)) %1 {bit}) %1 {pos})) %1 {tail})"
  let one := "(Succ %1 Zero)"
  let two := s!"(Succ %1 {one})"
  let ordered := cons two "Off" one (cons one "Off" two (cons "Zero" "On" "Zero" s!"(Vec.Nil %0 {row})"))
  replay "sort" [("sorted", ordered)] "
sorted : Vec (Row Nat) (Succ (Succ (Succ Zero)))
sorted = sortBits Nat (Succ (Succ (Succ Zero)))
  (Vec.Cons (Succ (Succ Zero)) (Pack On Zero)
    (Vec.Cons (Succ Zero) (Pack Off (Succ Zero))
      (singleton (Row Nat) (Pack Off (Succ (Succ Zero))))))
"

-- Compare the actual file and additional calls with independently written
-- constructor results. A bad final command must suppress all prior output.
private def server : IO Unit := do
  let path := "examples/server.linea"
  let pair := "Pack Bit (\\(%0 #1 : Bit) -> Bit) "
  let checked := "admitted Bit\nadmitted Nat\nadmitted Sigma\nadmitted Id\nadmitted Vec\n" ++
    "admitted Decision\nadmitted Reply\nchecked Bits\nchecked pair\nchecked route\n" ++
    "checked exchange\nchecked handle\nchecked success\nchecked cancel\nchecked a\n" ++
    "checked b\nchecked two\nchecked blockA\nchecked blockB\nchecked answerB\n" ++
    "checked answerA\nchecked cancelA\nchecked byCases\n"
  let expected := checked ++ pair ++ "On Off\n" ++
    "Done (Succ Zero) (Succ (Succ Zero)) (Succ Zero) (Refl Nat (Succ Zero)) " ++
    "(Cons Bit (Succ Zero) On (Cons Bit Zero Off (Nil Bit)))\n" ++
    "Done Zero (Succ (Succ Zero)) Zero (Refl Nat Zero) " ++
    "(Cons Bit (Succ Zero) Off (Cons Bit Zero On (Nil Bit)))\n" ++
    "Cancelled Zero (Succ (Succ Zero)) Zero (Refl Nat Zero)\n"
  check #[path] 0 expected "" "surface"
  let src ← IO.FS.readBinFile path
  let .ok s := Linea.Surface.loadBytes src | throw <| IO.userError "server did not check"
  let some explicit := s.definitions.lookup "handle" | throw <| IO.userError "missing handle"
  let some cases := s.definitions.lookup "byCases" | throw <| IO.userError "missing byCases"
  unless explicit.term == cases.term && explicit.type == cases.type do
    throw <| IO.userError "case syntax changed the handler"
  -- Inspect the open body before evaluation. The newest slot holds the
  -- decision, then the erased length and finally the live request ID.
  let .lam .many _ (.lam .zero _ (.lam .one _ body)) := cases.term
    | throw <| IO.userError "unexpected handler binders"
  let pays := fun i n d => Linea.Core.Usage.check s.env.library.signature (n := 3) body
    (fun j => if j.val == 0 then d else if j.val == 1 then n else i)
  unless pays .one .zero .one && !(pays .zero .zero .one) && !(pays .one .zero .zero) do
    throw <| IO.userError "unexpected handler budget"
  -- Also check the hidden-length call against each two-item result,
  -- with no expected type on these run commands.
  let .ok extra := s.client ("#run byCases b (Ready {b} {two} blockB)\n" ++
    "#run byCases a (Ready {a} {two} blockA)\n#run byCases a (Stop {a} {two})").toUTF8
    | throw <| IO.userError "cannot infer the handler length"
  unless extra.results == s.results.drop 1 do
    throw <| IO.userError "inferred two-item replies changed"
  let more := ".lake/build/server.linea"
  IO.FS.writeBinFile more (src ++ ("#run route (pair Off Off)\n#run route (pair On Off)\n" ++
    "#run route (pair On On)\n#run handle a Zero (Ready Nil)\n" ++
    "#run handle a Zero Stop\n" ++
    "#run byCases a (Ready {a} {Zero} Nil)\n#run byCases a (Stop {a} {Zero})\n").toUTF8)
  check #[more] 0 (expected ++ pair ++ "Off Off\n" ++ pair ++ "Off On\n" ++ pair ++ "On On\n" ++
    "Done Zero Zero Zero (Refl Nat Zero) (Nil Bit)\nCancelled Zero Zero Zero (Refl Nat Zero)\n" ++
    "Done Zero Zero Zero (Refl Nat Zero) (Nil Bit)\nCancelled Zero Zero Zero (Refl Nat Zero)\n")
    "" "surface"
  -- Count LF bytes directly to avoid the UInt8 equality instance in splitOn.
  let line := src.data.toList.foldl (fun n b => if b.toNat == 10 then n+1 else n) 1
  IO.FS.writeBinFile more (src ++ "#run byCases a (Ready {b} {two} blockB)\n".toUTF8)
  check #[more] 1 "" (s!"{more}:{line}:17: error[type] expected Decision Zero (Succ (Succ Zero)), " ++
    "found Decision (Succ Zero) (Succ (Succ Zero))\n" ++
    "  | #run byCases a (Ready {b} {two} blockB)\n  |                 ^^^^^\n") "surface"
  IO.FS.writeBinFile more (src ++ "#run byCases a (Ready {a} {two} (Nil {Bit}))\n".toUTF8)
  check #[more] 1 "" (s!"{more}:{line}:34: error[type] expected Vec Bit (Succ (Succ Zero)), " ++
    "found Vec Bit Zero\n  | #run byCases a (Ready {a} {two} (Nil {Bit}))\n" ++
    "  |                                  ^^^\n") "surface"
  IO.FS.writeFile more "next : %1 Nat -> Nat\nnext x = Succ x\n#run next Zero\n"
  check #["--prelude",more] 0 "checked next\nSucc Zero\n" "" "surface"

private def diagnosticPair (bad good : String) (error : String → String) : IO Unit := do
  let path := ".lake/build/diagnostic.linea"
  IO.FS.writeFile path bad
  check #["--prelude",path] 1 "" (error path) "surface"
  IO.FS.writeFile path good
  check #["--prelude",path] 0 "checked f\n" "" "surface"

private def surfaceFailures : IO Unit := do
  let big := ".lake/build/large-level.linea"
  IO.FS.writeFile big "big : Type 1025\nbig = Type 1024\n"
  check #[big] 2 "" (s!"{big}:1:12: inconclusive: universe checking budget exhausted\n" ++
    "  | big : Type 1025\n  |            ^^^^\n") "surface"
  -- A regular file cannot have a child, even on a developer's machine.
  let missing := "examples/exhausted.linea/missing.linea"
  check #["--prelude",missing] 2 "" s!"cannot read {missing}\n" "surface"
  check #[missing] 2 "" s!"cannot read {missing}\n" "surface"
  -- Reuse step through step128, replacing only the final definition.
  let steps ← IO.FS.withFile "examples/exhausted.linea" .read fun file => do
    let mut definitions := ""
    for _ in [:24] do
      definitions := definitions ++ (← file.getLine)
    pure definitions
  let path := ".lake/build/fuel.linea"
  let checked := "checked step\nchecked step2\nchecked step4\nchecked step8\n" ++
    "checked step16\nchecked step32\nchecked step64\nchecked step128\nchecked xs\n"
  -- Expected-type normalization can exhaust before the body reaches Core.
  IO.FS.writeFile path (steps ++ "xs : {%0 n : Nat} -> Vec Nat (step128 Zero)\nxs = Vec.Nil {Nat}")
  check #["--prelude",path] 2 ""
    (s!"{path}:26:6: inconclusive: normalization fuel exhausted\n" ++
     "  | xs = Vec.Nil {Nat}\n  |      ^^^^^^^\n") "surface"
  IO.FS.writeFile path (steps ++ "xs : {%0 n : Nat} -> Vec Nat Zero\nxs = Vec.Nil {Nat}")
  check #["--prelude",path] 0 checked "" "surface"
  for (binders,lhs) in [("{%0 n : Nat}", "xs = "), ("(%0 n : Nat)", "xs n = "),
      ("(%0 n : Nat)", "xs = \\n -> "), ("{%0 n : Nat} -> (%0 m : Nat)", "xs m = ")] do
    let signature := "xs : " ++ binders ++ " -> Id Nat Zero Zero\n"
    let body := lhs ++ "Refl {Nat} {step128 Zero}"
    IO.FS.writeFile path (steps ++ signature ++ body)
    -- All four prefixes are ASCII. String.length pulls in Classical.choice.
    let width := lhs.toUTF8.size
    let indent := String.ofList (List.replicate width ' ')
    check #["--prelude",path] 2 ""
      (s!"{path}:26:{width + 1}: inconclusive: normalization fuel exhausted\n" ++
       s!"  | {body}\n  | {indent}^^^^\n") "surface"
    IO.FS.writeFile path (steps ++ signature ++ lhs ++ "Refl {Nat} {Zero}")
    check #["--prelude",path] 0 checked "" "surface"

private def modules : IO Unit := do
  let file := fun (name : String) => "examples/modules/" ++ name ++ ".linea"
  let generic := #["--modules",file "Reader",file "Store",file "Writer"]
  check generic 0 "" "" "surface"
  let args := generic ++ #[file "Bits",file "Wrapped"]
  check (args.push (file "Main")) 0 "On\nOff\nOn\nOff\n" "" "surface"
  check #["--modules"] 2 "" "usage: surface --modules [--trace] FILE ...\n" "surface"
  let tokens := #["examples/tokens/Main.linea","examples/tokens/Token.linea",
    "examples/tokens/Parser.linea"]
  for paths in [tokens,tokens.reverse] do
    check (#["--modules"] ++ paths) 0 "Succ Zero\nZero\n" "" "surface"
  let bad := ".lake/build/Private.linea"
  IO.FS.writeFile bad "module Main where\n  import Bits as X\n  #run X.flip On\n"
  check (args.push bad) 1 ""
    (bad ++ ":3:8: error[scope] unknown name 'X.flip'\n  |   #run X.flip On\n  |        ^^^^^^\n")
    "surface"

open Linea.Console in
private def nativeConsoleTests : IO Unit := do
  let mut src := ByteArray.empty
  for name in ["examples/resumptions/operations.linea", "examples/resumptions/carrier.linea",
      "Effects.linea", "IO.linea", "examples/resumptions/reverse.linea",
      "examples/resumptions/native.linea"] do
    src := src ++ (← IO.FS.readBinFile name)
  let .ok loaded := load "reverse" src | throw (IO.userError "native console rejected")
  let m := loaded.program
  -- Each row supplies a cancellation boundary, first-write fault, expected
  -- outcome and the interleaved requests and device bytes. A final 255
  -- records exactly one host release.
  let afterA : List UInt8 := [0,65,1,17]
  let afterB := afterA ++ [66,2,18]
  let afterWrite := afterB ++ [66,3,19]
  let cases : List (Option Nat × Bool × Option Outcome × List UInt8) := [
    (none, false, some .success, afterWrite ++ [65]),
    (none, true, some .uncertain, afterB ++ [66]),
    (some 0, false, none, [0]), (some 1, false, none, afterA),
    (some 2, false, none, afterB), (some 3, false, none, afterWrite)]
  for (stop, fault, outcome, trace) in cases do
    IO.FS.withTempFile fun log path => do
      let mark := fun b => do
        log.write (ByteArray.empty.push b)
        log.flush
      let seen := IO.FS.readBinFile path
      let provider : Provider := {
        read := do
          let b := if (← seen).size == 1 then 65 else 66
          mark b
          return .got b
        write := fun b => do
          mark b
          return if fault then .unknown else .ok }
      let control : Request → IO Command := fun req => do
        -- Mark every request, setting bit 4 on a stale command.
        mark (UInt8.ofNat req.number + if req.stale then 16 else 0)
        match req.number, req.operation, req.stale with
        | 0, .reading, false => pure ()
        -- Submit the old read, a stale cancellation, then the old write.
        | 1, .reading, false => return .resume 0
        | 2, .writing 66, false => return .cancel 1
        | 3, .writing 65, false => return .resume 2
        | 1, .reading, true | 2, .writing 66, true | 3, .writing 65, true => pure ()
        | _, _, _ => throw (IO.userError "unexpected request or stale command")
        if stop == some req.number then return .cancel req.number
        return .resume req.number
      let result ← runControlled m provider control (mark 255)
      unless result = outcome ∧ (← seen).data.toList = trace ++ [255] do
        throw (IO.userError "wrong order, replay, retry or missing cleanup")

open Linea.Console in
private def scopedConsoleTests : IO Unit := do
  let path := "examples/rows/console.linea"
  let src ← IO.FS.readBinFile path
  let .ok loaded := load path src | throw (IO.userError "scoped console rejected")
  let m := loaded.program
  -- Request numbers, stale retry (9), device reads (10), writes and host release (255).
  let rows : List (Nat × Nat × Ack × Bool × ScopedResult × List UInt8) := [
    (0, 2, .ok, false, .cancelled .success, [0,9,66,65]),
    (1, 2, .ok, false, .cancelled .success, [0,9,10,1,66,65]),
    (0, 2, .refused, false, .cancelled .writeFailed, [0,9,66,65]),
    (0, 2, .unknown, false, .cancelled .uncertain, [0,9,66,65]),
    (0, 2, .ok, true, .cancelled .uncertain, [0,9,66,65]),
    (0, 1, .unknown, false, .limit .uncertain, [0,9,66]),
    (0, 0, .ok, false, .limit .success, [0,9]),
    (4, 0, .ok, false, .finished .success, [0,9,10,1,88,2,66,3,65])]
  for (stop,limit,ack,fault,expected,trace) in rows do
    IO.FS.withTempFile fun log file => do
      let mark := fun b => do
        log.write (ByteArray.empty.push b)
        log.flush
      let provider : Provider := {
        read := do mark 10; return .got 88
        write := fun b => do
          mark b
          if decide (b = 66) && fault then throw (IO.userError "flush failed")
          return if decide (b = 66) then ack else .ok }
      let control : Request → IO Command := fun req => do
        mark (if req.stale then 9 else req.number.toUInt8)
        if req.number == 0 && !req.stale then return .cancel 99
        return if req.number == stop then .cancel stop else .resume req.number
      let result ← runScoped m provider control limit (mark 255)
      unless result = expected ∧ (← IO.FS.readBinFile file).data.toList = trace ++ [255] do
        throw (IO.userError "wrong scoped result or trace")
  let probe ← IO.FS.readBinFile "examples/rows/cleanup-read.linea"
  let .ok bad := load "cleanup read" probe | throw (IO.userError "bad cleanup probe")
  let never : Provider := ⟨throw (IO.userError "read"), fun _ => throw (IO.userError "write")⟩
  let .deniedRead .success ← runScoped bad.program never (fun _ => pure (.cancel 0)) 3
    | throw (IO.userError "cleanup read was allowed")
  IO.FS.withTempFile fun log file => do
    let release := do
      log.write (ByteArray.empty.push 255)
      log.flush
    let failed ← try
      let _ ← runScoped m never (fun _ => throw (IO.userError "control failed")) 0 release
      pure false
    catch _ => pure true
    unless failed ∧ (← IO.FS.readBinFile file).data.toList = [255] do
      throw (IO.userError "host release missing on control exception")
  let child ← IO.Process.spawn { cmd := "python3", args := #["-I","-B","scripts/test_scoped_console.py"] }
  unless (← child.wait) = 0 do throw (IO.userError "scoped console process tests failed")

private def consoleTests : IO Unit := do
  scopedConsoleTests
  nativeConsoleTests
  let src ← IO.FS.readBinFile "examples/console/copy.linea"
  let .ok p := Linea.Console.load "copy" src | throw (IO.userError "copy rejected")
  let m := p.program
  -- A new provider for each failure point. Compare attempts even if the
  -- outcome is unchanged, including a write accepted before flush failed.
  for (fault, expected, trace) in [
      ("read", "ReadFailed", #["read"]),
      ("refused", "WriteFailed", #["read", "refused"]),
      ("write", "Uncertain", #["read", "write"]),
      ("accepted", "Uncertain", #["read", "write", "accepted"]),
      ("flush", "Uncertain", #["read", "write", "accepted", "flush"]),
      ("none", "Ended", #["read", "write", "accepted", "flush", "read"])] do
    IO.FS.withTempFile fun log path => do
      let seen := IO.FS.readBinFile path
      let mark := fun s => do
        log.putStrLn s
        log.flush
        if fault == s && s != "refused" then throw (IO.userError s)
      let input : IO.FS.Stream := { (← IO.getStdin) with read := fun n => do
        let first := (← seen).size == 0
        mark "read"
        if n ≠ 1 then mark "bad size"
        return if first then ByteArray.empty.push 65 else ByteArray.empty }
      let output : IO.FS.Stream := { (← IO.getStdout) with
        write := fun bs => do
          mark "write"
          if ¬ bs.data.toList = [65] then mark "bad byte"
          mark "accepted"
        flush := mark "flush" }
      let io := Linea.Console.streams input output
      let provider := if fault == "refused" then
        { io with write := fun _ => do mark "refused"; return .refused } else io
      let actual ← Linea.Console.runLive m provider
      let expectedLog := (String.join (trace.toList.map (· ++ "\n"))).toUTF8
      unless actual.label = expected ∧ (← seen).data.toList = expectedLog.data.toList do
        throw (IO.userError s!"{fault}: got {actual.label}, {(← seen).data}")
  let child ← IO.Process.spawn { cmd := "python3", args := #["-I","-B","scripts/test_console.py"] }
  unless (← child.wait) = 0 do throw (IO.userError "console process tests failed")

open Linea.Surface in
private def effectTests : IO Unit := do
  let child ← IO.Process.spawn { cmd := "python3", args := #["-I","-B","scripts/test_effects.py"] }
  unless (← child.wait) = 0 do throw (IO.userError "effect examples failed")
  let rows ← IO.Process.spawn { cmd := "python3", args := #["-I","-B","scripts/test_handlers.py"] }
  unless (← rows.wait) = 0 do throw (IO.userError "handler examples failed")
  let ordered ← IO.Process.spawn { cmd := "python3", args := #["-I","-B","scripts/test_rows.py"] }
  unless (← ordered.wait) = 0 do throw (IO.userError "ordered effect tests failed")
  let control ← IO.Process.spawn { cmd := "python3", args := #["-I","-B","scripts/test_control.py"] }
  unless (← control.wait) = 0 do throw (IO.userError "delimited control tests failed")
  -- The six-request equations need more reduction steps than the CLI allows.
  -- Use the same loader and quantified prelude, changing only the test budget.
  let mut input := ByteArray.empty
  for file in ["examples/effects/signature.linea", "Effects.linea",
      "examples/effects/client.linea", "examples/effects/laws.linea"] do
    input := input ++ (← IO.FS.readBinFile file)
  let .ok prior := Linea.Library.declarations
    | throw (IO.userError "invalid universe prelude")
  match Universes.load input (prior := prior) (fuel := 512) with
  | .error err =>
    (← IO.getStderr).write (err.render "effects" input)
    throw (IO.userError "failed to check effect equations")
  | .ok checked =>
    let names := checked.source.definitions.map Prod.fst
    unless names.contains "exchange" && names.contains "quiet" do
      throw (IO.userError "missing effect equations")

private def codataTests : IO Unit := do
  check #["examples/codata/box.linea"] 0 "checked scheme Box\nadmitted Bit\nadmitted Box\nOn\nOff\n" "" "surface"
  check #["examples/codata/bits.linea"] 0
    ("checked scheme Stream\nadmitted Bit\nadmitted Stream{0}\n" ++
     "checked flip\nchecked bits\nOn\nOff\n") "" "surface"
  check #["examples/codata/console.linea"] 0
    ("checked scheme Step\nchecked scheme Console\nadmitted Bit\nadmitted Step{0}\n" ++
     "admitted State\nadmitted Console\nchecked step\nchecked reply\nStep{0}.Done Console On\n") "" "surface"
  let path := ".lake/build/missing-grade.linea"
  IO.FS.writeFile path "codata Bad : Type where\n  here : Bad -> Bad\n"
  check #[path] 1 ""
    (s!"{path}:2:10: error[syntax] write the receiver as an anonymous domain with %1 or %w\n" ++
     "  |   here : Bad -> Bad\n  |          ^^^\n") "surface"
  IO.FS.writeFile path "codata Bad : Type where\n  here : %1 Bad -> Bad\n"
  check #[path] 0 "checked scheme Bad\nadmitted Bad\n" "" "surface"

def main : IO Unit := do
  codataTests
  let imports ← IO.Process.spawn { cmd := "python3", args := #["-I","-B","scripts/test_imports.py"] }
  unless (← imports.wait) = 0 do throw (IO.userError "module imports failed")
  let libraries ← IO.Process.spawn { cmd := "python3", args := #["-I","-B","scripts/test_library_imports.py"] }
  unless (← libraries.wait) = 0 do throw (IO.userError "imported library clients failed")
  let runner ← IO.Process.spawn { cmd := "python3", args := #["-I","-B","scripts/test_module_console.py"] }
  unless (← runner.wait) = 0 do throw (IO.userError "module console failed")
  let pulls ← IO.Process.spawn { cmd := "python3", args := #["-I","-B","scripts/test_codata.py"] }
  unless (← pulls.wait) = 0 do throw (IO.userError "codata clients failed")
  check #["examples/successor.linea"] 0
    ("checked scheme Pair\nchecked scheme List\nadmitted Unit\nadmitted Bit\n" ++
     "admitted Pair{0}{0}\nadmitted List{1}\nchecked Source\nchecked step\nchecked begin\n" ++
     "checked advance\nchecked finish\nchecked xor\nchecked drain\nchecked observe\n" ++
     "Pair{0}{0}.Mk Bit Bit On Off\nOn\nOff\n") "" "surface"
  modules
  consoleTests
  let packages ← IO.Process.spawn { cmd := "python3", args := #["-I","-B","scripts/test_package.py"] }
  unless (← packages.wait) = 0 do throw (IO.userError "standalone process tests failed")
  effectTests
  surfaceFailures
  diagnosticPair "f : Nat\nf = Succ On" "f : Nat\nf = Succ Zero" fun path =>
    s!"{path}:2:10: error[type] expected Nat, found Bit\n  | f = Succ On\n  |          ^^\n" ++
    s!"{path}:1:5: note signature declared here\n"
  diagnosticPair "f : %1 Nat -> Nat\nf x = Zero" "f : %1 Nat -> Nat\nf x = x" fun path =>
    s!"{path}:2:3: error[usage] linear binder 'x' is unused\n  | f x = Zero\n  |   ^\n" ++
    s!"{path}:1:5: note signature declared here\n"
  diagnosticPair "f = Zero" "f : Nat\nf = Zero" fun path =>
    s!"{path}:1:1: error[syntax] missing signature for 'f' before its equation\n  | f = Zero\n  | ^\n"
  diagnosticPair "f : Nat -> Nat\nf case = Zero" "f : Nat -> Nat\nf x = Zero" fun path =>
    s!"{path}:2:3: error[syntax] reserved word 'case' cannot be an equation parameter\n" ++
    "  | f case = Zero\n  |   ^^^^\n"
  let box := ".lake/build/collision.linea"
  IO.FS.writeFile box "data Box (%0 Box : Type) : Type where"
  check #[box] 1 ""
    (s!"{box}:1:14: error[syntax] parameter 'Box' conflicts with the family name\n" ++
      "  | data Box (%0 Box : Type) : Type where\n  |              ^^^\n" ++
      s!"{box}:1:6: note family declared here\n") "surface"
  IO.FS.writeFile box "data Box (%0 A : Type) : Type where"
  check #[box] 0 "admitted Box\n" "" "surface"
  let typo := ".lake/build/qualified.core"
  IO.FS.writeFile typo "Bit.Oon : Bit"
  check #["check",typo] 1 ""
    s!"{typo}:1:1: error[scope] unknown name 'Bit.Oon'\n  | Bit.Oon : Bit\n  | ^^^^^^^\n"
  IO.FS.writeFile typo "Bit.On : Bit"
  check #["check",typo] 0 "accepted\n" ""
  server
  check #["--prelude","examples/implicit.linea"] 0
    ("checked id\nchecked oneBit\nchecked keep\nZero\nZero\nZero\n" ++
     "List.Cons Bit On (List.Nil Bit)\nVec.Cons Bit Zero On (Vec.Nil Bit)\n") "" "surface"
  check #["--prelude","examples/cases.linea"] 0
    "checked choose\nchecked wrap\nOff\nVec.Cons Bit Zero On (Vec.Nil Bit)\n" "" "surface"
  check #[] 0 "shared: true\nmissing: false\n" ""
  check #["shared"] 0 "accepted\n" ""
  check #["missing"] 1 "rejected\n" ""
  check #["other"] 2 "" "usage: core [shared|missing|check FILE [CHECK]|eval FILE [CHECK [EVAL]]]\n"
  check #["shared", "missing"] 2 "" "usage: core [shared|missing|check FILE [CHECK]|eval FILE [CHECK [EVAL]]]\n"
  check #["check","examples/add.core"] 0 "accepted\n" ""
  check #["eval","examples/add.core"] 0 "3\n" ""
  check #["eval","examples/add.core","128","10"] 2 "" "inconclusive: evaluator fuel exhausted\n"
  check #["eval","examples/add.core","128","11"] 0 "3\n" ""
  check #["eval","examples/add.core","0"] 2 "" "inconclusive: checker fuel exhausted\n"
  let indexed := "examples/computed-index.core"
  check #["check",indexed] 0 "accepted\n" ""
  check #["check",indexed,"128"] 2 "" "inconclusive: checker fuel exhausted\n"
  check #["eval",indexed] 0 "((Refl %0 Nat) %0 Zero)\n" ""
  check #["eval",indexed,"1024"] 0 "((Refl %0 Nat) %0 Zero)\n" ""
  check #["eval",indexed,"1024","128"] 2 "" "inconclusive: evaluator fuel exhausted\n"
  clients
  for path in ["examples/bad-use.core","examples/bad-type.core","examples/missing-branch.core",
      "examples/seed-capture.core","examples/wrong-index.core"] do
    check #["check",path] 1 "" "rejected: expected type or usage check failed\n"
    check #["eval",path] 1 "" "rejected: expected type or usage check failed\n"
  check #["examples/binders.linea"] 0 "checked id\nchecked apply\nchecked example\nchecked direct\n" "" "surface"
  check #[] 2 "" "usage: surface [--prelude] FILE\n" "surface"
  check #["examples/data.linea"] 0
    "admitted Empty\nadmitted Nat\nadmitted Vec\nchecked singleton\n" "" "surface"
  check #["examples/invalid-data.linea"] 1 ""
    ("examples/invalid-data.linea:4:7: error[scope] 'Empty.elim0' requires exactly one fieldless constructor\n" ++
     "  | bad = Empty.elim0\n  |       ^^^^^^^^^^^\n" ++
     "examples/invalid-data.linea:3:7: note signature declared here\n") "surface"
  check #["--prelude","examples/prelude.linea"] 0 "checked twoBits\nchecked oneBit\n" "" "surface"
  check #["--prelude","examples/anonymous.linea"] 0 "checked keep\n" "" "surface"
  check #["--prelude","examples/anonymous-reference.linea"] 1 ""
    ("examples/anonymous-reference.linea:2:11: error[scope] '_' cannot be used as an expression\n" ++
     "  | f = \\_ -> _\n  |           ^\n") "surface"
  check #["--prelude","examples/wrong-index.linea"] 1 ""
    ("examples/wrong-index.linea:2:7: error[type] expected Vec Bit Zero, found Vec Bit (Succ Zero)\n" ++
     "  | bad = singleton Bit Off\n  |       ^^^^^^^^^\n" ++
     "examples/wrong-index.linea:1:7: note signature declared here\n") "surface"
  check #["examples/bad-syntax.linea"] 1 ""
    ("examples/bad-syntax.linea:1:7: error[syntax] a graded domain needs an arrow\n" ++
     "  | bad : %1 Nat\n  |       ^^\n") "surface"
  check #["examples/bad-declaration.linea"] 1 ""
    ("examples/bad-declaration.linea:3:3: error[declaration] duplicate constructor 'Heads'\n" ++
     "  |   Heads : Coin\n  |   ^^^^^\n" ++
     "examples/bad-declaration.linea:2:3: note first declared here\n") "surface"
  check #["--prelude","examples/wrong-argument.linea"] 1 ""
    ("examples/wrong-argument.linea:2:12: error[type] expected Nat, found Bit\n" ++
     "  | bad = Succ On\n  |            ^^\n" ++
     "examples/wrong-argument.linea:1:7: note signature declared here\n") "surface"
  check #["--prelude","examples/capture.linea"] 1 ""
    ("examples/capture.linea:2:14: error[usage] a reusable argument cannot capture linear binder 'x'\n" ++
     "  | bad x = MkUr x\n  |              ^\n" ++
     "examples/capture.linea:2:5: note bound here\n") "surface"
  check #["--prelude"] 2 "" "usage: surface [--prelude] FILE\n" "surface"
  check #["--check-prelude"] 0
    ("admitted Empty\nadmitted Unit\nadmitted Bit\nadmitted Nat\nadmitted Sigma\nadmitted Id\n" ++
     "admitted Ur\nadmitted List\nadmitted Vec\nadmitted Fin\nadmitted Tree\nadmitted Pair\n" ++
     "checked identity\nchecked fold\nchecked singleton\nchecked one\n" ++
     "checked pair\nchecked mkPair\nchecked dup\n" ++
     "checked foldNat\n") "" "surface"
  check #["--prelude","examples/fold-nat.linea"] 0 "checked add\n" "" "surface"
  -- The exercise promises the location and rejection, independently
  -- of how inference explains the conflict.
  let attempt := ".lake/build/attempt.linea"
  let src := "add : %1 Nat -> %1 Nat -> Nat\nadd x y = foldNat Nat x (\\_ acc -> Succ acc) y\n\n" ++
    "rightZero : (%0 x : Nat) -> Id Nat (add Zero x) x\nrightZero x = Refl\n"
  IO.FS.writeFile attempt src
  let .error (.invalid d) := Linea.Library.check src | throw (IO.userError "expected failed proof")
  unless decide (d.category = .typing ∧ d.site = ⟨5,15,4⟩) do
    throw (IO.userError "expected a type error at Refl")
  check #["--prelude",attempt] 1 ""
    (s!"{attempt}:5:15: error[type] {d.message}\n  | rightZero x = Refl\n  |               ^^^^\n" ++
      s!"{attempt}:4:13: note signature declared here\n") "surface"
  check #["--prelude","examples/proofs.linea"] 0
    "checked add\nchecked rightZero\nchecked flip\nchecked flipTwice\nchecked succEq\nchecked leftZero\n" "" "surface"
  check #["--prelude","examples/choice.linea"] 0
    ("checked Endo\nchecked Order\nchecked direct\nchecked passed\nchecked late\nchecked same\n") "" "surface"
  check #["--prelude","examples/bare-selector.linea"] 1 ""
    ("examples/bare-selector.linea:3:5: error[usage] incomplete shared eliminator or invalid usage\n" ++
     "  | bad x f g b =\n  |     ^\n" ++
     "examples/bare-selector.linea:2:7: note signature declared here\n") "surface"
  check #["--prelude","examples/mirror.linea"] 0
    ("checked mirror\nchecked forkEq\nchecked twice\nchecked involution\nchecked checkedMirror\n") "" "surface"
  check #["--prelude","examples/sort.linea"] 0
    ("checked insert\nchecked sort\nchecked Row\nchecked Exchange\nchecked byBit\n" ++
     "checked sortBits\nchecked Bins\nchecked bins\nchecked Report\nchecked scan\n") "" "surface"
  check #["--prelude","examples/exhausted.linea"] 2 ""
    ("examples/exhausted.linea:26:6: inconclusive: normalization fuel exhausted\n" ++
     "  | xs = Vec.Nil {Nat}\n  |      ^^^^^^^\n") "surface"
