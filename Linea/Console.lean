import Linea.Console.Load
import Linea.Surface.Effects
import Linea.Prelude
import Linea.Modules.Discovery

/-! Console entry checking and the two providers. Only the controlled
loop calls the live provider. No standard streams enter the checker. -/
namespace Linea.Console

structure Failure where
  code : UInt32
  diagnostic : ByteArray

private def render (path : String) (src : ByteArray) (e : Surface.Error) : Failure :=
  ⟨match e with | .invalid _ => 1 | .exhausted _ | .levelLimit _ => 2, e.render path src⟩

-- Give the embedded file a separate line range while elaborating both
-- inputs together. A client may demand new motives on prefix declarations.
private def relocate (offset : Nat) (decl : Surface.Universes.Decl) :=
  let move := fun (t : Surface.Token) => {t with site := {t.site with line := t.site.line + offset}}
  -- The console owns the zero-level aliases for Step and Id, just as the
  -- standard prelude does for its polymorphic families.
  {decl with prelude := !decl.vars.isEmpty, name := move decl.name, rows := decl.rows.map (List.map move)}

private def diagnostic (path : String) (src : ByteArray) (offset : Nat) (e : Surface.Error) :
    Failure :=
  let localSite := fun (s : Surface.Span) => {s with line := s.line - offset}
  let site := match e with | .invalid d => d.site | .exhausted s | .levelLimit s => s
  if site.line ≤ offset then render path src e else
    render "Console.linea" declarations.toUTF8 (match e with
      | .exhausted s => .exhausted (localSite s)
      | .levelLimit s => .levelLimit (localSite s)
      | .invalid d => .invalid {d with
          site := localSite d.site
          note := d.note.map fun (s,msg) => (localSite s,msg)})

private def consoleRows : String := include_str "../ConsoleRows.linea"

local instance : BEq String := ⟨fun a b => decide (a = b)⟩

open Surface Surface.Universes in
private def ordered (prior : List Decl) (client : List Effects.Block) :
    Except Surface.Error (Source × Nat × Nat) := do
  let standard ← Prelude.declarations.mapError Modules.Issue.error
  let mut shared := prior.take 7
  for d in standard do
    if d.kind = .family && d.name.text != "Bit" then
      shared := shared ++ [{d with id := shared.length}]
  let lib ← (UniverseSyntax.blocks consoleRows.toUTF8).mapError Error.invalid
  let separate := fun (bs : List Effects.Block) =>
    bs.span fun b => b.head?.bind List.head? |>.any fun t =>
      ["data","effect","codata"].contains t.text
  let (types,code) := separate lib
  let (families,defs) := separate client
  let rows ← Effects.expand (types ++ families ++ code ++ defs) true
  let ds ← declarationsOfBlocks rows shared
  let some step := ds.find? (·.name.text == "Step") | throw (failure .scope default "missing Step")
  let some dec := ds.find? (·.name.text == "Decision") | throw (failure .scope default "missing Decision")
  let ds := ds.map fun d => if d.id == step.id then {d with prelude := true} else d
  return ((← checkDecls ds 512).source,step.id,dec.id)

def load (path : String) (src : ByteArray) : Except Failure Loaded := do
  let prior ← (Surface.Universes.declarations declarations.toUTF8).mapError
    (render "Console.linea" declarations.toUTF8)
  let blocks ← (Surface.UniverseSyntax.blocks src).mapError fun d => render path src (.invalid d)
  if let [[⟨"using",_⟩,⟨"ConsoleEffects",_⟩]] :: client := blocks then
    let (source,ids) ← (ordered prior client).mapError (render path src)
    return ← (entry source (some ids)).mapError fun msg => ⟨1, s!"{path}: {msg}\n".toUTF8⟩
  let offset := src.size + 1
  let ds ← (Surface.Universes.declarationsOfBlocks blocks (prior.map (relocate offset))).mapError
    (diagnostic path src offset)
  let file ← (Surface.Universes.checkDecls ds).mapError
    (diagnostic path src offset)
  (entry file.source).mapError fun msg => ⟨1, s!"{path}: {msg}\n".toUTF8⟩

/-- Choose the protocol before loading a module. This function has
no streams and grants no access to a provider. -/
def loadModules (inputs : List Modules.Input) (cancellable : Bool) : Except Failure Loaded := do
  let owner := if cancellable then "Std.ConsoleRows" else "Std.Plain"
  let fields : List Modules.FamilySelection :=
    [⟨"Prelude.Foundation","Bit",[]⟩] ++
    ["Duo","Nibble","Byte","Answer","Ack","Outcome"].map (fun x => ⟨"Std.Console",x,[]⟩) ++
    [⟨owner,"Step",[0]⟩] ++ (if cancellable then [⟨"Std.Scoped","Decision",[]⟩] else [])
  let (source,origins) ← (Modules.transition inputs owner fields).mapError fun issue =>
    render issue.input.path issue.input.bytes issue.error
  (entry source (if cancellable then some (7,8) else none) origins).mapError fun msg =>
    ⟨1,(msg ++ "\n").toUTF8⟩

structure Provider where
  read : IO Answer
  write : UInt8 → IO Ack

def streams (input output : IO.FS.Stream) : Provider where
  read := do
    try
      let bytes ← input.read 1
      if h : 0 < bytes.size then return .got bytes[0] else return .eof
    catch _ => return .failed
  write b := do
    try
      output.write (ByteArray.empty.push b)
      output.flush
      return .ok
    catch _ => return .unknown

variable {d : Nat} {ds : Core.Library d}

/-- A request number is local to this run. The controller sees a description
of the operation, never the checked callback or a reusable action. -/
structure Request where
  number : Nat
  operation : Endpoint
  stale : Bool

/-- The host can decline a pending request. Neither command exposes the
callback, and both must name the request in the current run. -/
inductive Command where
  | resume (number : Nat)
  | cancel (number : Nat)

private partial def authorize (control : Request → IO Command) (req : Request) : IO Bool := do
  match ← control req with
  | .resume n => if n == req.number then return true
  | .cancel n => if n == req.number then return false
  authorize control {req with stale := true}

inductive ScopedResult where
  | finished (result : Outcome)
  | cancelled (result : Outcome)
  | limit (status : Outcome)
  | deniedRead (status : Outcome)
  deriving DecidableEq, Repr

private def worst : Outcome → Outcome → Outcome
  | .uncertain, _ | _, .uncertain => .uncertain
  | .writeFailed, _ | _, .writeFailed => .writeFailed
  | _, o => o

private def attempt (io : Provider) (b : UInt8) : IO Ack := do
  try io.write b catch _ => return .unknown

private def receive (io : Provider) : IO Answer := do
  try io.read catch _ => return .failed

-- No controller or input action is consulted during cleanup. Charge a
-- request even if the write throws. Always deliver that acknowledgement.
private def cleanup (m : Program ds) (io : Provider) (s : m.Cursor)
    (status : Outcome) (remaining : Nat) : IO ScopedResult := do
  let some r := m.observe s | throw (IO.userError "invalid checked stop")
  match r with
  | .done o => return .cancelled (worst status o)
  | .read _ => return .deniedRead status
  | .write b _ =>
    let n+1 := remaining | return .limit status
    let ack ← attempt io b
    let some t := supplyReply m.port r (.write b ack) | throw (IO.userError "invalid cleanup reply")
    let some next := m.next t | throw (IO.userError "invalid cleanup successor")
    let result := match ack with
      | .ok => Outcome.success
      | .refused => .writeFailed
      | .unknown => .uncertain
    cleanup m io next (worst status result) n

private def stopWait (m : Program ds) (io : Provider) (s : m.Cursor) (r : Stop d)
    (h : m.observe s = some r) (limit : Option Nat) : IO ScopedResult := do
  let some n := limit | return .cancelled .success
  let some t := m.decline s r h | throw (IO.userError "no cancellation reply")
  let some next := m.next t.val | throw (IO.userError "invalid cancellation successor")
  cleanup m io next .success n

private partial def loop (m : Program ds) (io : Provider) (control : Request → IO Command)
    (s : m.Cursor) (number : Nat) (limit : Option Nat) : IO ScopedResult := do
  match obs : m.observe s with
  | none => throw (IO.userError "invalid checked stop")
  | some r =>
    let e ← match r with
      | .done o => return .finished o
      | .read _ =>
        unless ← authorize control ⟨number, .reading, false⟩ do
          return ← stopWait m io s r obs limit
        pure (Event.read (← if limit.isSome then receive io else io.read))
      | .write b _ =>
        unless ← authorize control ⟨number, .writing b, false⟩ do
          return ← stopWait m io s r obs limit
        pure (Event.write b (← if limit.isSome then attempt io b else io.write b))
    let some t := supplyReply m.port r e | throw (IO.userError "mismatched provider reply")
    let some next := m.next t | throw (IO.userError "invalid successor")
    loop m io control next (number + 1) limit

/-- Deliver cancellation once. The limit bounds subsequent write attempts,
including failures. It does not bound the duration of any one action. -/
def runScoped (m : Program ds) (io : Provider) (control : Request → IO Command)
    (limit : Nat) (release : IO Unit := pure ()) : IO ScopedResult := do
  try
    unless m.port.answer.cancel.isSome && m.port.ack.cancel.isSome do
      throw (IO.userError "expected using ConsoleEffects")
    loop m io control m.first 0 (some limit)
  finally
    release

/-- A host can register cleanup for the duration of this run. The default
borrows streams. It never closes a caller's stdin or stdout. -/
def runControlled (m : Program ds) (io : Provider) (control : Request → IO Command)
    (release : IO Unit := pure ()) : IO (Option Outcome) := do
  try
    if m.port.answer.cancel.isSome || m.port.ack.cancel.isSome then
      throw (IO.userError "use runScoped with a cleanup limit")
    match ← loop m io control m.first 0 none with
    | .finished o => return some o
    | _ => return none
  finally
    release

def runLive (m : Program ds) (io : Provider) : IO Outcome := do
  let limit := if m.port.answer.cancel.isSome then some 0 else none
  let .finished outcome ← loop m io (fun req => pure (.resume req.number)) m.first 0 limit
    | throw (IO.userError "unexpected cancellation")
  return outcome

private def ascii (s : String) := s.toUTF8.data.toList.map fun b => Char.ofNat b.toNat

private def hexByte (s : String) : Option UInt8 := do
  let [a,b] := ascii s | none
  let digit := fun (c : Char) =>
    ((ascii "0123456789abcdef").findIdx? fun d => decide (d = c.toLower))
  return UInt8.ofNat ((← digit a) * 16 + (← digit b))

def parseEvent (s : String) : Option Event := do
  match ((ascii s).splitOn ':').map String.ofList with
  | ["read","end"] => return .read .eof
  | ["read","failed"] => return .read .failed
  | ["read",b] => return .read (.got (← hexByte b))
  | ["write",b,r] =>
    let ack ← match r with
      | "ok" => some Ack.ok
      | "refused" => some .refused
      | "unknown" => some .unknown
      | _ => none
    return .write (← hexByte b) ack
  | _ => none

def Outcome.label : Outcome → String
  | .success => "Success"
  | .ended => "Ended"
  | .readFailed => "ReadFailed"
  | .writeFailed => "WriteFailed"
  | .uncertain => "Uncertain"

end Linea.Console
