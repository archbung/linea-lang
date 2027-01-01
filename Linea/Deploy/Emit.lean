import Linea.Deploy.Runtime

/-! Render a typed Lean constant. Names, strings, paths and source text
never enter the generated code. The verifier compares the elaborated
constant with the checked input without using this printer. -/
namespace Linea.Deploy.Emit
open Core

private def grade : Grade → String
  | .zero => ".zero"
  | .one => ".one"
  | .many => ".many"

-- An out-of-range literal must fail elaboration instead of wrapping.
private def slot (i : Fin d) := s!"⟨{i.val}, by decide⟩"

private def term : {n : Nat} → Term n → String
  | _, .var i => s!"(.var {slot i})"
  | _, .univ n => s!"(.univ {n})"
  | _, .pi q a b => s!"(.pi {grade q} {term a} {term b})"
  | _, .lam q a b => s!"(.lam {grade q} {term a} {term b})"
  | _, .app q a b => s!"(.app {grade q} {term a} {term b})"

private def params : {k : Nat} → Parameters d k → String
  | _, .nil => ".nil"
  | _, .snoc p t => s!"(.snoc {params p} {term t})"

private def index : {b : Bool} → Index d b k → String
  | _, .none => ".none"
  | _, .atTerm t => s!"(.atTerm {term t})"

private def fields : {k : Nat} → Fields d b k → String
  | _, .result i => s!"(.result {index i})"
  | _, .field q t more => s!"(.field {grade q} {term t} {fields more})"
  | _, .child q i more => s!"(.child {grade q} {index i} {fields more})"

private def key (x : Key d) := s!"⟨{x.name}, {slot x.level}⟩"

private def option (showValue : α → String) (v : Option α) :=
  match v with
  | none => "none"
  | some a => "(some " ++ showValue a ++ ")"

private def mode (m : ElimMode) := s!"⟨{grade m.grade}, {option toString m.result}⟩"

private def list (render : α → String) (xs : List α) :=
  "[" ++ String.intercalate ",\n    " (xs.map render) ++ "]"

private def family (f : Family d) : String :=
  let ctors := list (fun c : f.Ctor => s!"⟨{key c.key}, {fields c.fields}⟩") f.ctors
  let extra := list (fun p : Key d × ElimMode => s!"({key p.1}, {mode p.2})") f.additional
  s!"⟨{key f.key}, {f.arity}, {params f.params}, {option term f.index}, " ++
    s!"{f.universeLevel}, {ctors}, {key f.elim}, {mode f.primary}, {extra}⟩"

private def instanceId (i : Mixed.InstanceId) :=
  s!"⟨{i.origin}, {list toString i.levels}⟩"

-- Keep the formal positions, even if the instantiated levels coincide.
private def result : {k : Nat} → Mixed.Result d b k → String
  | _, .fixed t => s!"(.fixed {term t})"
  | _, .direct i => s!"(.direct {index i})"
  | _, .request q a r => s!"(.request {grade q} {term a} {result r})"
  | _, .layer l =>
    s!"(.layer ⟨{instanceId l.target}, {l.levelSlot}, {l.carrier}, " ++
      s!"{list term l.args}, {option term l.selector}⟩)"

private def method (m : Mixed.Method d b k) :=
  s!"⟨{key m.key}, {grade m.grade}, {result m.result}⟩"

private def block : Mixed.Block d → String
  | .data i => s!"(.data ⟨{instanceId i.id}, {family i.family}⟩)"
  | .codata r =>
    let intros := list (fun i : Mixed.Intro d => s!"⟨{key i.key}, {i.level}⟩") r.intros
    s!"(.codata ⟨{instanceId r.id}, {key r.key}, {r.arity}, {params r.params}, " ++
      s!"{option term r.index}, {r.level}, {list method r.methods}, {key r.roll}, {intros}⟩)"

private def entry : Entry d → String
  | .bits a b => s!"(.bits {slot a} {slot b})"
  | .lookup t =>
    let tags := [t.zero,t.succ,t.off,t.on,t.empty,t.bound,t.missing,t.uses]
    "(.lookup ⟨" ++ String.intercalate ", " (tags.map slot) ++ "⟩)"
  | .nat a b => s!"(.nat {slot a} {slot b})"

def image (v : Image d) : String :=
  "import Linea.Deploy.Runtime\n\n" ++
  s!"def payload : Linea.Deploy.Image {d} :=\n" ++
  s!"  ⟨{list block v.table},\n   {entry v.entry},\n   {term v.code}⟩"

end Linea.Deploy.Emit
