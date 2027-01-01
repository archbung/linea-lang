import Linea.Surface.Parser
import Linea.Core

/-! Explain negative decisions only. The accepted term, the judgment
and the fuel outcome still come exclusively from Checker.tryCheck. -/
namespace Linea.Surface
open Core

variable {d n : Nat}

private def mark : Grade → String
  | .zero => "%0"
  | .one => "%1"
  | .many => "%w"

def globalName (ds : Library d) (names : List (String × Nat)) (i : Fin d) : String :=
  let name := (ds.entries[i.val]?.map fun p => p.1.name).getD i.val
  ((names.find? fun p => p.2 == name).map Prod.fst).getD s!"#{i.val}"

-- Number shadowed locals from the outside to keep them distinct from
-- one another and from global constants with the same spelling.
private def localName (global : Fin d → String) (names : List String) (i : Fin n) : String := Id.run do
  let some x := names[i.val]? | return s!"#{n-i.val}"
  return if (names.filter fun y => decide (y = x)).length > 1 ||
      (List.finRange d).any fun j => decide (global j = x) then
    s!"{x}#{n-i.val}"
  else x

def showTerm (global : Fin d → String) {n : Nat} (names : List String)
    (t : Term (d+n)) (nested := false) : String :=
  let wrap := fun (s : String) => if nested then "(" ++ s ++ ")" else s
  match t with
  | .var i => Slot.split (localName global names) global i
  | .univ 0 => "Type"
  | .univ i => s!"Type {i}"
  | .app _ f x =>
    wrap (showTerm global names f false ++ " " ++ showTerm global names x true)
  | .pi q a b =>
    let x := s!"#{n+1}"
    wrap (s!"({mark q} {x} : {showTerm global names a false}) -> " ++
      showTerm global (n := n+1) (x :: names) b false)
  | .lam q a b =>
    let x := s!"#{n+1}"
    wrap (s!"\\({mark q} {x} : {showTerm global names a false}) -> " ++
      showTerm global (n := n+1) (x :: names) b false)
termination_by sizeOf t
decreasing_by all_goals simp_all <;> omega

private def mismatch (global : Fin d → String) {n : Nat} (names : List String)
    (src : Expr) (expected actual : Term (d+n)) : Diagnostic :=
  match src,expected,actual with
  | .lam x _ _ b, .pi q a r, .pi s c t =>
    if q == s && a == c then mismatch global (n := n+1) (x.text :: names) b r t
    else ⟨.typing,x.site,s!"expected {showTerm global names expected}, found {showTerm global names actual}",none⟩
  | _,_,_ => ⟨.typing,src.site,
      s!"expected {showTerm global names expected}, found {showTerm global names actual}",none⟩
termination_by structural src

-- Follow the failing premise into the original expression. Opening a
-- binder needs the same sorted domain evidence as ordinary inference.
private def typeProblem (ds : Library d) (ok : ds.load = true)
    (m : Checker.Method ds Option) (global : Fin d → String)
    {n : Nat} {l : Locals d n} (v : Checker.Valid ds l) (names : List String)
    (src : Expr) (t : Term (d+n)) : Option Diagnostic := do
  match src,t with
  | .caseHead scrut _, .app _ fn motive =>
    let .ok (.pi _ (.pi _ _ (.univ level)) _) _ _ ← Checker.infer m ok v fn | none
    let .ok (.pi _ _ (.univ actual)) _ _ ← Checker.infer m ok v motive | none
    guard (level < actual)
    return ⟨.typing,scrut.site,
      s!"case expects a result type in Type {level}, found one in Type {actual}",none⟩
  | .app f x, .app _ fn arg =>
    match ← Checker.infer m ok v fn with
    | .no _ => typeProblem ds ok m global v names f fn
    | .ok (.pi _ domain _) _ _ =>
      match ← Checker.infer m ok v arg with
      | .no _ => typeProblem ds ok m global v names x arg
      | .ok actual _ _ =>
        guard (domain != actual)
        return mismatch global names x domain actual
    | _ => return ⟨.typing,f.site,"expected a function in application",none⟩
  | .lam x _ annotation body, .lam _ domain b =>
    match Checker.sorted ok v (← Checker.infer m ok v domain) with
    | .no _ => match annotation with
      | none => none
      | some a => typeProblem ds ok m global v names a domain
    | .ok _ ha =>
      typeProblem ds ok m global (l := l.push domain) ⟨v,_,ha⟩ (x.text :: names) body b
  | .pi _ x _ a body _, .pi _ domain b =>
    match Checker.sorted ok v (← Checker.infer m ok v domain) with
    | .no _ => typeProblem ds ok m global v names a domain
    | .ok _ ha =>
      typeProblem ds ok m global (l := l.push domain) ⟨v,_,ha⟩ (x.getD "_" :: names) body b
  | _,_ => none
termination_by structural src

-- The scanner has already determined the demand. Use its application
-- states to distinguish sequential uses from sharing and scaling.
private def cause (s : Signature d) {n : Nat} (x : Token) (q : Grade)
    (slot : Fin (d+n)) (src : Expr) (t : Term (d+n)) : Diagnostic :=
  let report := fun site msg => Diagnostic.mk .usage site msg (some (x.site,"bound here"))
  let live := fun (v : Term (d+n)) =>
    ((Usage.scan s v).out.infer).any fun u => u slot != .zero
  match src,t with
  | .lam _ _ _ b, .lam _ _ body => cause s (n := n+1) x q slot.succ b body
  | .app f a, .app r fn arg =>
    match Usage.scan s fn with
    | .collecting _ arms =>
      -- A single arm may already exceed the allowance. Explain that
      -- before blaming a disagreement introduced by the join.
      if ((Usage.scan s arg).out.infer).any (fun u => !(decide (u slot ≤ q)) && u slot != .zero)
        then cause s x q slot a arg
      else if arms.infer.any (fun u => !(decide (u slot ≤ q)) && u slot != .zero)
        then cause s x q slot f fn
      else report src.site s!"use linear binder '{x.text}' exactly once in each alternative"
    | _ =>
      if r == .zero || !live arg then cause s x q slot f fn
      else if q == .zero then cause s x q slot a arg
      else if r == .many then
        report a.site s!"a reusable argument cannot capture linear binder '{x.text}'"
      else if live fn then report a.site s!"both subterms spend linear binder '{x.text}'"
      else cause s x q slot a arg
  | _,_ => report src.site (if q == .zero then s!"erased binder '{x.text}' is used at runtime"
    else s!"use linear binder '{x.text}' exactly once")
termination_by structural src

def usageProblem (s : Signature d) {n : Nat} (src : Expr) (t : Term (d+n)) :
    Option Diagnostic := do
  match src,t with
  | .lam x _ _ body, .lam q _ b =>
    match (Usage.scan s (n := n+1) b).out.infer with
    | none => usageProblem s (n := n+1) body b
    | some u =>
      guard (!(decide (u 0 ≤ q)))
      if u 0 == .zero then
        return ⟨.usage,x.site,s!"linear binder '{x.text}' is unused",none⟩
      return cause s (n := n+1) x q 0 body b
  | .app f a, .app q fn arg =>
    if q != .zero then
      if let some e := usageProblem s a arg then return e
    usageProblem s f fn
  | _,_ => none
termination_by structural src

/-- Recover the failed phase and a local explanation without changing the
decision. If replay cannot localize it, keep a conservative diagnostic. -/
def explain (ds : Library d) (names : List (String × Nat)) (fuel : Nat)
    (src : Expr) (sig : Option Expr) (t a : Term d) : Diagnostic := Id.run do
  let note := sig.map fun e => (e.site,"signature declared here")
  let generic := Diagnostic.mk .typing src.site "Core rejected this type" note
  if admitted : ds.admit = true then
    let ok := Library.loaded admitted
    let global := globalName ds names
    let m : Checker.Method ds Option := fun term _ _ => Checker.search ds term fuel
    let v : Checker.Valid ds .empty := trivial
    let some ty := Checker.infer m ok v a | return generic
    let .ok _ _ := Checker.sorted ok v ty
      | match sig with
        | some written =>
          return (typeProblem ds ok m global v [] written a).getD
            ⟨.typing,written.site,"invalid signature",none⟩
        -- A dependent result may repeat an ill-typed input at a different
        -- position. Only the application spine aligns with the run request.
        | none => return (typeProblem ds ok m global v [] src t).getD generic
    let some answer := Checker.infer m ok v t | return generic
    let .ok actual _ _ := answer
      | return (typeProblem ds ok m global v [] src t).getD generic
    let some expected := Checker.search ds (n := 0) a fuel | return generic
    if actual != expected.val then
      return {mismatch global (n := 0) [] src expected.val actual with note}
    let issue := (usageProblem ds.signature (n := 0) src t).getD
      ⟨.usage,src.site,"incomplete shared eliminator or invalid usage",none⟩
    return {issue with note := issue.note <|> note}
  return ⟨.declaration,src.site,"invalid declaration table",none⟩

end Linea.Surface
