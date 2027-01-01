import CoreTests.Prelude
import Linea.Explicit

/-! Open constructor equations. Each method application is specified
independently of dispatch. Check both endpoints at the same type and
budget and compare the exact root step. -/
namespace Tests.Prelude
open Linea.Core Grade
abbrev Ctx (n : Nat) := Locals width n
abbrev Hit := Fin width × Fin width
local infixl:70 " ·₀ " => Term.app Grade.zero
local infixl:70 " ·₁ " => Term.app Grade.one
local infixl:70 " ·ω " => Term.app Grade.many

private def telescope (i : String) : (k : Nat) → Option (Ctx k × T k)
  | 0 => do return (.empty,families.types (← level i).rev)
  | k+1 => do
    let (l,.pi _ a b) ← telescope i k | none
    return (.push l a,b)

private def plan {n} : T n → Certificate.Plan width n
  | .var _ | .univ _ => .atom
  | .app _ f x => .app (plan f) (plan x)
  | .lam _ a b => .lam (plan a) (plan b)
  | .pi _ a b => .pi (plan a) (plan b)

private def outline : {n : Nat} → Ctx n → Certificate.Outline width n
  | _, .empty => .empty
  | _, .push l a => .push (outline l) (plan a)

-- The text interface takes closed requests. Abstract each local with
-- its actual allowance, newest first, on both sides of the equation.
private def close : {n : Nat} → Ctx n → List Grade → T n → T n → T n →
    Option (Linea.Explicit.Request width × T 0)
  | _, .empty, [], x, y, a => some (⟨x,a⟩,y)
  | _, .push l b, q :: qs, x, y, a =>
    close l qs (.lam q b x) (.lam q b y) (.pi q b a)
  | _, _, _, _, _, _ => none

private def replay (l : Ctx n) (qs : List Grade) (x y a : T n) : Bool := Id.run do
  let some (r,normal) := close l qs x y a | return false
  let text := Linea.Explicit.printRequest env r
  let .ok parsed := Linea.Explicit.parse env text.toUTF8 | return false
  let report ← Linea.Explicit.run env parsed none (.eval none) (pure ())
  return parsed.term == r.term && parsed.expected == r.expected &&
    decide (report = .normal (Linea.Explicit.render env (n := 0) normal) none)

private def equation (l : Ctx n) (qs : List Grade) (x y a : T n) : Option Hit := do
  let u : Budget n := fun i => qs[i.val]?.getD .zero
  let ds := families
  let verify := fun t => Certificate.verify ds l t a u (outline l) (plan t)
  let .app _ f v := x | none
  let (e,_) ← Dispatch.view f []
  let (c,_) ← Dispatch.view v []
  guard (qs.length == n && Mixed.step ds.program x == some y && verify x && verify y)
  guard (replay l qs x y a)
  return (e,c)

private def head (x : String) (q : Grade) : String :=
  x ++ match q with | .one => ".elim" | .many => ".elimW" | .zero => ".elim0"

private def child (q : Grade) := if q == .many then many else zero

-- Empty has no constructor equations. Its two eliminators stay neutral
-- under their binders, including the unknown scrutinee.
private def emptyEliminator (q : Grade) : Bool := Id.run do
  let e := head "Empty" q
  let some (l,a) := telescope e 2 | return false
  let x : T 2 := .app q (g e ·₀ .var 1) (.var 0)
  return replay l [q,zero] x x a

#guard emptyEliminator one && emptyEliminator many

private def fieldless (q : Grade) : Option (List Hit) := do
  let e := head "Unit" q
  let (l,_) ← telescope e 2
  let u ← equation l [one,zero] (.app q (g e ·₀ .var 1 ·₁ .var 0) (g "Unit.Star"))
    (.var 0) (.var 1 ·₀ g "Unit.Star")
  let j := head "Id" q
  let (l,_) ← telescope j 4
  let p : T 4 := g "Id.Refl" ·₀ .var 3 ·₀ .var 2
  let v ← equation l [one,zero,zero,zero]
    (.app q (g j ·₀ .var 3 ·₀ .var 2 ·₀ .var 1 ·₁ .var 0 ·₀ .var 2) p)
    (.var 0) (.var 1 ·₀ .var 2 ·₀ p)
  return [u,v]

private def products (q : Grade) : Option (List Hit) := do
  let e := head "Sigma" q
  let (l,_) ← telescope e 4
  let ctx := (l.push (.var 3)).push (.var 3 ·₀ .var 0)
  let v : T 6 := g "Sigma.Pack" ·₀ .var 5 ·₀ .var 4 ·₁ .var 1 ·₁ .var 0
  let split ← equation ctx [q,q,one,zero,zero,zero]
    (.app q (g e ·₀ .var 5 ·₀ .var 4 ·₀ .var 3 ·₁ .var 2) v)
    (.app q (.app q (.var 2) (.var 1)) (.var 0)) (.var 3 ·₀ v)
  let e := head "Pair" q
  let (l,_) ← telescope e 4
  let ctx := (l.push (.var 3)).push (.var 3)
  let v : T 6 := g "Pair.Mk" ·₀ .var 5 ·₀ .var 4 ·₁ .var 1 ·₁ .var 0
  let pair ← equation ctx [q,q,one,zero,zero,zero]
    (.app q (g e ·₀ .var 5 ·₀ .var 4 ·₀ .var 3 ·₁ .var 2) v)
    (.app q (.app q (.var 2) (.var 1)) (.var 0)) (.var 3 ·₀ v)
  let i := head "Ur" q
  let (l,_) ← telescope i 3
  let p : T 4 := g "Ur.MkUr" ·₀ .var 3 ·ω .var 0
  let h ← equation (l.push (.var 2)) [many,one,zero,zero]
    (.app q (g i ·₀ .var 3 ·₀ .var 2 ·₁ .var 1) p) (.var 1 ·ω .var 0) (.var 2 ·₀ p)
  return [split,pair,h]

private def bitsAndNats (q : Grade) : Option (List Hit) := do
  let i := head "Bit" q
  let (l,_) ← telescope i 3
  let op : T 3 := g i ·₀ .var 2 ·₁ .var 1 ·₁ .var 0
  let off ← equation l [many,many,zero] (.app q op (g "Bit.Off")) (.var 1) (.var 2 ·₀ g "Bit.Off")
  let on ← equation l [many,many,zero] (.app q op (g "Bit.On")) (.var 0) (.var 2 ·₀ g "Bit.On")
  let j := head "Nat" q
  let (l,_) ← telescope j 3
  let op : T 3 := g j ·₀ .var 2 ·ω .var 1 ·ω .var 0
  let z ← equation l [many,many,zero] (.app q op (g "Nat.Zero")) (.var 1) (.var 2 ·₀ g "Nat.Zero")
  let s : T 4 := g "Nat.Succ" ·₁ .var 0
  let succ ← equation (l.push (g "Nat")) [q,many,many,zero] (.app q op.weaken s)
    (.app q (.app (child q) (.var 1) (.var 0)) (.app q op.weaken (.var 0))) (.var 3 ·₀ s)
  return [off,on,z,succ]

private def lists (q : Grade) : Option (List Hit) := do
  let i := head "List" q
  let (l,_) ← telescope i 4
  let op : T 4 := g i ·₀ .var 3 ·₀ .var 2 ·ω .var 1 ·ω .var 0
  let nil : T 4 := g "List.Nil" ·₀ .var 3
  let ctx := (l.push (.var 3)).push (g "List" ·₀ .var 4)
  let cons : T 6 := g "List.Cons" ·₀ .var 5 ·₁ .var 1 ·₁ .var 0
  let call := op.weaken.weaken
  let z ← equation l [many,many,zero,zero] (.app q op nil) (.var 1) (.var 2 ·₀ nil)
  let s ← equation ctx [q,q,many,many,zero,zero] (.app q call cons)
    (.app q (.app (child q) (.app q (.var 2) (.var 1)) (.var 0)) (.app q call (.var 0)))
    (.var 4 ·₀ cons)
  return [z,s]

private def vectors (q : Grade) : Option (List Hit) := do
  let i := head "Vec" q
  let (l,_) ← telescope i 4
  let op : T 4 := g i ·₀ .var 3 ·₀ .var 2 ·ω .var 1 ·ω .var 0
  let nil : T 4 := g "Vec.Nil" ·₀ .var 3
  let ctx := ((l.push (g "Nat")).push (.var 4)).push (g "Vec" ·₀ .var 5 ·₀ .var 1)
  let cons : T 7 := g "Vec.Cons" ·₀ .var 6 ·₀ .var 2 ·₁ .var 1 ·₁ .var 0
  let next : T 7 := g "Nat.Succ" ·₁ .var 2
  let call := op.weaken.weaken.weaken
  let answer (j : T 7) := Term.app q
    (.app (child q) (.app q (.var 3 ·₀ .var 2) (.var 1)) (.var 0))
    (.app q (call ·₀ j) (.var 0))
  let target : T 7 := .var 5 ·₀ next ·₀ cons
  let u : Budget 7 := fun j => match j.val with
    | 0 | 1 => q
    | 3 | 4 => many
    | _ => zero
  let z ← equation l [many,many,zero,zero] (.app q (op ·₀ g "Nat.Zero") nil)
    (.var 1) (.var 2 ·₀ g "Nat.Zero" ·₀ nil)
  let s ← equation ctx (List.ofFn u) (.app q (call ·₀ next) cons) (answer (.var 2)) target
  let trial j := Checker.verdict (Checker.tryCheck families 32 ctx (answer j) target u)
  guard (trial (.var 2) == .accepted && trial next == .rejected)
  return [z,s]

private def finite (q : Grade) : Option (List Hit) := do
  let i := head "Fin" q
  let (l,_) ← telescope i 3
  let ctx := l.push (g "Nat")
  let op : T 4 := g i ·₀ .var 3 ·ω .var 2 ·ω .var 1
  let z : T 4 := g "Fin.FZero" ·₀ .var 0
  let next : T 4 := g "Nat.Succ" ·₁ .var 0
  let s : T 5 := g "Fin.FSucc" ·₀ .var 1 ·₁ .var 0
  let first ← equation ctx [zero,many,many,zero] (.app q (op ·₀ next) z)
    (.var 2 ·₀ .var 0) (.var 3 ·₀ next ·₀ z)
  let step ← equation (ctx.push (g "Fin" ·₀ .var 0)) [q,zero,many,many,zero]
    (.app q (op.weaken ·₀ next.weaken) s)
    (.app q (.app (child q) (.var 2 ·₀ .var 1) (.var 0)) (.app q (op.weaken ·₀ .var 1) (.var 0)))
    (.var 4 ·₀ next.weaken ·₀ s)
  return [first,step]

private def trees (q : Grade) : Option (List Hit) := do
  let i := head "Tree" q
  let (l,_) ← telescope i 4
  let ctx := l.push (g "Nat")
  let op : T 5 := g i ·₀ .var 4 ·₀ .var 3 ·ω .var 2 ·ω .var 1
  let tip : T 6 := g "Tree.Tip" ·₀ .var 5 ·₀ .var 1 ·₁ .var 0
  let branch : T 5 := g "Tree" ·₀ .var 4 ·₀ .var 0
  let children := (ctx.push branch).push branch.weaken
  let fork : T 7 := g "Tree.Fork" ·₀ .var 6 ·₀ .var 2 ·₁ .var 1 ·₁ .var 0
  let next : T 7 := g "Nat.Succ" ·₁ .var 2
  let call := op.weaken.weaken
  let pass (f t : T 7) := Term.app q (.app (child q) f t) (.app q (call ·₀ .var 2) t)
  let method := pass (pass (.var 3 ·₀ .var 2) (.var 1)) (.var 0)
  let z ← equation (ctx.push (.var 4)) [q,zero,many,many,zero,zero]
    (.app q (op.weaken ·₀ .var 1) tip) (.app q (.var 3 ·₀ .var 1) (.var 0)) (.var 4 ·₀ .var 1 ·₀ tip)
  let s ← equation children [q,q,zero,many,many,zero,zero]
    (.app q (call ·₀ next) fork) method (.var 5 ·₀ next ·₀ fork)
  return [z,s]

private def casesFor (q : Grade) : Option (List Hit) := do
  return (← fieldless q) ++ (← products q) ++ (← bitsAndNats q) ++
    (← lists q) ++ (← vectors q) ++ (← finite q) ++ (← trees q)

-- Collect actual head and constructor levels from the checked left sides.
-- A repeated equation cannot stand in for a missing one.
def coverage : Bool := Id.run do
  let some linear := casesFor one | return false
  let some unrestricted := casesFor many | return false
  let some erased := fieldless zero | return false
  let seen := linear ++ unrestricted ++ erased
  let data := families.families
  unless data.length == families.length do return false
  let expected := data.flatMap fun D => D.rules.flatMap fun rule =>
    D.ctors.map fun c => (rule.key.level,c.key.level)
  return seen.length == 36 && expected.length == 36 && decide seen.Nodup &&
    (seen.all fun p => expected.any fun t => decide (p = t))

#guard coverage

def sigma : Option Bool := do
  let (l, _) ← telescope "Sigma.elim" 4
  let ctx := (l.push (.var 3)).push (.var 3 ·₀ .var 0)
  let value := fun (a : T 6) => g "Sigma.Pack" ·₀ a ·₀ .var 4 ·₁ .var 1 ·₁ .var 0
  let op : T 6 := g "Sigma.elim" ·₀ .var 5 ·₀ .var 4 ·₀ .var 3 ·₁ .var 2
  let v := value (.var 5)
  let y : T 6 := .var 2 ·₁ .var 1 ·₁ .var 0
  let a : T 6 := .var 3 ·₀ v
  -- Delay A on the constructor alone. Both orders of computation reach y.
  let delayed := op ·₁ value (.lam .zero (.univ 0) (.var 0) ·₀ .var 5)
  let u : Budget 6 := fun i => if i.val < 3 then .one else .zero
  return (Literal.infer (ctx.context families.signature) delayed).isNone &&
    Replay.walk families.program delayed (.right (.left (.left (.left (.right .beta))))) == some (op ·₁ v) &&
    Mixed.step families.program delayed == some y &&
    Checker.verdict (Checker.tryCheck families 32 ctx delayed a u) == .accepted

#guard sigma == some true

end Tests.Prelude
