import Linea.Library

/-! Exercise the generated eliminators in open contexts. Each equation
specifies the exact method application and checks both endpoints with
finite certificates at a shared type and budget. -/
namespace Tests.Equations
open Linea.Core Linea.Library
open Grade (zero one many)

abbrev T (n : Nat) := Term (size+n)
abbrev Ctx (n : Nat) := Locals size n
local infixl:70 " ·₀ " => Term.app Grade.zero
local infixl:70 " ·₁ " => Term.app Grade.one
local infixl:70 " ·ω " => Term.app Grade.many

-- Open the parameters, motive and methods of the actual eliminator.
private def telescope (r : Ref) : (k : Nat) → Option (Ctx k × T k)
  | 0 => some (.empty, program.signature.types r.key.level.rev)
  | k+1 => do
    let (l, .pi _ a b) ← telescope r k | none
    return (.push l a, b)

private def plan {k n} (t : Term k) : Certificate.Plan size n :=
  match t with
  | .var _ | .univ _ => .atom
  | .app _ f x => .app (plan f) (plan x)
  | .lam _ a b => .lam (plan a) (plan (n := n+1) b)
  | .pi _ a b => .pi (plan a) (plan (n := n+1) b)
termination_by structural t

private def outline : {n : Nat} → Ctx n → Certificate.Outline size n
  | _, .empty => .empty
  | _, .push l a => .push (outline l) (plan a)

-- Allowances are written newest local first.
private def equation (l : Ctx n) (qs : List Grade) (x y a : T n) : Bool :=
  let u : Budget n := fun i => qs[i.val]?.getD .zero
  let verify := fun t => Certificate.verify program.families l t a u (outline l) (plan t)
  qs.length == n && program.step x == some y && verify x && verify y

-- Empty has no constructor. Its eliminator can still consume an open variable.
def empty : Option Bool := do
  let (l, _) ← telescope .absurd 1
  let ctx := l.push Ref.empty.term
  let x : T 2 := Ref.absurd.term ·₀ .var 1 ·₁ .var 0
  return (program.step x).isNone &&
    Certificate.verify program.families ctx x (.var 1 ·₀ .var 0) (Budget.single 0) (outline ctx) (plan x)

def unit : Option Bool := do
  let (l, _) ← telescope .unitElim 2
  return equation l [one, zero] (Ref.unitElim.term ·₀ .var 1 ·₁ .var 0 ·₁ Ref.star.term)
    (.var 0) (.var 1 ·₀ Ref.star.term)

def bit : Option Bool := do
  let (l, _) ← telescope .bitElim 3
  let op : T 3 := Ref.bitElim.term ·₀ .var 2 ·₁ .var 1 ·₁ .var 0
  return equation l [many, many, zero] (op ·₁ Ref.off.term) (.var 1) (.var 2 ·₀ Ref.off.term) &&
    equation l [many, many, zero] (op ·₁ Ref.on.term) (.var 0) (.var 2 ·₀ Ref.on.term)

def nat : Option Bool := do
  let (l, _) ← telescope .natElim 3
  let op : T 3 := Ref.natElim.term ·₀ .var 2 ·ω .var 1 ·ω .var 0
  let s : T 4 := Ref.succ.term ·₁ .var 0
  return equation l [many, many, zero] (op ·₁ Ref.zero.term) (.var 1) (.var 2 ·₀ Ref.zero.term) &&
    equation (l.push Ref.nat.term) [one, many, many, zero] (op.weaken ·₁ s)
      (.var 1 ·₀ .var 0 ·₁ (op.weaken ·₁ .var 0)) (.var 3 ·₀ s)

def pair : Option Bool := do
  let (l, _) ← telescope .pairElim 4
  let v : T 6 := Ref.mkPair.term ·₀ .var 5 ·₀ .var 4 ·₁ .var 1 ·₁ .var 0
  return equation ((l.push (.var 3)).push (.var 3)) [one, one, one, zero, zero, zero]
    (Ref.pairElim.term ·₀ .var 5 ·₀ .var 4 ·₀ .var 3 ·₁ .var 2 ·₁ v)
    (.var 2 ·₁ .var 1 ·₁ .var 0) (.var 3 ·₀ v)

def sigma : Option Bool := do
  let (l, _) ← telescope .split 4
  let ctx := (l.push (.var 3)).push (.var 3 ·₀ .var 0)
  let value := fun (a : T 6) => Ref.pack.term ·₀ a ·₀ .var 4 ·₁ .var 1 ·₁ .var 0
  let op : T 6 := Ref.split.term ·₀ .var 5 ·₀ .var 4 ·₀ .var 3 ·₁ .var 2
  let v := value (.var 5)
  let y : T 6 := .var 2 ·₁ .var 1 ·₁ .var 0
  let a : T 6 := .var 3 ·₀ v
  -- Delay A on the constructor alone. Both orders of computation reach y.
  let delayed := op ·₁ value (.lam .zero (.univ 0) (.var 0) ·₀ .var 5)
  let u : Budget 6 := fun i => if i.val < 3 then .one else .zero
  return equation ctx [one, one, one, zero, zero, zero] (op ·₁ v) y a &&
    (Literal.infer (ctx.context program.signature) delayed).isNone &&
    Replay.walk program.families delayed (.right (.left (.left (.left (.right .beta))))) == some (op ·₁ v) &&
    program.step delayed == some y &&
    Checker.verdict (Checker.tryCheck program.families 32 ctx delayed a u) == .accepted

def identity : Option Bool := do
  let (l, _) ← telescope .j 4
  let p : T 4 := Ref.refl.term ·₀ .var 3 ·₀ .var 2
  return equation l [one, zero, zero, zero]
    (Ref.j.term ·₀ .var 3 ·₀ .var 2 ·₀ .var 1 ·₁ .var 0 ·₀ .var 2 ·₀ p)
    (.var 0) (.var 1 ·₀ .var 2 ·₀ p)

#guard empty == some true
#guard unit == some true
#guard bit == some true
#guard nat == some true
#guard pair == some true
#guard sigma == some true
#guard identity == some true

def list : Option Bool := do
  let (l, _) ← telescope .listElim 4
  let op : T 4 := Ref.listElim.term ·₀ .var 3 ·₀ .var 2 ·ω .var 1 ·ω .var 0
  let nil : T 4 := Ref.nil.term ·₀ .var 3
  let ctx := (l.push (.var 3)).push (Ref.list.term ·₀ .var 4)
  let cons : T 6 := Ref.cons.term ·₀ .var 5 ·₁ .var 1 ·₁ .var 0
  let call := op.weaken.weaken
  return equation l [many, many, zero, zero] (op ·₁ nil) (.var 1) (.var 2 ·₀ nil) &&
    equation ctx [one, one, many, many, zero, zero] (call ·₁ cons)
      (.var 2 ·₁ .var 1 ·₀ .var 0 ·₁ (call ·₁ .var 0)) (.var 4 ·₀ cons)

def vec : Option Bool := do
  let (l, _) ← telescope .vecElim 4
  let op : T 4 := Ref.vecElim.term ·₀ .var 3 ·₀ .var 2 ·ω .var 1 ·ω .var 0
  let nil : T 4 := Ref.vnil.term ·₀ .var 3
  let ctx := ((l.push Ref.nat.term).push (.var 4)).push (Ref.vec.term ·₀ .var 5 ·₀ .var 1)
  let cons : T 7 := Ref.vcons.term ·₀ .var 6 ·₀ .var 2 ·₁ .var 1 ·₁ .var 0
  let next : T 7 := Ref.succ.term ·₁ .var 2
  let call := op.weaken.weaken.weaken
  let answer := fun (i : T 7) => .var 3 ·₀ .var 2 ·₁ .var 1 ·₀ .var 0 ·₁ (call ·₀ i ·₁ .var 0)
  let target : T 7 := .var 5 ·₀ next ·₀ cons
  let u : Budget 7 := fun i => match i.val with
    | 0 | 1 => one
    | 3 | 4 => many
    | _ => zero
  return equation l [many, many, zero, zero] (op ·₀ Ref.zero.term ·₁ nil)
      (.var 1) (.var 2 ·₀ Ref.zero.term ·₀ nil) &&
    equation ctx (List.ofFn u) (call ·₀ next ·₁ cons) (answer (.var 2)) target &&
    Checker.verdict (Checker.tryCheck families 32 ctx (answer (.var 2)) target u) == .accepted &&
    Checker.verdict (Checker.tryCheck families 32 ctx (answer next) target u) == .rejected

def fin : Option Bool := do
  let (l, _) ← telescope .finElim 3
  let ctx := l.push Ref.nat.term
  let op : T 4 := Ref.finElim.term ·₀ .var 3 ·ω .var 2 ·ω .var 1
  let z : T 4 := Ref.fzero.term ·₀ .var 0
  let next : T 4 := Ref.succ.term ·₁ .var 0
  let s : T 5 := Ref.fsucc.term ·₀ .var 1 ·₁ .var 0
  return equation ctx [zero, many, many, zero] (op ·₀ next ·₁ z)
      (.var 2 ·₀ .var 0) (.var 3 ·₀ next ·₀ z) &&
    equation (ctx.push (Ref.fin.term ·₀ .var 0)) [one, zero, many, many, zero]
      (op.weaken ·₀ next.weaken ·₁ s)
      (.var 2 ·₀ .var 1 ·₀ .var 0 ·₁ (op.weaken ·₀ .var 1 ·₁ .var 0))
      (.var 4 ·₀ next.weaken ·₀ s)

def tree : Option Bool := do
  let (l, _) ← telescope .treeElim 4
  let ctx := l.push Ref.nat.term
  let op : T 5 := Ref.treeElim.term ·₀ .var 4 ·₀ .var 3 ·ω .var 2 ·ω .var 1
  let tip : T 6 := Ref.tip.term ·₀ .var 5 ·₀ .var 1 ·₁ .var 0
  let child : T 5 := Ref.tree.term ·₀ .var 4 ·₀ .var 0
  let children := (ctx.push child).push child.weaken
  let fork : T 7 := Ref.fork.term ·₀ .var 6 ·₀ .var 2 ·₁ .var 1 ·₁ .var 0
  let next : T 7 := Ref.succ.term ·₁ .var 2
  let call := op.weaken.weaken
  let left : T 7 := .var 1
  let right : T 7 := .var 0
  let method : T 7 := .var 3 ·₀ .var 2 ·₀ left ·₁ (call ·₀ .var 2 ·₁ left)
    ·₀ right ·₁ (call ·₀ .var 2 ·₁ right)
  return equation (ctx.push (.var 4)) [one, zero, many, many, zero, zero]
      (op.weaken ·₀ .var 1 ·₁ tip) (.var 3 ·₀ .var 1 ·₁ .var 0) (.var 4 ·₀ .var 1 ·₀ tip) &&
    equation children [one, one, zero, many, many, zero, zero]
      (call ·₀ next ·₁ fork) method (.var 5 ·₀ next ·₀ fork)

#guard list == some true
#guard vec == some true
#guard fin == some true
#guard tree == some true

end Tests.Equations
