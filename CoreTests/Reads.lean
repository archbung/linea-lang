import Linea.Core

/-! An admitted table with Bit, Nat and an indexed binary tree. Slot 0
is the tag b and slot 1 the payload x. Charge the two slots separately
even if they hold the same bit. -/
namespace Tests.Reads
open Linea.Core Runtime Checker
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 512
def key (i : Fin 12) : Key 12 := ⟨i.val,i⟩
abbrev T (n : Nat) := Term (12+n)
def g (i : Fin 12) : T n := (key i).term
def bits : Family 12 :=
  ⟨key 0,0,.nil,none,0,[⟨key 1,.result .none⟩,⟨key 2,.result .none⟩],key 3,.one,[]⟩
def nat : Family 12 :=
  ⟨key 4,0,.nil,none,0,[⟨key 5,.result .none⟩,⟨key 6,.child .one .none (.result .none)⟩],
    key 7,.one,[]⟩
def tree : Family 12 :=
  ⟨key 8,1,.snoc .nil (.univ 0),some (g 4),0,
    [⟨key 9,.field .zero (g 4) (.field .one (.var 1) (.result (.atTerm (.var 1))))⟩,
     ⟨key 10,.field .zero (g 4) (.child .one (.atTerm (.var 0))
       (.child .one (.atTerm (.var 1)) (.result (.atTerm (.app .one (g 6) (.var 2))))))⟩],
    key 11,.one,[]⟩
def ds : Library 12 := Library.ofFamilies [bits,nat,tree]
def ctx : Locals 12 2 := .push (.push .empty (g 0)) (g 0)
def both : Budget 2 := fun _ => .one
def pos (v : Bool) : Fin 12 := if v then 2 else 1
def store (b x : Bool) : Store 12 2 := fun i => pos (if i.val == 0 then b else x)
def b : T 2 := .var 0
def x : T 2 := .var 1

local infixl:70 " •₀ " => Term.app Grade.zero
local infixl:70 " •₁ " => Term.app Grade.one
local infixl:70 " •ω " => Term.app Grade.many

def arms (l r : T n) : T n :=
  g 3 •₀ (.lam .zero (g 0) (g (n := n+1) 0)) •₁ l •₁ r
def direct := arms x x •₁ b
def arrow : T 2 := .pi .one (g 0) (g (n := 3) 0)
def passed : T 2 := (.lam .one arrow (.var 0 •₁ .var 1)) •₁ arms x x
def ordered : T 2 := (.lam .one (g 0) (arms (n := 3) (.var 0) (.var 0) •₁ .var 1)) •₁ x
def erased : T 2 := (.lam .zero (g 0) (.var 2)) •₀ b
def late : T 2 :=
  let ident : T 2 := .lam .one (g 0) (.var 0)
  g 3 •₀ (.lam .zero (g 0) (.pi .one (g (n := 3) 0) (g (n := 4) 0)))
    •₁ ident •₁ ident •₁ b •₁ x
def alias := arms x x •₁ x
def flip (t : T n) := arms (g 2) (g 1) •₁ t
def distinct := arms x (flip x) •₁ b
-- After reading x once, mark entry to Off with a beta and entry to On
-- with a flip. Both arms can now run without another external lookup.
def cached : T 2 := (.lam .one (g 0)
  (arms (n := 3) ((.lam .one (g (n := 3) 0) (.var 0)) •₁ .var 0)
    (flip (n := 3) (.var 0)) •₁ .var 1)) •₁ x

def ignoreArg : T 2 := (.lam .many (g 0) (g (n := 3) 2)) •ω x
def twice : T 2 :=
  (.lam .many (g 0) (arms (n := 3) (.var 0) (.var 0) •₁ .var 0)) •ω
    ((.lam .one (g 0) (.var 0)) •₁ x)
def retain : T 2 := (.lam .one (g 0)
  (.lam .one (g (n := 3) 0) (arms (n := 4) (.var 1) (.var 1) •₁ .var 0))) •₁ x

-- Build a function before applying the seed. Each successor flips the bit.
def seed (k : T 2) : T 2 :=
  let p : T 2 := .lam .zero (g 4) (.pi .one (g (n := 3) 0) (g (n := 4) 0))
  let step : T 2 := .lam .zero (g 4)
    (.lam .one (.pi .one (g (n := 3) 0) (g (n := 4) 0))
      (.lam .one (g (n := 4) 0) (flip (n := 5) (.var 1 •₁ .var 0))))
  g 7 •₀ p •ω (.lam .one (g 0) (.var 0)) •ω step •₁ k •₁ x

def treeAt (k : T n) : T n := g 8 •₀ g 0 •₀ k

-- Mirror once or visit both leaves. Visiting branches on the left
-- answer before returning the right one, consuming both even by name.
def fold (mirror : Bool) (t : T 2) : T 2 :=
  let result := fun {n} (k : T n) => if mirror then treeAt k else g 0
  let p : T 2 := .lam .zero (g 4)
    (.lam .zero (treeAt (n := 3) (.var 0)) (result (n := 4) (.var 1)))
  let leaf : T 2 := if mirror then g 9 •₀ g 0
    else .lam .zero (g 4) (.lam .one (g (n := 3) 0) (.var 0))
  let fork : T 2 := .lam .zero (g 4)
    (.lam .zero (treeAt (n := 3) (.var 0))
    (.lam .one (result (n := 4) (.var 1))
    (.lam .zero (treeAt (n := 5) (.var 2))
    (.lam .one (result (n := 6) (.var 3))
      (if mirror then g (n := 7) 10 •₀ g (n := 7) 0 •₀ .var 4 •₁ .var 0 •₁ .var 2
       else arms (n := 7) (.var 0) (.var 0) •₁ .var 2)))))
  g 11 •₀ g 0 •₀ p •ω leaf •ω fork •₀ (g 6 •₁ g 5) •₁ t

def forced : T 2 :=
  let tip := fun (t : T 2) => g 9 •₀ g 0 •₀ g 5 •₁ t
  let pair := g 10 •₀ g 0 •₀ g 5 •₁ tip b •₁ tip x
  fold false (fold true (fold true pair))

def checked (t : T 2) (u : Budget 2) :=
  verdict (tryCheck ds 128 ctx t (g 0) u)

def measure (s : Strategy) (t : T 2) (p v : Bool) :=
  observe ds s (store p v) t 128

#guard ds.admit
#guard [direct,passed,ordered,distinct,forced,retain •₁ b].all fun t => checked t both == .accepted
#guard [erased,seed (g 5),seed (g 6 •₁ g 5)].all fun t => checked t (Budget.single 1) == .accepted
#guard checked alias (Budget.single 1) == .rejected
#guard checked alias (fun i => if i.val == 1 then .many else .zero) == .accepted
#guard [Mixed.Runtime.Strategy.strict,.name].all fun s =>
  measure s forced false true == some (g 2,[0,1])

private def closedTerm (t : T 2) (p v : Bool) := t.subst (close (store p v))

/-- Compare the specified bit to the source and both machines, retaining
the measured logs. A missing result or an exhausted check fails. -/
abbrev Sample (t : T 2) (u : Budget 2) (p v out : Bool) (strict name : List (Fin 2)) :=
  checked t u = .accepted ∧
  verdict (tryCheck ds 128 .empty (closedTerm t p v) (g 0) Budget.empty) = .accepted ∧
  (search ds (n := 0) (closedTerm t p v) 128).map Subtype.val = some (g (n := 0) (pos out)) ∧
  measure .strict t p v = some (g (pos out),strict) ∧
  measure .name t p v = some (g (pos out),name) ∧
  honors u strict = true ∧ honors u name = true

theorem Sample.sound {t u p v out l r} (h : Sample t u p v out l r) :
    Judgment ds ctx t (g 0) u ∧
    Mixed.Steps ds.program (n := 0) (closedTerm t p v) (g (pos out)) ∧
    Mixed.Marked.Normal ds.program (n := 0) (g (pos out)) ∧
    Judgment ds .empty (g (pos out)) (g 0) Budget.empty ∧
    Moves ds (n := 0) (project (store p v) t) (g (pos out)) := by
  obtain ⟨op,cl,nf,strict,_,_,_⟩ := h
  have valid : Judgment ds .empty (closedTerm t p v) (g 0) Budget.empty := accepted cl
  obtain ⟨w,_,e⟩ := Option.map_eq_some_iff.mp nf
  have step := w.property.1
  have normal := w.property.2
  rw [e] at step normal
  refine ⟨accepted op,step,normal,⟨valid.1,valid.2.preserve (Library.loaded valid.1) step⟩,?_⟩
  have target := observe_path valid.1 strict
  have same : project (store p v) (g (pos out)) = g (n := 0) (pos out) := by
    simp [project,g,Key.term,Term.subst,close,Subst.ofLocals,Slot.split_decl,erase]
  rwa [same] at target

theorem images (p v : Bool) : ∀ i : Fin 2,
    verdict (tryCheck ds 128 .empty (close (store p v) (Slot.loc i)) (g 0) Budget.empty)
      = .accepted := by
  cases p <;> cases v <;> decide +kernel

theorem choice (p v : Bool) :
    Sample late both p v v [0,1] [0,1] ∧
    Sample direct both p v v [0,1] [0,1] ∧
    Sample passed both p v v [0,1] [0,1] ∧
    Sample distinct both p v (if p then !v else v) [0,1] [0,1] ∧
    Sample ordered both p v v [1,0] [0,1] ∧
    Sample (retain •₁ b) both p v v [1,0] [0,1] := by
  cases p <;> cases v <;> decide +kernel

theorem recursion (p v : Bool) :
    Sample (seed (g 5)) (Budget.single 1) p v v [1] [1] ∧
    Sample (seed (g 6 •₁ g 5)) (Budget.single 1) p v (!v) [1] [1] ∧
    Sample forced both p v v [0,1] [0,1] := by
  cases p <;> cases v <;> decide +kernel

def reusable : Budget 2 := fun i => if i.val == 1 then .many else .zero

theorem controls (p v : Bool) :
    Sample erased (Budget.single 1) p v v [1] [1] ∧
    Sample ignoreArg reusable p v true [1] [] ∧
    Sample twice reusable p v v [1] [1,1] ∧
    Sample alias reusable p v v [1,1] [1,1] ∧
    checked alias (Budget.single 1) = .rejected ∧
    measure .eagerArms direct p v = some (g (pos v),[1,1,0]) ∧
    honors both [1,1,0] = false := by
  cases p <;> cases v <;> decide +kernel

theorem closure (p v : Bool) :
    verdict (tryCheck ds 128 ctx retain arrow (Budget.single 1)) = .accepted ∧
    (measure .strict retain p v).map Prod.snd = some [1] ∧
    (measure .name retain p v).map Prod.snd = some [] := by
  cases p <;> cases v <;> decide +kernel

def events (s : Strategy) (t : T 2) (p v : Bool) :=
  (Runtime.run ds s (store p v) (erase t) 128).map Mixed.Runtime.Trace.events

theorem armEntries (p v : Bool) :
    Sample cached both p v (if p then !v else v) [1,0] [0,1] ∧
    events .strict cached p v = some [.read 1,.beta,.read 0,.rule,if p then .rule else .beta] ∧
    events .name cached p v = some ([.beta,.read 0,.rule] ++
      (if p then [.read 1,.rule] else [.beta,.read 1])) ∧
    events .eagerArms cached p v = some [.read 1,.beta,.beta,.rule,.read 0,.rule] ∧
    measure .eagerArms cached p v = some (g (pos (if p then !v else v)),[1,0]) ∧
    events .strict twice p v = some [.read 1,.beta,.beta,.rule] ∧
    events .name twice p v = some [.beta,.beta,.read 1,.rule,.beta,.read 1] := by
  cases p <;> cases v <;> decide +kernel

end Tests.Reads
