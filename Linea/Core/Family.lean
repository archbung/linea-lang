import Linea.Core.Usage
import Linea.Core.Literal

/-! Generate inductive families in the same five-form syntax as their
clients. Each block orders the family, its constructors and its eliminators.
A key separates a user name (possibly sparse) from its stable table level.
Annotations use the allocated slots. Admission checks dependencies. -/
namespace Linea.Core

structure Key (d : Nat) where
  name : Nat
  level : Fin d

inductive Parameters (d : Nat) : Nat → Type where
  | nil : Parameters d 0
  | snoc {k} : Parameters d k → Term (d+k) → Parameters d (k+1)

inductive Index (d : Nat) : Bool → Nat → Type where
  | none : Index d false k
  | atTerm : Term (d+k) → Index d true k

/-- Children always use the original uniform parameters. Only the index
can vary. An ordinary field can depend on all parameters and prior fields. -/
inductive Fields (d : Nat) (indexed : Bool) : Nat → Type where
  | result : Index d indexed k → Fields d indexed k
  | field : Grade → Term (d+k) → Fields d indexed (k+1) → Fields d indexed k
  | child : Grade → Index d indexed k → Fields d indexed (k+1) → Fields d indexed k

structure Constructor (d : Nat) (indexed : Bool) (k : Nat) where
  key : Key d
  fields : Fields d indexed k

/-- An eliminator chooses how to inspect its input and the universe of
its answers. An omitted answer level uses the data universe. -/
structure ElimMode where
  grade : Grade
  result : Option Nat := none

def ElimMode.one : ElimMode := ⟨.one, none⟩
def ElimMode.many : ElimMode := ⟨.many, none⟩
def ElimMode.zero : ElimMode := ⟨.zero, none⟩

structure Family (d : Nat) where
  key : Key d
  arity : Nat
  params : Parameters d arity
  index : Option (Term (d+arity))
  universeLevel : Nat
  ctors : List (Constructor d index.isSome arity)
  elim : Key d
  primary : ElimMode := .one
  additional : List (Key d × ElimMode) := []

variable {d n k : Nat} {b : Bool}

def Key.term (key : Key d) : Term (d+n) := .var (Slot.decl key.level)

def Parameters.bind {k : Nat} : Parameters d k → Term (d+k) → Term d
  | .nil, t => t
  | .snoc p a, t => p.bind (.pi .zero a t)

def Parameters.context {k : Nat} (Γ : Context d) : Parameters d k → Context (d+k)
  | .nil => Γ
  | .snoc p a => Context.push (p.context Γ) a

/-- Supply erased parameters in introduction order. -/
def Parameters.applyTo {k : Nat} : Parameters d k → Term (d+n) → (Fin k → Term (d+n)) → Term (d+n)
  | .nil, f, _ => f
  | .snoc p _, f, s => .app .zero (p.applyTo f (fun i => s i.succ)) (s 0)

def Index.applyTo (x : Term (d+n)) (s : Subst (d+k) (d+n)) : Index d b k → Term (d+n)
  | .none => x
  | .atTerm i => .app .zero x (i.subst s)

def Fields.recursive {k : Nat} : Fields d b k → Bool
  | .result _ => false
  | .field _ _ rest => rest.recursive
  | .child .. => true

def Fields.ctor {k : Nat} (f : Term (d+k)) : Fields d b k → Term (d+k)
  | .result i => i.applyTo f Term.var
  | .field q a rest => .pi q a (rest.ctor f.weaken)
  | .child q i rest => .pi q (i.applyTo f Term.var) (rest.ctor f.weaken)

namespace Family

variable (D : Family d)

abbrev Ctor := Constructor d D.index.isSome D.arity

abbrev scrut := D.primary.grade
def resultLevel := D.primary.result.getD D.universeLevel

def recursive := D.ctors.any (fun c => c.fields.recursive)
def methodGrade : Grade := if D.recursive then .many else .one
def fieldGrade (q : Grade) : Grade := D.scrut.times q
def childGrade (q : Grade) : Grade := if D.scrut = .many then D.fieldGrade q else .zero

def group : Option Choice :=
  if D.recursive || D.ctors.length < 2 then none
  else some ⟨D.arity+1, D.ctors.length-2⟩

def head (key : Key d) : Term (d+D.arity) :=
  D.params.applyTo key.term (fun i => .var (Slot.loc i))

def familyType : Term d :=
  D.params.bind (match D.index with
    | none => .univ D.universeLevel
    | some a => .pi .zero a (.univ D.universeLevel))

def constructorBody (c : D.Ctor) := c.fields.ctor (D.head D.key)
def constructorType (c : D.Ctor) := D.params.bind (D.constructorBody c)

def motive : Term (d+D.arity) :=
  let f := D.head D.key
  match D.index with
  | none => .pi .zero f (.univ D.resultLevel)
  | some a => .pi .zero a (.pi .zero (.app .zero f.weaken (.var 0)) (.univ D.resultLevel))

def result (s : Subst (d+D.arity) (d+n)) (p : Term (d+n)) : Term (d+n) :=
  let f := (D.head D.key).subst s
  match D.index with
  | none => .pi D.scrut f (.app .zero p.weaken (.var 0))
  | some a => .pi .zero (a.subst s) (.pi D.scrut (.app .zero f.weaken (.var 0))
      (.app .zero (Term.app .zero p.weaken (.var 0)).weaken (.var 0)))

/-- Follow the dependent elimination scheme of Dybjer, Inductive Families
§§3.3–3.4. After each direct child, bind its graded answer. Later domains
can see the child but cannot depend on the extra answer binder. -/
def method {k n : Nat} (f p c : Term (d+n)) (s : Subst (d+k) (d+n)) : Fields d b k → Term (d+n)
  | .result i => .app .zero (i.applyTo p s) c
  | .field q a rest => .pi (D.fieldGrade q) (a.subst s)
      (method (k := k+1) (n := n+1) f.weaken p.weaken (.app q c.weaken (.var 0)) (Subst.lift s) rest)
  | .child q i rest => .pi (D.childGrade q) (i.applyTo f s)
      (.pi (D.fieldGrade q) (.app .zero (i.applyTo p s).weaken (.var 0))
        (method (k := k+1) (n := n+1) f.weaken p.weaken (.app q c.weaken (.var 0)) (Subst.lift s) rest).weaken)

def methods (s : Subst (d+D.arity) (d+n)) (p : Term (d+n)) : List D.Ctor → Term (d+n)
  | [] => D.result s p
  | c :: cs => .pi D.methodGrade
      (D.method ((D.head D.key).subst s) p ((D.head c.key).subst s) s c.fields)
      (methods s p cs).weaken

def eliminatorType : Term d :=
  D.params.bind (.pi .zero D.motive
    (D.methods (n := D.arity+1) (fun i => .var i.succ) (.var 0) D.ctors))

end Family

/-- A selected head shares its owner's parameters, index and constructors. -/
structure Rule (d : Nat) where
  owner : Family d
  slot : Key d × ElimMode

abbrev Rule.key (r : Rule d) := r.slot.1
/-- Instantiate the elimination scheme at this head. Only the owner
allocates entries. This projection is never reinserted into the library. -/
abbrev Rule.scheme (r : Rule d) : Family d :=
  { r.owner with elim := r.key, primary := r.slot.2, additional := [] }

abbrev Rule.scrut (r : Rule d) := r.scheme.scrut
def Rule.entry (r : Rule d) := (r.key, r.scheme.eliminatorType)

namespace Family
variable (D : Family d)

abbrev rule := Rule.mk D (D.elim,D.primary)
def rules := ((D.elim,D.primary) :: D.additional).map (Rule.mk D)

theorem owns {r : Rule d} (h : r ∈ D.rules) : r.owner = D := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  rfl

def entries : List (Key d × Term d) :=
  (D.key, D.familyType) :: D.ctors.map (fun c => (c.key, D.constructorType c)) ++
    D.rules.map Rule.entry

end Family
end Linea.Core
