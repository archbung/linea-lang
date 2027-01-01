import CoreTests.RowReference
import Linea.Core.Admission
import Linea.Core.Generate

/-! Replay the declaration equations from d28dfcdd4e6e2e70615a4a3aa118fa754089351bfbcb846dd9585b35280eec19
on arbitrary raw libraries. Start with `entries_eq`, `signature_eq` and `admit_eq`.
The two sides share parameter and index operations, family heads, motives,
results, mode instantiation and literal checking. The reference computes
the row-dependent terms and decisions independently, even on failed loads. -/
namespace RowTable
open Linea.Core

variable {d n k : Nat} {b : Bool}

section Generation
variable (D : Family d)

def recursive := D.ctors.any (fun c => RowReference.recursive c.fields)

theorem recursive_eq : recursive D = D.recursive := by
  simp only [recursive, Family.recursive, RowReference.recursive_direct]

def methodGrade : Grade := if recursive D then .many else .one

theorem methodGrade_eq : methodGrade D = D.methodGrade := by
  rw [methodGrade, Family.methodGrade, recursive_eq]

def group : Option Choice :=
  if recursive D || D.ctors.length < 2 then none
  else some ⟨D.arity+1, D.ctors.length-2⟩

theorem group_eq : group D = D.group := by
  rw [group, Family.group, recursive_eq]

def constructorBody (c : D.Ctor) := RowReference.ctor (D.head D.key) c.fields

theorem constructorBody_eq (c : D.Ctor) : constructorBody D c = D.constructorBody c :=
  RowReference.ctor_direct c.fields (D.head D.key)

def constructorType (c : D.Ctor) := D.params.bind (constructorBody D c)

theorem constructorType_eq (c : D.Ctor) : constructorType D c = D.constructorType c := by
  rw [constructorType, Family.constructorType, constructorBody_eq]

/-- The grade is fixed by the entire block even when generating a suffix. -/
def methods (s : Subst (d+D.arity) (d+n)) (p : Term (d+n)) : List D.Ctor → Term (d+n)
  | [] => D.result s p
  | c :: cs => .pi (methodGrade D)
      (RowReference.method D.scrut ((D.head D.key).subst s) p ((D.head c.key).subst s) s c.fields)
      (methods s p cs).weaken

theorem methods_eq (s : Subst (d+D.arity) (d+n)) (p : Term (d+n)) (cs : List D.Ctor) :
    methods D s p cs = D.methods s p cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [methods, Family.methods, methodGrade_eq, RowReference.method_direct D, ih]

def eliminatorType : Term d :=
  D.params.bind (.pi .zero D.motive
    (methods D (n := D.arity+1) (fun i => .var i.succ) (.var 0) D.ctors))

theorem eliminatorType_eq : eliminatorType D = D.eliminatorType := by
  rw [eliminatorType, Family.eliminatorType, methods_eq]

def rules := ((D.elim, D.primary) :: D.additional).map (Rule.mk D)

def block : List (Key d × Term d) :=
  (D.key, D.familyType) :: D.ctors.map (fun c => (c.key, constructorType D c)) ++
    (rules D).map (fun r => (r.key, eliminatorType r.scheme))

theorem block_eq : block D = D.entries := by
  simp only [block, constructorType_eq, eliminatorType_eq]
  rfl

end Generation

section Checks
variable (D : Family d)

def before (level : Fin d) {k} : Fields d b k → Bool
  | .result i => i.before level
  | .field _ a rest => Literal.inScope (earlier level) a && before level rest
  | .child _ i rest => i.before level && before level rest

theorem before_eq (level : Fin d) (fs : Fields d b k) :
    before level fs = fs.before level := by
  induction fs <;> simp only [before, Fields.before, *]

def annotations : Bool :=
  D.params.before D.key.level &&
  D.index.all (Literal.inScope (earlier D.key.level)) &&
  D.ctors.all (fun c => before D.key.level c.fields)

theorem annotations_eq : annotations D = D.annotations := by
  simp only [annotations, Family.annotations, before_eq]

def singleton : Bool :=
  match D.ctors with
  | [⟨_, .result _⟩] => true
  | _ => false

theorem singleton_eq : singleton D = D.singleton := rfl

def generate (manyName erasedName : Nat) : Option (Family d) :=
  let i := D.elim.level.val
  if h : i + 1 < d then
    let w : Key d := ⟨manyName, i+1, h⟩
    if singleton D then
      if e : i + 2 < d then
        some {D with primary := .one, additional := [(w,.many),(⟨erasedName,i+2,e⟩,.zero)]}
      else none
    else some {D with primary := .one, additional := [(w,.many)]}
  else none

theorem generate_eq (w z : Nat) : generate D w z = D.generate w z := rfl

def modesOK : Bool := decide ((rules D).map (fun r => (r.scrut, r.scheme.resultLevel))).Nodup
def erasedOK : Bool := (rules D).all fun r => r.scrut != .zero || singleton D

theorem modesOK_eq : modesOK D = D.modesOK := rfl
theorem erasedOK_eq : erasedOK D = D.erasedOK := rfl

def small (Γ : Context d) : Bool :=
  D.ctors.all fun c =>
    decide (Literal.infer (D.params.context Γ) (constructorBody D c) = some (.univ D.universeLevel))

theorem small_eq (Γ : Context d) : small D Γ = D.small Γ := by
  simp only [small, Family.small, constructorBody_eq]

end Checks

variable (ds : Families d)

def entries := ds.flatMap block

theorem entries_eq : entries ds = ds.entries := by
  rw [entries, Families.entries, funext block_eq]

def resolve (name : Nat) : Option (Fin d) :=
  ((entries ds).find? fun (key, _) => key.name == name).map (fun e => e.1.level)

theorem resolve_eq (name : Nat) : resolve ds name = ds.resolve name := by
  rw [resolve, Families.resolve, entries_eq]

def allocated : Bool :=
  decide ((entries ds).map (fun e => e.1.level.val) = List.range d) &&
  decide ((entries ds).map (fun e => e.1.name)).Nodup

theorem allocated_eq : allocated ds = ds.allocated := by
  rw [allocated, Families.allocated, entries_eq]

def types : Context d := fun i =>
  ((entries ds)[i.rev.val]?.map Prod.snd).getD (.univ 0)

theorem types_eq : types ds = ds.types := by
  unfold types Families.types
  rw [entries_eq]

/-- Duplicate levels are possible on raw input. Commit to the first
matching rule before testing whether its owner supplies a choice. -/
def choice (i : Fin d) : Option Choice :=
  ((ds.flatMap rules).find? (fun r => r.key.level.val == i.val)).bind fun r => group r.owner

theorem choice_eq (i : Fin d) : choice ds i = ds.signature.choice i := by
  simp only [choice, group_eq]
  rfl

def signature : Signature d where
  types := types ds
  choice := choice ds

theorem signature_eq : signature ds = ds.signature := by
  rewrite [signature, types_eq, funext (choice_eq ds)]
  rfl

def sorted (Γ : Context d) (i : Fin d) : Bool :=
  Literal.inScope (earlier (k := 0) i.rev) (Γ i) &&
  match Literal.infer Γ (Γ i) with
  | some (.univ _) => true
  | _ => false

def load : Bool := allocated ds && decide (∀ i, sorted (types ds) i = true)

theorem load_eq : load ds = ds.load := by
  rewrite [load, allocated_eq, types_eq]
  rfl

def admit : Bool :=
  load ds && ds.all (fun D => annotations D && erasedOK D && small D (types ds) && modesOK D)

theorem admit_eq : admit ds = ds.admit := by
  simp only [admit, Families.admit, load_eq, annotations_eq, erasedOK_eq, small_eq,
    types_eq, modesOK_eq]

end RowTable
