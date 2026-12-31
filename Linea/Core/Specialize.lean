import Linea.Core.Admission

/-! Interpret numeric universe labels in a declaration template.
This operation leaves the declaration slots, local binders and grades
in place. The input template need not be an admitted concrete library. -/
namespace Linea.Core

variable {n m d k : Nat} {b : Bool}

def Term.levels (f : Nat → Nat) {n : Nat} : Term n → Term n
  | .var i => .var i
  | .univ i => .univ (f i)
  | .pi q a t => .pi q (levels f a) (levels f t)
  | .lam q a t => .lam q (levels f a) (levels f t)
  | .app q t x => .app q (levels f t) (levels f x)

namespace Specialize
variable (f : Nat → Nat)

theorem rename (t : Term n) (r : Ren n m) :
    (t.rename r).levels f = (t.levels f).rename r := by
  induction t generalizing m <;> simp only [Term.rename,Term.levels, *]

theorem weaken (t : Term n) : t.weaken.levels f = (t.levels f).weaken :=
  rename f t _

def images (s : Subst n m) : Subst n m := fun i => (s i).levels f

theorem lift (s : Subst n m) : images f s.lift = (images f s).lift := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact weaken f (s i)

theorem subst (t : Term n) (s : Subst n m) :
    (t.subst s).levels f = (t.levels f).subst (images f s) := by
  induction t generalizing m <;> simp only [Term.subst,Term.levels, *,lift] <;> rfl

theorem instantiate (t : Term (n+1)) (x : Term n) :
    (t.instantiate x).levels f = (t.levels f).instantiate (x.levels f) := by
  rw [Term.instantiate,subst,Term.instantiate]
  congr 1
  funext i
  cases i using Fin.cases <;> rfl

theorem scope (ok : Fin n → Bool) (t : Term n) :
    Literal.inScope ok (t.levels f) = Literal.inScope ok t := by
  induction t <;> simp only [Term.levels,Literal.inScope, *]

def params {k : Nat} : Parameters d k → Parameters d k
  | .nil => .nil
  | .snoc p a => .snoc (params p) (a.levels f)

def index : Index d b k → Index d b k
  | .none => .none
  | .atTerm i => .atTerm (i.levels f)

def fields {k : Nat} : Fields d b k → Fields d b k
  | .result i => .result (index f i)
  | .field q a rest => .field q (a.levels f) (fields rest)
  | .child q i rest => .child q (index f i) (fields rest)

def ctor (c : Constructor d b k) : Constructor d b k := ⟨c.key, fields f c.fields⟩
def mode (m : ElimMode) : ElimMode := ⟨m.grade,m.result.map f⟩
def slot (s : Key d × ElimMode) := (s.1,mode f s.2)

def family : Family d → Family d
  | ⟨a,k,p,none,u,cs,r,l,more⟩ =>
    ⟨a,k,params f p,none,f u,cs.map (ctor f),r,mode f l,more.map (slot f)⟩
  | ⟨a,k,p,some i,u,cs,r,l,more⟩ =>
    ⟨a,k,params f p,some (i.levels f),f u,cs.map (ctor f),r,mode f l,more.map (slot f)⟩

def rule (r : Rule d) : Rule d := ⟨family f r.owner,slot f r.slot⟩

theorem rules (D : Family d) :
    (family f D).rules = D.rules.map (rule f) := by
  cases D with
  | mk key k p i u cs r l more =>
    cases i <;> simp only [Family.rules,family,List.map_cons,List.map_map,Function.comp_def] <;> rfl

theorem scheme (r : Rule d) : (rule f r).scheme = family f r.scheme := by
  obtain ⟨⟨_,_,_,i,_,_,_,_,_⟩,_⟩ := r
  cases i <;> rfl

theorem resultLevel (D : Family d) :
    (family f D).resultLevel = f D.resultLevel := by
  obtain ⟨_,_,_,i,_,_,_,⟨_,v⟩,_⟩ := D
  cases i <;> cases v <;> rfl

theorem bind (p : Parameters d k) (x : Term (d+k)) :
    (p.bind x).levels f = (params f p).bind (x.levels f) := by
  induction p with
  | nil => rfl
  | snoc p a ih => rw [Parameters.bind,ih,Term.levels,params,Parameters.bind]

theorem applyParams (p : Parameters d k) (t : Term (d+n)) (u : Fin k → Term (d+n)) :
    (p.applyTo t u).levels f =
      (params f p).applyTo (t.levels f) (fun i => (u i).levels f) := by
  induction p with
  | nil => rfl
  | snoc p a ih => rw [Parameters.applyTo,Term.levels,ih,params,Parameters.applyTo]

theorem head (D : Family d) (key : Key d) :
    (D.head key).levels f = (params f D.params).applyTo key.term (fun i => .var (Slot.loc i)) := by
  rw [Family.head,applyParams]
  rfl

theorem applyIndex (i : Index d b k) (x : Term (d+n)) (s : Subst (d+k) (d+n)) :
    (i.applyTo x s).levels f = (index f i).applyTo (x.levels f) (images f s) := by
  cases i <;> simp only [Index.applyTo,Term.levels,subst,index]

theorem body (fs : Fields d b k) (x : Term (d+k)) :
    (fs.ctor x).levels f = (fields f fs).ctor (x.levels f) := by
  induction fs with
  | result i => rw [Fields.ctor,applyIndex,fields,Fields.ctor]; rfl
  | field _ _ _ ih => rw [Fields.ctor,Term.levels,ih,weaken,fields,Fields.ctor]
  | child _ i _ ih =>
    rw [Fields.ctor,Term.levels,ih,weaken,applyIndex,fields,Fields.ctor]
    rfl

theorem method {D E : Family d} (l : E.scrut = D.scrut)
    (fs : Fields d b k) (x P c : Term (d+n)) (s : Subst (d+k) (d+n)) :
    (D.method x P c s fs).levels f =
      E.method (x.levels f) (P.levels f) (c.levels f) (images f s) (fields f fs) := by
  induction fs generalizing n with
  | result i => rw [Family.method,Term.levels,applyIndex,fields,Family.method]
  | field _ _ _ ih | child _ _ _ ih =>
    simp only [Family.method,Term.levels,weaken,subst,ih,lift,fields,Family.childGrade,
      Family.fieldGrade,l,applyIndex]

theorem recursive (fs : Fields d b k) : (fields f fs).recursive = fs.recursive := by
  induction fs <;> simp_all only [fields,Fields.recursive]

theorem methodGrade (D : Family d) : (family f D).methodGrade = D.methodGrade := by
  cases D with
  | mk key k p i u cs r l more =>
    cases i <;> simp only [family,Family.methodGrade,Family.recursive,List.any_map,
      Function.comp_def,ctor,recursive] <;> rfl

theorem methods (D : Family d) :
    ∃ g : D.Ctor → (family f D).Ctor, (family f D).ctors = D.ctors.map g ∧
      ∀ (cs : List D.Ctor) (s : Subst (d+D.arity) (d+n)) (P : Term (d+n)),
        (D.methods s P cs).levels f =
        (family f D).methods (n := n) (fun i =>
          (images f s) (i.cast (by
            cases D with | mk _ _ _ ix _ _ _ _ more => cases ix <;> rfl))) (P.levels f) (cs.map g) := by
  have l : (family f D).scrut = D.scrut := by
    cases D with | mk _ _ _ i _ _ _ _ more => cases i <;> rfl
  have mg := methodGrade f D
  cases D with
  | mk key k a i u ct r live more =>
    cases i <;> refine ⟨ctor f,rfl,?_⟩ <;> intro cs s P <;> induction cs with
    | nil =>
      simp only [Family.methods,Family.result,family,Term.levels,weaken,subst,head,List.map_nil]
      all_goals rfl
    | cons c cs ih =>
      rw (config := {transparency := .default}) [Family.methods,Term.levels,weaken,ih,Family.methods,mg,
        method f l,subst,subst,head,head]
      rfl

theorem eliminator (D : Family d) :
    D.eliminatorType.levels f = (family f D).eliminatorType := by
  obtain ⟨g,r,t⟩ := methods (n := D.arity+1) f D
  have w := t D.ctors (fun i => .var i.succ) (.var 0)
  rw [← r] at w
  rw [Family.eliminatorType,bind,Term.levels,w]
  cases D with
  | mk key k a i u ct r live more =>
    obtain ⟨_,v⟩ := live
    cases v <;> cases i <;> simp only [Family.eliminatorType,Family.motive,Term.levels,weaken,head,
      family] <;> rfl

theorem entries (D : Family d) :
    (family f D).entries = D.entries.map (fun a => (a.1,a.2.levels f)) := by
  rw [Family.entries,Family.entries,List.map_append,rules,List.map_map]
  congr 1
  rotate_left
  · rw [List.map_map]
    apply List.map_congr_left
    intro r _
    simp only [Function.comp_apply,Rule.entry,scheme,eliminator]
    rfl
  cases D with
  | mk key k a i u cs r live more =>
    cases i <;>
      simp only [family,List.map_cons,List.map_map,
        Function.comp_def,Family.familyType,bind,Term.levels,Family.constructorType,
        Family.constructorBody,body,head,ctor] <;> rfl
end Specialize
end Linea.Core
