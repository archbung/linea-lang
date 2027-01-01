import Linea.Core.Mixed.Integration
import Linea.Core.Resolve
import Linea.Core.SpecializeReduction

/-! Interpret the universe labels of one resolved layout. Binding slots,
origins and grades stay fixed. Stable records the lookup facts needed
by the signature generator and compiler. -/
namespace Linea.Core.Mixed.Spec
variable {d k n : Nat} {b r : Bool} (f : Nat → Nat)

def ident (x : InstanceId) : InstanceId := ⟨x.origin, x.levels.map f⟩

def inst (a : Instance d) : Instance d := ⟨ident f a.id, Specialize.family f a.family⟩

def layer (L : Layer d k) : Layer d k :=
  ⟨ident f L.target, L.levelSlot, L.carrier, L.args.map (Term.levels f), L.selector.map (Term.levels f)⟩

def result {k} : Result d b k → Result d b k
  | .fixed a => .fixed (a.levels f)
  | .direct i => .direct (Specialize.index f i)
  | .layer L => .layer (layer f L)
  | .request q a rest => .request q (a.levels f) (result rest)

def method (m : Method d b k) : Method d b k := ⟨m.key, m.grade, result f m.result⟩

def introSlot (i : Intro d) : Intro d := ⟨i.key, f i.level⟩

def receiver : Receiver d → Receiver d
  | ⟨x,key,k,p,none,u,ms,r,is⟩ =>
    ⟨ident f x,key,k,Specialize.params f p,none,f u,ms.map (method f),r,is.map (introSlot f)⟩
  | ⟨x,key,k,p,some i,u,ms,r,is⟩ =>
    ⟨ident f x,key,k,Specialize.params f p,some (i.levels f),f u,ms.map (method f),r,is.map (introSlot f)⟩

def block : Block d → Block d
  | .data a => .data (inst f a)
  | .codata B => .codata (receiver f B)

def table (ds : Library d) : Library d := ds.map (block f)

def arm (a : Arm d) : Arm d := ⟨a.key,a.grades,a.arity,a.body.levels f⟩

def code (c : Code d) : Code d := ⟨c.key,c.grade,c.grades,c.arms.map (arm f)⟩

abbrev args (xs : Dispatch.Args n) := Specialize.args f xs

def reply {k} : Reply d b k → Reply d b k
  | .direct i => .direct (Specialize.index f i)
  | .bind q a p => .bind q (a.levels f) (reply p)

def row {k} : ResponseRow d r b k → ResponseRow d r b k
  | .result i => .result (Specialize.index f i)
  | .field q a xs => .field q (a.levels f) (row xs)
  | .child q p xs => .child q (reply f p) (row xs)

structure Stable (cat : Catalog d) : Prop where
  zero : f 0 = 0
  resolveAt : ∀ {x D}, resolve cat x = some D →
    resolve (cat.map (inst f)) (ident f x) = some (Specialize.family f D)
  modeAt : ∀ {D u r}, D ∈ cat.map Instance.family → linearMode D u = some r →
    linearMode (Specialize.family f D) (f u) = some (Specialize.rule f r)

theorem resolve_mem {cat : Catalog d} {x D} (h : resolve cat x = some D) :
    D ∈ cat.map Instance.family := by
  obtain ⟨_,hit,rfl⟩ := Option.map_eq_some_iff.mp h
  exact List.mem_map_of_mem (List.mem_of_find?_eq_some hit)

theorem source (L : Layer d k) (v : Nat) :
    (layer f L).source (f v) = ident f (L.source v) := by
  simp only [Layer.source,layer,ident,List.map_set]

theorem catalog_table (ds : Library d) :
    catalog (table f ds) = (catalog ds).map (inst f) := by
  induction ds with
  | nil => rfl
  | cons a ds ih =>
    unfold catalog table at *
    cases a <;> simp only [List.map_cons, block, List.filterMap_cons, ih]

@[simp] theorem family_univ (D : Family d) :
    (Specialize.family f D).universeLevel = f D.universeLevel := by
  obtain ⟨_,_,_,i,_,_,_,_,_⟩ := D
  cases i <;> rfl

@[simp] theorem family_key (D : Family d) : (Specialize.family f D).key = D.key := by
  obtain ⟨_,_,_,i,_,_,_,_,_⟩ := D
  cases i <;> rfl

end Linea.Core.Mixed.Spec
