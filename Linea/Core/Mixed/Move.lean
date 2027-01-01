import Linea.Core.Mixed.Compile

/-! Relocate an entire declaration prefix. Local slots count back
from the newest binder. Declaration levels and instance tuples stay
fixed even when their de Bruijn indices change. -/
namespace Linea.Core.Mixed
variable {d e k : Nat} {b : Bool} (h : d ≤ e)

def Layer.grow (L : Layer d k) : Layer e k :=
  ⟨L.target, L.levelSlot, L.carrier, L.args.map (Term.grow h), L.selector.map (Term.grow h)⟩

def Result.grow {k} : Result d b k → Result e b k
  | .fixed a => .fixed (a.grow h)
  | .direct i => .direct (i.grow h)
  | .layer L => .layer (L.grow h)
  | .request q a rest => .request q (a.grow h) (grow rest)

def Method.grow (m : Method d b k) : Method e b k :=
  ⟨m.key.grow h, m.grade, m.result.grow h⟩

def Intro.grow (i : Intro d) : Intro e := ⟨i.key.grow h, i.level⟩

def Receiver.grow : Receiver d → Receiver e
  | ⟨id,key,k,p,none,u,ms,r,is⟩ =>
    ⟨id,key.grow h,k,p.grow h,none,u,ms.map (Method.grow h),r.grow h,is.map (Intro.grow h)⟩
  | ⟨id,key,k,p,some i,u,ms,r,is⟩ =>
    ⟨id,key.grow h,k,p.grow h,some (i.grow h),u,ms.map (Method.grow h),r.grow h,is.map (Intro.grow h)⟩

def Instance.grow (a : Instance d) : Instance e := ⟨a.id, a.family.grow h⟩

def Block.grow : Block d → Block e
  | .data a => .data (a.grow h)
  | .codata B => .codata (B.grow h)

def relocate (ds : Library d) : Library e := ds.map (Block.grow h)

theorem catalog_relocate (ds : Library d) :
    catalog (relocate h ds) = (catalog ds).map (Instance.grow h) := by
  induction ds with
  | nil => rfl
  | cons a ds ih =>
    unfold catalog relocate at *
    cases a <;> simp only [List.map_cons, Block.grow, List.filterMap_cons, ih]

theorem resolve_grow (cat : Catalog d) (extra : Catalog e) (id : InstanceId)
    {D : Family d} (ok : resolve cat id = some D) :
    resolve (cat.map (Instance.grow h) ++ extra) id = some (D.grow h) := by
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [resolve, List.find?_append, List.find?_map]
  change (Option.or ((cat.find? (fun i => decide (i.id = id))).map (Instance.grow h))
    (extra.find? (fun i => decide (i.id = id)))).map Instance.family = _
  rw [ha]
  rfl

theorem linearMode_grow (D : Family d) (u : Nat) :
    linearMode (D.grow h) u = (linearMode D u).map (Rule.grow h) := by
  rw [linearMode, Family.grow_rules, List.find?_map]
  have mode (r : Rule d) : (r.grow h).scheme.resultLevel = r.scheme.resultLevel := by
    rw [Rule.grow_scheme]
    generalize r.scheme = S
    obtain ⟨_,_,_,i,_,_,_,_,_⟩ := S
    cases i <;> rfl
  simp only [Function.comp_def, mode]
  rfl

end Linea.Core.Mixed
