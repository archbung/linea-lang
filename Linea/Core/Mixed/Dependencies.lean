import Linea.Core.Mixed.Mark

/-! Resolve a complete tuple for each seed. A successor reuses its
enclosing introduction without adding any further demands. -/
namespace Linea.Core.Mixed
variable {d k : Nat} {b : Bool}

structure Demand where
  target : InstanceId
  source : InstanceId
  carrier : Nat
  deriving DecidableEq

def Result.demand (v : Nat) {k : Nat} : Result d b k → Option Demand
  | .request _ _ more => more.demand v
  | .layer L => some ⟨L.target,L.source v,L.carrier⟩
  | _ => none

def demands (D : Receiver d) : List Demand :=
  (D.intros.flatMap fun i => D.methods.filterMap fun m => m.result.demand i.level).eraseDups

def resolveDemand (cat : Catalog d) (a : Demand) : Option (Rule d × Rule d) := do
  let T ← resolve cat a.target
  let S ← resolve cat a.source
  return (← linearMode S T.universeLevel, ← linearMode T T.universeLevel)

def demandOK (cat : Catalog d) (boundary : Fin d) (a : Demand) : Bool :=
  match resolveDemand cat a with
  | none => false
  | some (s,t) =>
    [s.owner,t.owner].all fun D =>
      D.entries.all (fun e => decide (e.1.level.val < boundary.val)) &&
      D.modesOK && D.annotations

def layerOK (cat : Catalog d) (boundary : Fin d) (b : Bool)
    (u : Nat) (is : List (Intro d)) (L : Layer d k) : Bool :=
  match resolve cat L.target with
  | none => false
  | some T =>
    L.target.levels[L.levelSlot]? == some u &&
    L.args.length + 1 == T.arity && L.selector.isSome == T.index.isSome &&
    L.args.all (Literal.inScope (earlier boundary)) &&
    L.selector.all (Literal.inScope (earlier boundary)) &&
    is.all fun i =>
      match resolve cat (L.source i.level) with
      | none => false
      | some S => aligned b L.carrier S T i.level u

def resultOK (cat : Catalog d) (boundary : Fin d)
    (u : Nat) (is : List (Intro d)) {k : Nat} : Result d b k → Bool
  | .fixed a => Literal.inScope (earlier boundary) a
  | .direct i => i.before boundary
  | .request _ a r => Literal.inScope (earlier boundary) a && resultOK cat boundary u is r
  | .layer L => layerOK cat boundary b u is L

def receiverOK (cat : Catalog d) (D : Receiver d) : Bool :=
  !D.methods.isEmpty && !D.intros.isEmpty &&
  decide (D.intros.map Intro.level).Nodup &&
  D.params.before D.key.level && D.index.all (Literal.inScope (earlier D.key.level)) &&
  (demands D).all (demandOK cat D.key.level) &&
  D.methods.all fun m =>
    m.grade != .zero && resultOK cat D.key.level D.level D.intros m.result

theorem demand_resolved {cat : Catalog d} {D : Receiver d} (ok : receiverOK cat D = true)
    {a : Demand} (ha : a ∈ demands D) :
    ∃ s t, resolveDemand cat a = some (s,t) ∧
      ∀ F ∈ [s.owner,t.owner], ∀ e ∈ F.entries, e.1.level.val < D.key.level.val := by
  simp only [receiverOK, Bool.and_eq_true, List.all_eq_true] at ok
  have h := ok.1.2 a ha
  unfold demandOK at h
  split at h
  · contradiction
  next s t eq =>
    refine ⟨s,t,eq,?_⟩
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    exact fun F hF => (h F hF).1.1

end Linea.Core.Mixed
