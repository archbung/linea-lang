import Linea.Core.Mixed.MapGraphRows
import Linea.Core.Mixed.LayerTypedSpine
import Linea.Core.Semantics.Stability

/-! An observation layer applies the earlier family to its actual
parameters and selector. This equation holds on arbitrary graphs. -/
namespace Linea.Core.Mixed.Real
open Semantics Domain Operations

variable {d k n : Nat} {b : Bool} {s : Subst (d+k) (d+n)}

def layerId (l : Layer d k) : Option Nat → InstanceId
  | none => l.target
  | some v => l.source v

def layerCode (cat : Catalog d) (source : Option Nat) (l : Layer d k)
    (e : Val (d+k)) (X : D) : D :=
  match resolve cat (layerId l source) with
  | none => atom (.u 0)
  | some F =>
    let h := feed (e (Slot.decl F.key.level)) (MapGraph.actuals l e X)
    match l.selector with
    | none => h
    | some j => app h (den j e)

theorem layerCode_eq (hs : Fixed s) (e : Val (d+n)) (X : Term (d+n))
    (l : Layer d k) (cat : Catalog d) (source : Option Nat) :
    den (resultType cat source X s (.layer (indexed := b) l)) e =
      layerCode cat source l (fun j => den (s j) e) (den X e) := by
  have values : vals e (l.actuals s X) = MapGraph.actuals l (fun j => den (s j) e) (den X e) := by
    simp only [vals, Layer.actuals, MapGraph.actuals, List.map_append, List.map_take, List.map_drop,
      List.map_cons, List.map_nil, List.map_map, Function.comp_def, Operations.subst]
  cases source <;> simp only [resultType, layerCode, layerId] <;> split
  all_goals try (rename_i h; rw [h]; rfl)
  all_goals
    rename_i F h
    rw [h]
    unfold Layer.apply
    cases l.selector <;> simp only [den,feedArgs,Key.term,values,Operations.subst] <;>
      rw [hs F.key.level] <;> rfl

theorem layerCode_cont (cat : Catalog d) (source : Option Nat) (l : Layer d k)
    {e : D → Val (d+k)} {X : D → D} (he : Vary e) (hX : Cont X) :
    Cont fun t => layerCode cat source l (e t) (X t) := by
  have h := cont (resultType (n := k+1) cat source (.var 0)
    (fun i => .var i.succ) (.layer (indexed := false) l)) (he.more hX)
  have hs : Fixed (d := d) (n := k) (m := k+1) (fun i => .var i.succ) := by
    intro j
    rw [Slot.decl_succ]
    rfl
  simp only [layerCode_eq hs] at h
  exact h

end Linea.Core.Mixed.Real
