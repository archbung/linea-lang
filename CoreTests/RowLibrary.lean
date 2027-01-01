import CoreTests.RowReference
import Linea.Core.Admission

/-! Round trip the complete raw library, preserving the order of
constructors, modes and blocks even when their slots collide. -/
namespace RowReference
open Linea.Core
variable {d : Nat}

structure OriginalBlock (d : Nat) where
  key : Key d
  arity : Nat
  params : Parameters d arity
  index : Option (Term (d+arity))
  universeLevel : Nat
  ctors : List (Key d × Original d index.isSome arity)
  elim : Key d
  primary : ElimMode
  additional : List (Key d × ElimMode)

def migrate (D : OriginalBlock d) : Family d :=
  ⟨D.key, D.arity, D.params, D.index, D.universeLevel,
   D.ctors.map (fun c => ⟨c.1, toRow c.2⟩), D.elim, D.primary, D.additional⟩

def recover (D : Family d) : OriginalBlock d :=
  ⟨D.key, D.arity, D.params, D.index, D.universeLevel,
   D.ctors.map (fun c => (c.key, ofRow c.fields)), D.elim, D.primary, D.additional⟩

theorem recover_migrate (D : OriginalBlock d) : recover (migrate D) = D := by
  simp only [recover, migrate, List.map_map, Function.comp_def, ofRow_toRow]
  congr 1
  exact List.map_id _

theorem migrate_recover (D : Family d) : migrate (recover D) = D := by
  simp only [migrate, recover, List.map_map, Function.comp_def, toRow_ofRow]
  congr 1
  exact List.map_id _

theorem raw_roundtrip (ds : List (OriginalBlock d)) :
    (ds.map migrate).map recover = ds := by
  simp only [List.map_map, Function.comp_def, recover_migrate]
  exact List.map_id _

theorem library_roundtrip (ds : Families d) :
    (ds.map recover).map migrate = ds := by
  simp only [List.map_map, Function.comp_def, migrate_recover]
  exact List.map_id _

end RowReference
