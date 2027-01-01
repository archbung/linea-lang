import Linea.Core.Mixed.SpecAlias
import Linea.Core.Mixed.SpecCompile
import Linea.Core.Mixed.SpecDefinition
import Linea.Core.Mixed.SpecValidation

/-! A mixed plan chooses the slot layout before interpreting its level
labels. `Plan.instantiate` gives admission and checked definitions for
every assignment. `Plan.certify` also exposes the lookup, compilation
and alias facts about the selected layout. -/
namespace Linea.Core.Mixed.Spec
open Scheme (Labels Val assign Apart Equalities Valid Definition)
variable {p : Nat}

structure Emission where
  size : Nat
  ds : Library size
  defs : List (Definition size)

def Emission.valid (x : Emission) :=
  Mixed.admit x.ds = true ∧ ∀ e ∈ x.defs, Mixed.Checked x.ds .empty e.term e.type Budget.empty

structure Layout (p : Nat) where
  size : Nat
  labels : Labels p
  ds : Library size
  defs : List (Definition size)
  bindings : List (Binding p size) := []

def Layout.emit (b : Layout p) (ρ : Val p) : Emission :=
  let f := assign b.labels ρ
  ⟨b.size, table f b.ds, b.defs.map fun e => ⟨e.term.levels f, e.type.levels f⟩⟩

def Layout.check (b : Layout p) (xs : Apart p) (fuel : Nat) (es : Equalities p := []) : Bool :=
  validate b.labels xs es b.ds && checkBindings b.labels xs es b.ds b.bindings &&
    b.defs.all (checkDef b.labels b.ds fuel)

/-- The source program belongs to the selected leaf. Its numeric
labels need not make that leaf admissible before specialization. -/
structure Layout.Certified (b : Layout p) (ρ : Val p) : Prop where
  valid : (b.emit ρ).valid
  stable : Stable (assign b.labels ρ) (catalog b.ds)
  types_eq : types (table (assign b.labels ρ) b.ds) =
    fun i => (types b.ds i).levels (assign b.labels ρ)
  compiled : ∃ prog, compile (catalog b.ds) b.ds = some prog ∧
    compile (catalog (b.emit ρ).ds) (b.emit ρ).ds = some (prog.map (code (assign b.labels ρ)))
  bindings : BindingsValid b.labels ρ b.ds b.bindings

theorem Layout.soundUnder {b : Layout p} {xs : Apart p} {es : Equalities p}
    {ρ : Val p} {fuel : Nat} (facts : es.Hold ρ) (apartOK : Valid xs ρ)
    (ok : b.check xs fuel es = true) : b.Certified ρ := by
  rw [check, Bool.and_eq_true, Bool.and_eq_true] at ok
  obtain ⟨⟨validated, aliases⟩, defs⟩ := ok
  obtain ⟨good, stable, ty, bodies⟩ := validate_sound facts apartOK validated
  refine ⟨⟨good, ?_⟩, stable, ty, ?_, checkBindings_sound facts apartOK aliases⟩
  · intro e he
    obtain ⟨defn, mem, rfl⟩ := List.mem_map.mp he
    exact soundDef ρ good ty (List.all_eq_true.mp defs defn mem)
  · obtain ⟨prog, compiled⟩ := Option.isSome_iff_exists.mp bodies
    refine ⟨prog, compiled, ?_⟩
    simp only [emit, catalog_table]
    exact compile_map stable compiled

abbrev Plan (p : Nat) := Scheme.Choice p (Layout p)

namespace Plan

def emit (ρ : Val p) (q : Plan p) : Emission := (q.run ρ).emit ρ

/-- A failed leaf can be unreachable if its path requires a pair to be
both equal and distinct. Check that contradiction symbolically. -/
private def visit (fuel : Nat) (xs : Apart p) (es : Equalities p) : Plan p → Bool
  | .pure b => b.check xs fuel es || xs.any fun e => es.equal e.1 e.2
  | .branch u v l r => visit fuel xs ((u,v)::es) l && visit fuel ((u,v)::xs) es r

def check (fuel : Nat) (xs : Apart p) (q : Plan p) := visit fuel xs [] q

private theorem visit_sound {q : Plan p} {xs : Apart p} {es : Equalities p}
    {ρ : Val p} {fuel : Nat} (facts : es.Hold ρ)
    (h : Valid xs ρ) (ok : visit fuel xs es q = true) : (q.run ρ).Certified ρ := by
  induction q generalizing xs es with
  | pure b =>
    rw [visit, Bool.or_eq_true] at ok
    rcases ok with valid | impossible
    · exact Layout.soundUnder facts h valid
    · obtain ⟨e, mem, eq⟩ := List.any_eq_true.mp impossible
      exact (h e mem (Equalities.equal_sound facts eq)).elim
  | branch u v l r same different =>
    rw [visit, Bool.and_eq_true] at ok
    rw [Scheme.Choice.run]
    split
    · rename_i eq
      apply same _ h ok.1
      intro pair mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact eq
      · exact facts _ old
    · rename_i ne
      apply different facts _ ok.2
      intro pair mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact ne
      · exact h _ old

theorem sound {q : Plan p} {xs : Apart p} {ρ : Val p} {fuel : Nat}
    (h : Valid xs ρ) (ok : q.check fuel xs = true) : (q.run ρ).Certified ρ :=
  visit_sound (es := []) (by intro _ m; cases m) h ok

theorem certify {q : Plan p} {fuel : Nat} (ok : q.check fuel [] = true) (ρ : Val p) :
    (q.run ρ).Certified ρ :=
  sound (by intro x hx; cases hx) ok

theorem instantiate {q : Plan p} {fuel : Nat} (ok : q.check fuel [] = true) (ρ : Val p) :
    (q.emit ρ).valid :=
  (certify ok ρ).valid

end Plan
end Linea.Core.Mixed.Spec
