import Linea.Modules.Assembly
import Linea.Surface.Universes

/-! The standard library has one ordered module manifest. Keep the original
qualified imports when checking the module interfaces at arbitrary levels. Open
those same imports in the declarations used for arbitrary-level clients. -/
namespace Linea.Prelude
open Surface Surface.Universes
local instance : BEq String := ⟨fun a b => decide (a = b)⟩

def sources : List Modules.Input := [
  ⟨"Prelude/Foundation.linea", (include_str "../Prelude/Foundation.linea").toUTF8⟩,
  ⟨"Prelude/Nat.linea", (include_str "../Prelude/Nat.linea").toUTF8⟩,
  ⟨"Prelude/Sigma.linea", (include_str "../Prelude/Sigma.linea").toUTF8⟩,
  ⟨"Prelude/Equality.linea", (include_str "../Prelude/Equality.linea").toUTF8⟩,
  ⟨"Prelude/Reusable.linea", (include_str "../Prelude/Reusable.linea").toUTF8⟩,
  ⟨"Prelude/List.linea", (include_str "../Prelude/List.linea").toUTF8⟩,
  ⟨"Prelude/Vector.linea", (include_str "../Prelude/Vector.linea").toUTF8⟩,
  ⟨"Prelude/Fin.linea", (include_str "../Prelude/Fin.linea").toUTF8⟩,
  ⟨"Prelude/Tree.linea", (include_str "../Prelude/Tree.linea").toUTF8⟩,
  ⟨"Prelude/Pair.linea", (include_str "../Prelude/Pair.linea").toUTF8⟩,
  ⟨"Prelude/Fold.linea", (include_str "../Prelude/Fold.linea").toUTF8⟩
]

-- The public manifest uses transparent imports with explicit aliases.
-- Modules.linked checks the corresponding qualified uses in each file.
private def unqualify (aliases : List String) : Row → Row
  | x :: ⟨".",s⟩ :: rest =>
    if aliases.contains x.text then unqualify aliases rest
    else x :: ⟨".",s⟩ :: unqualify aliases rest
  | x :: rest => x :: unqualify aliases rest
  | [] => []

private def splitRows (ts : Row) : List Row := Id.run do
  let mut groups := []
  for t in ts do
    match groups with
    | (x :: xs) :: tail =>
      if x.site.line == t.site.line then groups := (t :: x :: xs) :: tail
      else groups := [t] :: groups
    | _ => groups := [[t]]
  return groups.reverse.map List.reverse

private def projectFile (input : Modules.Input) (prior : List Decl) :
    Except Error (List Decl) := do
  let (_,rows) ← (ModuleSyntax.rows input.bytes).mapError Error.invalid
  let (imports,items) := rows.span fun row => row.head?.any (·.text == "import")
  let aliases ← imports.mapM fun row => do
    let x :: ⟨"as",_⟩ :: _ := row.reverse
      | throw (failure .grammar (row.head?.map Token.site |>.getD default) "expected a prelude import alias")
    pure x.text
  let ds ← declarationsOfBlocks (items.map splitRows) prior
  return prior ++ (ds.drop prior.length).map fun d =>
    {d with rows := d.rows.map (unqualify aliases), prelude := true}

/-- Present the checked modules to clients without their import aliases. -/
def project (files : List Modules.Input) : Except Modules.Issue (List Decl) := do
  let mut ds := []
  for file in files do
    ds ← (projectFile file ds).mapError fun e => Modules.Issue.mk file e
  return ds

def declarations := project sources

end Linea.Prelude
