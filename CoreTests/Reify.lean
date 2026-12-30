import Lean
import Linea.Core.Syntax

/-! Quote only the five syntax constructors. This keeps the parser and
elaborator out of kernel evaluation. Clients independently compare the
quoted terms to the loaded source and recheck them with the Core checker. -/
namespace Tests.Reify
open Lean Linea.Core

private def grade : Grade → Expr
  | .zero => mkConst ``Grade.zero
  | .one => mkConst ``Grade.one
  | .many => mkConst ``Grade.many

def encode {n : Nat} : Linea.Core.Term n → Expr
  | .var i => mkApp2 (mkConst ``Linea.Core.Term.var) (toExpr n) (toExpr i)
  | .univ j => mkApp2 (mkConst ``Linea.Core.Term.univ) (toExpr n) (toExpr j)
  | .lam q a b => mkApp4 (mkConst ``Linea.Core.Term.lam) (toExpr n) (grade q) (encode a) (encode b)
  | .pi q a b => mkApp4 (mkConst ``Linea.Core.Term.pi) (toExpr n) (grade q) (encode a) (encode b)
  | .app q f x => mkApp4 (mkConst ``Linea.Core.Term.app) (toExpr n) (grade q) (encode f) (encode x)

/-- Generate a safe definition, leaving every typing obligation to Lean. -/
def defineTerm {n : Nat} (name : Name) (t : Linea.Core.Term n) : Declaration :=
  .defnDecl {
    name, levelParams := [], type := mkApp (mkConst ``Linea.Core.Term) (toExpr n)
    value := encode t, hints := .regular 1, safety := .safe }

end Tests.Reify
