import Linea.Surface

namespace SurfaceTests
open Linea.Core Linea.Surface

-- Exercise external names distinct from declaration levels.
private def natFamily : Family 4 :=
  ⟨⟨21, 0⟩, 0, .nil, none, 0, [⟨⟨37, 1⟩, .result .none⟩,
    ⟨⟨45, 2⟩, .child .one .none (.result .none)⟩], ⟨60, 3⟩, .one, []⟩

private def env : Environment 4 :=
  { library := Library.ofFamilies [natFamily], names := [("Nat",21), ("Zero",37), ("Succ",45)] }

private def translates (src : String) (term ty : Term 4) (sig : Option String := none) : Bool :=
  match check env src sig with
  | .ok result => result.term == term && result.type == ty
  | .error _ => false

private def rejects (src : String) (sig : Option String := none) : Bool :=
  match check env src sig with
  | .error (.invalid _) => true
  | _ => false

private def nat : Term 4 := .var 3
private def zero : Term 4 := .var 2
private def poly : Term 4 := .pi .zero (.univ 0) (.pi .one (.var 0) (.var 1))
private def identity : Term 4 := .lam .zero (.univ 0) (.lam .one (.var 0) (.var 0))
private def signature := "(%0 A : Type) -> %1 A -> A"

-- Discarding the name must still shift both the outer variable and its type.
#guard translates "\\x _ -> x"
  (.lam .one nat (.lam .many nat.weaken (.var 1)))
  (.pi .one nat (.pi .many nat.weaken nat.weaken.weaken)) "%1 Nat -> Nat -> Nat"
#guard translates "\\A x (_ : A) -> x"
  (.lam .zero (.univ 0) (.lam .one (.var 0) (.lam .many (.var 1) (.var 1))))
  (.pi .zero (.univ 0) (.pi .one (.var 0) (.pi .many (.var 1) (.var 2))))
  "(%0 A : Type) -> %1 A -> (_ : A) -> A"
#guard translates "\\(%0 _ : Nat) -> Zero"
  (.lam .zero nat zero.weaken) (.pi .zero nat nat.weaken)
#guard translates "\\_ -> Zero" (.lam .many nat zero.weaken) (.pi .many nat nat.weaken)
  "Nat -> Nat"
#guard translates "\\_ -> Zero" (.lam .zero nat zero.weaken) (.pi .zero nat nat.weaken)
  "%0 Nat -> Nat"
#guard translates "(\\_ -> Zero) Zero" (.app .zero (.lam .zero nat zero.weaken) zero) nat
#guard translates "\\_x -> _x" (.lam .one nat (.var 0)) (.pi .one nat nat.weaken)
  "%1 Nat -> Nat"
#guard match parse "(%0 _ : Type) -> Nat" with
  | .ok (.pi s none .zero ..) => decide (s = Span.mk 1 5 1)
  | _ => false

-- Even an external environment that supplies a binding for "_" cannot resolve it.
#guard match check {env with names := ("_",37) :: env.names} "_" with
  | .error (.invalid d) => decide (d.category = .scope ∧ d.site = Span.mk 1 1 1)
  | _ => false

#guard match checkFile env ("f : Nat -> Nat -> Nat\nf _ _ = Zero\n" ++
    "_ : Nat\n_ = f Zero Zero\n_ : Nat\n_ = Zero\n" ++
    "g : Nat -> Nat -> Nat\ng = \\_ _ -> Zero") with
  | .ok [("f",f), ("g",g)] =>
    f.term == .lam .many nat (.lam .many nat.weaken zero.weaken.weaken) &&
      g.term == f.term && g.type == f.type
  | _ => false

#guard translates "\\A x -> x" identity poly signature
#guard translates "\\B y -> y" identity poly signature
#guard translates "\\(%0 A : Type) (%1 x : A) -> x" identity poly
#guard translates "\\(A : Type) (x : A) -> x" identity poly
#guard translates "(\\(%0 A : Type) (%1 x : A) -> x) Nat Zero"
  (.app .one (.app .zero identity nat) zero) nat
#guard translates "(\\x -> x) Zero" (.app .one (.lam .one nat (.var 0)) zero) nat
#guard translates "(\\x -> Zero) Zero" (.app .zero (.lam .zero nat zero.weaken) zero) nat
#guard translates "(\\x y -> x) Zero Zero"
  (.app .zero (.app .one (.lam .one nat (.lam .zero nat.weaken (.var 1))) zero) zero) nat
#guard translates "(\\x -> Succ x) Zero"
  (.app .one (.lam .one nat (.app .one (.var 2) (.var 0))) zero) nat

-- An expected unrestricted arrow wins over the minimum demand.
#guard translates "\\x -> x" (.lam .many nat (.var 0)) (.pi .many nat nat.weaken) "Nat -> Nat"
#guard translates "\\x -> x" (.lam .many nat (.var 0)) (.pi .many nat nat.weaken)
  "(n : Nat) -> Nat"
#guard translates "\\x -> x" (.lam .one nat (.var 0)) (.pi .one nat nat.weaken) "%1 Nat -> Nat"
#guard translates "\\(x : Nat) -> (\\(%w y : Nat) -> y) x"
  (.lam .many nat (.app .many (.lam .many nat.weaken (.var 0)) (.var 0)))
  (.pi .many nat nat.weaken)
#guard translates "\\(x : Nat) -> (\\(%0 y : Nat) -> Zero) x"
  (.lam .zero nat (.app .zero (.lam .zero nat.weaken zero.weaken.weaken) (.var 0)))
  (.pi .zero nat nat.weaken)
#guard translates "\\x -> (\\x -> x) x"
  (.lam .one nat (.app .one (.lam .one nat.weaken (.var 0)) (.var 0)))
  (.pi .one nat nat.weaken) "%1 Nat -> Nat"
#guard translates "\\x -> x" (.lam .one nat (.var 0))
  (.app .one (.lam .one (.univ 0) (.var 0)) (.pi .one nat nat.weaken))
  "(\\(%1 F : Type) -> F) (%1 Nat -> Nat)"

#guard rejects "\\x -> x"
#guard rejects "\\x -> Zero" "%1 Nat -> Nat"
#guard rejects "\\(%w x : Nat) -> x" "%1 Nat -> Nat"
#guard rejects "\\(%1 x : Nat) -> x" "Nat -> Nat"
#guard rejects "\\x -> (\\(%w y : Nat) -> y) x" "%1 Nat -> Nat"
#guard rejects "\\(x : Type) -> x" "%1 Nat -> Nat"
#guard rejects "(\\(%0 A : Type) (%1 x : A) -> x) Zero"
#guard rejects "(\\(%0 A : Type) (%1 x : A) -> x) Nat Type"
#guard rejects "(\\(%0 x : Nat) -> Zero) Type"
#guard rejects "\\x -> n" "(n : Nat) -> Nat"
#guard rejects "Zero" "%1 Nat"
#guard rejects "Zero" "Nat ->"
#guard rejects "Zero Zero"

#guard ["forall A", "forall A. A", "/\\A. A", "id @Nat", "λx -> x", "Nat → Nat",
    "%1 Nat", "%1Nat -> Nat", "(%0 A : Type)", "{x : Nat} -> Nat", "\\ -> Nat",
    "Nat)", "Nat -o Nat"].all fun s => (parse s).isOk == false

#guard translates "\\(%0 A) (%1 x) -> x" identity poly signature
#guard translates "(\\(%w x) -> x) Zero" (.app .many (.lam .many nat (.var 0)) zero) nat
#guard rejects "\\(%1 x) -> x" "Nat -> Nat"
#guard rejects "\\(%0 x) -> x" "%0 Nat -> Nat"
#guard translates "\\(f : %1 Nat -> Nat) -> f (f Zero)"
  (.lam .many (.pi .one nat nat.weaken)
    (.app .one (.var 0) (.app .one (.var 0) zero.weaken)))
  (.pi .many (.pi .one nat nat.weaken) nat.weaken)

private def program :=
  "id : " ++ signature ++ "\nid A x = x\n" ++
  "apply : (%0 A : Type) -> %1 (%1 A -> A) -> %1 A -> A\n" ++
  "apply = \\A f x -> f x\n" ++
  "main : Nat\nmain = apply Nat (\\x -> x)\n  (id Nat Zero) -- explicit arguments\n"

#guard match checkFile env program with
  | .ok [(_,i), (_,a), (_,m)] =>
    let arg := Term.app .one (.app .zero identity nat) zero
    i.term == identity && i.type == poly && m.type == nat &&
      m.term == .app .one (.app .one (.app .zero a.term nat) (.lam .one nat (.var 0))) arg
  | _ => false

#guard ["", "id : Nat", "x : Nat\ny = Zero", "x : Nat\nx = x",
    "x : Nat\nx = Zero\nx : Nat\nx = Zero", "bad : Nat\nbad = id Zero",
    "id : " ++ signature ++ "\nid A x = x\nbad : Nat\nbad = id Zero",
    "id : " ++ signature ++ "\nid A x = x\nbad : Nat\nbad = id Nat",
    "f : %1 Nat -> Nat\nf x = Zero", "f : Nat -> Nat\nf @A x = x"].all fun src =>
  match checkFile env src with
  | .error (.invalid _) => true
  | _ => false

#guard match check { env with fuel := 0 } "(\\x -> x) Zero" with
  | .error (.exhausted _) => true
  | _ => false

-- Comments separate tokens and cannot join pieces of a name, grade or arrow.
#guard translates "Succ{- a {- b -} c -}Zero" (.app .one (.var 1) zero) nat
#guard translates "\\x{- λ -}->x" (.lam .one nat (.var 0)) (.pi .one nat nat.weaken)
  "%1{-domain-}Nat -> Nat"
#guard rejects "Ze{- -}ro"
#guard rejects "\\x -> x" "%{- -}1 Nat -> Nat"
#guard rejects "\\x -> x" "Nat -{- -}> Nat"
#guard translates "-- {- ignored\nZero -- -}" zero nat
#guard translates "{- -- {- inner -} -}Zero" zero nat
#guard translates "{-{-🙂-}-}{--}Zero" zero nat
#guard rejects "Zero 🙂"

-- Preserve column one and indented continuations, even across comment lines.
private def commented :=
  "{- start\n{- nested -}\n-}\nid : (%0 A : Type) -> {- note\n" ++
  "unindented comment text\n-} %1 A -> A\n" ++
  "id{-type-}A x = -- {- ignored\n{- more -}x\n"

#guard match checkFile env commented with
  | .ok [(_,i)] => i.term == identity && i.type == poly
  | _ => false
#guard !(parseFile "{-indent-}id : Nat\nid = Zero").isOk
#guard (parseFile "x : Nat{-line\r\nbreak-}\r\nx = Zero").isOk
#guard !(parseFile "x : Nat\nx = {- preserve\n-}\nZero").isOk

private def diagnostic {α : Type} (r : Except Diagnostic α) (msg : String) : Bool :=
  match r with
  | .error s => decide (s!"{s.site.line}:{s.site.column}: {s.message}" = msg)
  | .ok _ => false

#guard diagnostic (parseFile "x : Nat\r\nx = Zero {- outer\n  {- inner")
  "3:3: unterminated block comment"
#guard diagnostic (parse "Zero {- outer {- inner -}") "1:6: unterminated block comment"
#guard diagnostic (parse "{-λ🙂-} {-") "1:8: unterminated block comment"
#guard diagnostic (parseFile "x : Nat\nx = Zero -}") "2:10: unexpected block comment closer"

-- Depth is independent of the number of expression tokens and checker fuel.
private def nested (n : Nat) : String :=
  (String.join (List.replicate n "{-")) ++ (String.join (List.replicate n "-}"))
#guard translates (nested 4096 ++ "Zero") zero nat

end SurfaceTests
