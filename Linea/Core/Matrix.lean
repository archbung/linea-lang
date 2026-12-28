import Linea.Core.Usage

/-! Linear maps on local allowances. See Wood and Atkey, *A Linear Algebra
Approach to Linear Metatheory*, §6. The laws do not demand that the map
commute with the least upper bound of alternative branches. -/
namespace Linea.Core
open Budget
variable {n m d : Nat}

namespace Budget
variable {a b c e : Budget n}

theorem Fits.trans (h : Fits a b) (k : Fits b c) : Fits a c :=
  fun i => Grade.trans (h i) (k i)

theorem Fits.add (h : Fits a b) (k : Fits c e) : Fits (add a c) (add b e) :=
  fun i => Grade.plus_mono (h i) (k i)

theorem Fits.scale (q) (h : Fits a b) : Fits (scale q a) (scale q b) :=
  fun i => Grade.times_mono q (h i)

@[simp] theorem add_empty (a : Budget n) : add a empty = a := by
  funext i
  simp only [add, empty]
  cases a i <;> rfl

@[simp] theorem empty_add (a : Budget n) : add empty a = a := rfl
@[simp] theorem scale_zero (a : Budget n) : scale .zero a = empty := rfl
@[simp] theorem scale_one (a : Budget n) : scale .one a = a := by
  funext i
  simp only [scale]
  cases a i <;> rfl

theorem add_assoc (a b c : Budget n) : add (add a b) c = add a (add b c) := by
  funext i
  simp only [add]
  cases a i <;> cases b i <;> cases c i <;> rfl

theorem single_zero : single (0 : Fin (n+1)) = extend .one empty := by
  funext i
  cases i using Fin.cases <;> simp [single, extend, empty, Fin.succ_ne_zero]

theorem single_succ (j : Fin n) : single j.succ = extend .zero (single j) := by
  funext i
  cases i using Fin.cases <;> simp [single, extend, Ne.symm (Fin.succ_ne_zero j)]

end Budget

structure Matrix (n m : Nat) where
  act : Budget n → Budget m
  nil : act empty = empty
  sum : ∀ a b, act (add a b) = add (act a) (act b)
  mul : ∀ q a, act (scale q a) = scale q (act a)
  mono : ∀ {a b}, Fits a b → Fits (act a) (act b)

namespace Matrix

def identity : Matrix n n := ⟨id, rfl, fun _ _ => rfl, fun _ _ => rfl, fun h => h⟩

def shift : Matrix n (n+1) where
  act := extend .zero
  nil := by funext i; cases i using Fin.cases <;> rfl
  sum a b := by funext i; cases i using Fin.cases <;> rfl
  mul q a := by funext i; cases i using Fin.cases <;> cases q <;> rfl
  mono h i := by cases i using Fin.cases; exact .inl rfl; exact h _

def lift (M : Matrix n m) : Matrix (n+1) (m+1) where
  act a := extend (a 0) (M.act (tail a))
  nil := by
    change extend .zero (M.act empty) = _
    rw [M.nil]
    funext i
    cases i using Fin.cases <;> rfl
  sum a b := by
    change extend _ (M.act (add (tail a) (tail b))) = _
    rw [M.sum]
    funext i
    cases i using Fin.cases <;> rfl
  mul q a := by
    change extend _ (M.act (scale q (tail a))) = _
    rw [M.mul]
    funext i
    cases i using Fin.cases <;> rfl
  mono h i := by
    cases i using Fin.cases
    · exact h 0
    · exact M.mono (fun j => h j.succ) _

theorem lift_act (M : Matrix n m) (q) (a : Budget n) :
    M.lift.act (extend q a) = extend q (M.act a) := rfl

/-- Substitution for the last binder scales the argument's allowance
by the demand on that binder. -/
def openWith (b : Budget n) : Matrix (n+1) n where
  act a := add (tail a) (scale (a 0) b)
  nil := add_empty _
  sum a c := by
    funext i
    simp only [add, tail, scale]
    cases a 0 <;> cases c 0 <;> cases a i.succ <;> cases c i.succ <;> cases b i <;> rfl
  mul q a := by
    funext i
    simp only [add, tail, scale]
    cases q <;> cases a 0 <;> cases a i.succ <;> cases b i <;> rfl
  mono h i := Grade.plus_mono (h i.succ) (by
    have aux (x y z : Grade) (k : x ≤ y) : x.times z ≤ y.times z := by
      cases x <;> cases y <;> cases z <;> revert k <;> decide
    exact aux _ _ _ (h 0))

end Matrix
end Linea.Core
