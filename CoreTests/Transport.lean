import Linea.Core

/-! A closed neutral proof under a binder blocks source transport.
Erased scrutiny returns its only method without forcing the proof. -/
namespace Tests.Transport
open Linea.Core Runtime Checker

def key (j : Fin 9) : Key 9 := ⟨j.val,j⟩
def nat : Family 9 :=
  ⟨key 0,0,.nil,none,0,[⟨key 1,.result .none⟩,⟨key 2,.child .one .none (.result .none)⟩],
    key 3,.one,[(key 4,.many)]⟩
def eqn : Family 9 :=
  ⟨key 5,2,.snoc (.snoc .nil (.univ 0)) (.var 0),some (.var 1),0,
    [⟨key 6,.result (.atTerm (.var 0))⟩],key 7,.one,[(key 8,.zero)]⟩
def ds : Library 9 := Library.ofFamilies [nat,eqn]
abbrev T (n : Nat) := Term (9+n)
def g (i : Fin 9) : T n := (key i).term
local infixl:70 " •₀ " => Term.app Grade.zero

def path (y : T n) := g 5 •₀ g 0 •₀ g 1 •₀ y
def reflTerm : T n := g 6 •₀ g 0 •₀ g 1
def motive : T 1 := .lam .zero (g 0) (.lam .zero (path (n := 2) (.var 0)) (g (n := 3) 0))
def body (p : T 1) := (Term.app .one (g 8 •₀ g 0 •₀ g 1 •₀ motive) (g 1)) •₀ g 1 •₀ p
def ty : T 0 := .pi .zero (path (g 1)) (g (n := 1) 0)
def wrap (b : T 1) : T 0 := .lam .zero (path (g 1)) b
def neutral := wrap (body (.var 0))
def concrete := wrap (body reflTerm)
def answer := wrap (g 1)

def checked (t : T 0) := Judgment ds .empty t ty Budget.empty
private def accepts (t : T 0) :=
  verdict (tryCheck ds 64 .empty t ty Budget.empty) == .accepted

#guard ds.admit && [neutral,concrete,answer].all accepts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem checkedCases : checked neutral ∧ checked concrete ∧ checked answer := by
  have ok (t : T 0) (h : verdict (tryCheck ds 64 .empty t ty Budget.empty) = .accepted) :
      checked t := accepted h
  exact ⟨ok _ (by decide +kernel),ok _ (by decide +kernel),ok _ (by decide +kernel)⟩
#guard verdict (tryEqual ds 64 .empty neutral answer ty) == .rejected
#guard verdict (tryEqual ds 64 .empty concrete answer ty) == .accepted

private def unchanged (t : T 0) : Bool :=
  (search ds (n := 0) t 1).any fun r => r.val == t

private theorem blocked : Mixed.Marked.Normal ds.program (n := 0) neutral := by
  have h : unchanged neutral = true := by decide +kernel
  unfold unchanged at h
  cases e : search ds (n := 0) neutral 1 with
  | none => simp [e] at h
  | some r =>
    have eq : r.val = neutral := by simpa [e] using h
    exact eq ▸ r.property.2

theorem contrast :
    erase neutral = erase concrete ∧
    Mixed.Step ds.program (n := 0) concrete answer ∧
    Move ds (n := 0) (erase neutral) (erase answer) ∧
    ¬ Mixed.Steps ds.program (n := 0) neutral answer := by
  refine ⟨rfl,.lamR (.root (by decide +kernel)),.body (.rule (by decide +kernel)),?_⟩
  exact fun p => (by decide +kernel : neutral ≠ answer) (blocked.stop p)

theorem impossible :
    ¬∃ R : T 0 → T 0 → Prop, ∀ x y, checked x → checked y →
      (R (erase x) (erase y) ↔
        ∃ z, Mixed.Steps ds.program (n := 0) x z ∧ erase z = erase y) := by
  rintro ⟨R,h⟩
  obtain ⟨a,b,c⟩ := checkedCases
  obtain ⟨e,p,_,_⟩ := contrast
  have reach := (h _ _ b c).mpr ⟨answer,.snoc .nil p,rfl⟩
  rw [← e] at reach
  obtain ⟨z,q,eq⟩ := (h _ _ a c).mp reach
  rw [← blocked.stop q] at eq
  exact (by decide +kernel : erase neutral ≠ erase answer) eq

def applied := neutral •₀ reflTerm
#guard verdict (tryCheck ds 64 .empty applied (g 0) Budget.empty) == .accepted
#guard [Mixed.Runtime.Strategy.strict,.name].all fun s =>
  observe ds s (n := 0) Fin.elim0 applied 64 == some (g 1,[])

-- Returning the original predecessor requires the unrestricted direct child.
def two := numeral (Slot.decl (n := 0) (1 : Fin 9)) (Slot.decl (n := 0) (2 : Fin 9)) 2
def predCall : T 0 :=
  .app .many (.app .many (.app .many (g 4 •₀ .lam .zero (g 0) (g (n := 1) 0)) (g 1))
    (.lam .many (g 0) (.lam .many (g (n := 1) 0) (.var 1)))) two

#guard verdict (tryCheck ds 64 .empty predCall (g 0) Budget.empty) == .accepted
#guard [Mixed.Runtime.Strategy.strict,.name].all fun s =>
  observe ds s (n := 0) Fin.elim0 predCall 64 == some (.app .one (g 2) (g 1),[])

end Tests.Transport
