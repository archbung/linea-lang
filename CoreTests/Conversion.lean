import CoreTests.Preservation

namespace ConversionTests
open Linea.Core Dispatch
variable {d n : Nat} {lib : Library d}

private theorem varN {i : Fin (d+n)} : Normal lib (n := n) (.var i) := by
  intro y r
  cases r with | root h => contradiction

private theorem univN : Normal lib (n := n) (.univ 0) := by
  intro y r
  cases r with | root h => contradiction

private theorem appN {q} {f x : Term (d+n)} (p : Normal lib f) (r : Normal lib x)
    (e : step lib (.app q f x) = none) (a : ∀ A B, f ≠ .lam q A B) :
    Normal lib (.app q f x) := by
  intro y s
  cases s with
  | root k => cases e.symm.trans k
  | beta => exact a _ _ rfl
  | appL s => exact p s
  | appR s => exact r s

namespace Collision

-- Internal level 2 eliminates one family and constructs the next.
-- The external names here are all distinct.
def inner : Family 6 :=
  ⟨⟨0,0⟩,0,.nil,none,0,[⟨⟨1,1⟩,.result .none⟩],⟨2,2⟩,.one, []⟩
def outer : Family 6 :=
  ⟨⟨3,3⟩,0,.nil,none,0,[⟨⟨4,2⟩,.field .zero inner.key.term
    (.field .one inner.key.term (.field .one inner.key.term (.result .none)))⟩],⟨5,5⟩,.one, []⟩
def bad : Library 6 := [inner,outer]
abbrev T := Term (6+0)
def run (j : Fin 6) (x : T) : T :=
  .app .one (.app .one (.app .zero (head j) (.univ 0)) (.univ 0)) x
def peak := run 5 (run 2 (head 1))
def left : T := .app .one (.app .one (.app .zero (.univ 0) (.univ 0)) (.univ 0)) (head 1)
def right := run 5 (.univ 0)

theorem clash : bad.load = false ∧ Step bad peak left ∧ Step bad peak right ∧
    ¬ ∃ t, Steps bad left t ∧ Steps bad right t := by
  refine ⟨by decide +kernel,.root rfl,.appR (.root rfl),?_⟩
  have l : Normal bad left := by
    unfold left
    repeat' first | apply appN | exact varN | exact univN | rfl | (intro A B h; cases h)
  have r : Normal bad right := by
    unfold right run
    repeat' first | apply appN | exact varN | exact univN | rfl | (intro A B h; cases h)
  rintro ⟨_,p,q⟩
  exact (by decide +kernel : left ≠ right) ((l.stop p).trans (r.stop q).symm)

-- Giving the two keys the same external name leaves both steps intact.
def repeated : Library 6 := [{ inner with elim := ⟨4,2⟩ },outer]

theorem repeated_name : repeated.load = false ∧
    Step repeated peak left ∧ Step repeated peak right :=
  ⟨by decide +kernel,.root rfl,.appR (.root rfl)⟩

end Collision
namespace Units

def block : Family 3 :=
  ⟨⟨0,0⟩,0,.nil,none,0,[⟨⟨1,1⟩,.result .none⟩],⟨2,2⟩,.one, []⟩
def extra : Family 6 :=
  ⟨⟨3,3⟩,0,.nil,none,0,[⟨⟨4,4⟩,.result .none⟩],⟨5,5⟩,.one, []⟩
def old : Library 3 := [block]
abbrev le : 3 ≤ 6 := by decide
def prior := old.grow le
def both : Library 6 := prior ++ [extra]
theorem ext : Extension le old [extra] := ⟨by decide +kernel,by decide +kernel⟩
abbrev T := Term (6+0)
def motive : T := .lam .zero (head 3) (head 0)
def val : T := head 1
def fresh : T := .app .one (.app .one (.app .zero (head 5) motive) val) (head 4)
abbrev Has := @HasType 6 (Conv both) 0 both.types

theorem fresh_ty : Has fresh (head 0) := by
  have ok : both.load = true := Library.loaded ext.admitted
  have w := Locals.Valid.ready (l := .empty) (ds := both) trivial ok
  have first : Has (.app .zero (head 5) motive)
      (.pi .one (.app .zero motive (head 4))
        (.pi .one (head 3) (.app .zero (motive.weaken.weaken) (.var 0)))) :=
    Library.check_term ok rfl _
  have br : Has val (head 0) := .var
  have v : Has (head 4) (head 3) := .var
  have e : Conv both (.app .zero motive (head 4)) (head 0) := .red .beta
  have call := w.apply first br e.symm
  have fn : Has (.app .one (.app .zero (head 5) motive) val)
      (.pi .one (head 3) (.app .zero motive.weaken (.var 0))) := call
  exact .conv (w.apply fn v (.refl _)) (.var (i := Slot.decl 0)) e

theorem one_endpoint : Has fresh (head 0) ∧ Has val (head 0) ∧
    Step both fresh val ∧ ¬ Conv prior fresh val := by
  refine ⟨fresh_ty,.var,.root rfl,?_⟩
  intro e
  have sep : Separated prior := by
    constructor
    intro D hd c hc
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl := List.mem_singleton.mp hc
    rfl
  obtain ⟨_,p,q⟩ := e.join_of_separated sep
  have m : Normal prior motive := by
    intro y r
    cases r with
    | root h => contradiction
    | lamL r | lamR r => exact varN r
  have nf : Normal prior fresh := by
    unfold fresh
    repeat' first | apply appN | exact varN | exact m | rfl | (intro A B h; cases h)
  cases (nf.stop p).trans (varN.stop q).symm

-- A new constructor by itself has no computation rule. The larger
-- support theorem allows it even before the suffix has been installed.
theorem inert (t : T) (u : Uses (fun i => find [extra] i = none) t) :
    Conv both t (head 4) ↔ Conv prior t (head 4) := by
  apply Support.no_new_elim ext.admitted u
  exact Uses.decl.mpr rfl

end Units

namespace Open
open DeclarationTests
def extra : Family 10 :=
  ⟨⟨99,7⟩,0,.nil,none,0,[⟨⟨100,8⟩,.result .none⟩],⟨101,9⟩,.one, []⟩
abbrev le : 7 ≤ 10 := by decide
def larger : Library 10 := ds.grow le ++ [extra]
theorem ext : Extension le ds [extra] := ⟨Library.loaded program.admitted,by decide +kernel⟩

open Indexed in
theorem indexed :
    Typed larger ((L.grow le).context larger.signature) (peak.grow le) (expected.grow le) ∧
    Conv larger (peak.grow le) (rhs.grow le) ∧ Conv ds peak rhs := by
  have e := Steps.conv (bothPaths.1.trans bothPaths.2.2.1)
  have g : Conv larger (peak.grow le) (rhs.grow le) := (ext.conservative).mpr e
  exact ⟨unequal.2.1.extend le ext.loaded (Library.loaded ext.admitted),g,ext.conservative.mp g⟩

-- The index and uniform parameter are erased, the recursive child is linear.
abbrev C := Term (7+0)
def nilNode : C := .app .zero (head 4) (head 1)
def consNode : C := .app .one (.app .zero (head 5) (head 1)) nilNode
def result : C := .app .zero (.app .zero (head 3) (head 1)) (head 1)

theorem classified : Value (chain false) consNode := by
  have t : Typed ds (n := 0) ds.types consNode result :=
    Library.check_term Indexed.loaded (by decide +kernel) _
  have nf : Normal ds consNode := by
    unfold consNode nilNode
    repeat' first | apply appN | exact varN | rfl | (intro A B h; cases h)
  exact canonical (us := [(.zero,(head 1 : C)),(.zero,(head 1 : C))]) Indexed.loaded
    (List.mem_cons_of_mem _ (.head _)) t nf

theorem wrongGrade :
    ¬ Value (chain false) (n := 0) (.app .many (.app .zero (head 5) (head 1)) nilNode) := by
  rintro ⟨c,hc,xs,e,g⟩
  change applyArgs (head 5) [(.zero,head 1),(.many,nilNode)] = _ at e
  obtain ⟨k,rfl⟩ := head_inj e
  rcases List.mem_cons.mp hc with rfl|hc
  · contradiction
  · obtain rfl := List.mem_singleton.mp hc
    contradiction

theorem binder :
    Steps Capture.lib (n := 0) (.lam .one bit.key.term Capture.run) (.lam .one bit.key.term Capture.x) ∧
    Normal Capture.lib (n := 0) (.lam .one bit.key.term Capture.x) := by
  refine ⟨Capture.underBinder,?_⟩
  intro y e
  cases e with
  | root r => contradiction
  | lamL r | lamR r => exact varN r

end Open
end ConversionTests
