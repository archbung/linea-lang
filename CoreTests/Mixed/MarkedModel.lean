import CoreTests.Mixed.Pair
import Linea.Core.Mixed.Marked
import Linea.Core.Mixed.MarkedExample

/-! A two-type interpretation for testing a generated Pair action. The
ordinary payload and seed use the same application test. At the Pair
type we test both fields and both erased parameters of every reachable
constructor. This fixture makes no claim of universe closure. -/
namespace Linea.Core.Mixed.Marked.PairModel
open PairTests
open Example (tested oneType unindexed)
open Dispatch (Args head applyArgs parameters arg)
variable {n m : Nat}

def D := pair 3 4 5 0 false
def s : Subst (16+1) (16+n) := parameters 1 [(.zero,.univ 0)]
def ctor : D.Ctor := ⟨key 4,.field .one (.var 1) (.field .one (.var 1) (.result .none))⟩
def row : ResponseRow 16 false false 2 :=
  .field .one (.var 1) (.child .one (.direct .none) (.result .none))

theorem marked : mark false pairRef.carrier D ctor = some row := by
  unfold mark ctor
  simp only [markFields,position]
  rfl

theorem loaded : load ds = true := by decide +kernel
theorem declared : Declared ds D := declaredResolve (id := pairRef.target) rfl

private def pairAt (A B : Term (16+n)) : Term (16+n) :=
  .app .zero (.app .zero (head D.key.level) A) B

private def P : Term (16+n) := pairAt (.univ 0) (.univ 0)

private theorem pairMove {r : Ren (16+n) (16+m)} (p : LocalRen r)
    (A B : Term (16+n)) :
    (pairAt A B).rename r = pairAt (A.rename r) (B.rename r) := by
  simp only [pairAt,head,Term.rename,p.fixed D.key.level]

private theorem distinct : ¬ Conv (program ds) (n := n) P (.univ 0) := by
  intro h
  obtain ⟨t,l,r⟩ := h.join (disjoint loaded)
  have stop {z : Term (16+n)} (p : Steps (program ds) (.univ 0) z) : z = .univ 0 := by
    induction p with
    | nil => rfl
    | snoc _ e ih =>
      subst_vars
      cases e with | root => contradiction
  rw [stop r] at l
  change Steps (program ds) (applyArgs (head D.key.level)
    [(.zero,.univ 0),(.zero,.univ 0)]) _ at l
  obtain ⟨ys,e,_⟩ := steps_spine (declared.family loaded) l
  have v := Dispatch.view_args D.key.level ys []
  rw [← e] at v
  contradiction

private theorem snP : StronglyNormalizing (program ds) (n := n) P := by
  have short (k : Nat) : Short (program ds) D.key.level k := by
    intro r e
    rw [declared.family loaded] at e
    contradiction
  have u := (oneType (program ds)).sn (n := n) (A := .univ 0) rfl
  exact (((Prefix.head D.key.level).arg (short 1) .zero u).arg (short 2) .zero u).sn

private theorem four {ys : Args (16+n)} (e : ys.map Prod.fst = Dispatch.ctorGrades D ctor) :
    ∃ A B x y, ys = [(.zero,A),(.zero,B),(.one,x),(.one,y)] := by
  change ys.map Prod.fst = [.zero,.zero,.one,.one] at e
  match ys with
  | [(q,A),(u,B),(v,x),(w,y)] =>
    simp at e
    exact ⟨A,B,x,y,by rw [e.1,e.2.1,e.2.2.1,e.2.2.2]⟩
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at e

private def pairs (x : Term (16+n)) : Prop :=
  StronglyNormalizing (program ds) x ∧
  ∀ ys : Args (16+n), ys.map Prod.fst = Dispatch.ctorGrades D ctor →
    Steps (program ds) x (applyArgs (head ctor.key.level) ys) →
    tested (program ds) (arg ys 2) ∧ tested (program ds) (arg ys 3) ∧
      Conv (program ds) (pairAt (arg ys 0) (arg ys 1)) P

private theorem pairCand : Candidate (program ds) (n := n) pairs := by
  refine ⟨fun h => h.1,fun h p => ⟨snCandidate.down h.1 p,fun ys g e => h.2 ys g (p.trans e)⟩,?_⟩
  intro x safe ih
  refine ⟨.intro _ fun y e => (ih y e).1,?_⟩
  intro ys g path
  have first {t} (p : Steps (program ds) x t) :
      x = t ∨ ∃ y, Step (program ds) x y ∧ Steps (program ds) y t := by
    induction p with
    | nil => exact .inl rfl
    | snoc _ e h =>
      rcases h with rfl|⟨y,u,v⟩
      · exact .inr ⟨_,e,.nil⟩
      · exact .inr ⟨y,u,.snoc v e⟩
  rcases first path with rfl|⟨y,e,p⟩
  · obtain ⟨_,hit,_⟩ := safe.view [] (Dispatch.view_args _ _ _)
    rw [declared.ctor loaded (a := ctor) (.head _)] at hit
    contradiction
  · exact (ih y e).2 ys g p

private theorem pairRename {r : Ren (16+n) (16+m)} {x : Term (16+n)}
    (p : LocalRen r) (h : pairs x) : pairs (x.rename r) := by
  refine ⟨p.sn h.1,?_⟩
  intro ys gs path
  obtain ⟨zs,q,rfl⟩ := p.reflect path
  simp only [renameArgs,List.map_map] at gs
  obtain ⟨A,B,u,v,rfl⟩ := four (ys := zs) gs
  obtain ⟨hu,hv,e⟩ := h.2 _ rfl q
  change Conv (program ds) (pairAt A B) P at e
  have eq := e.rename p.fixed
  rw [P,pairMove p,pairMove p] at eq
  have move {w : Term (16+n)} (hw : tested (program ds) w) : tested (program ds) (w.rename r) :=
    (oneType (program ds)).rename (A := .univ 0) p hw
  exact ⟨move (w := u) hu,move (w := v) hv,eq⟩

private def member (x A : Term (16+n)) : Prop :=
  (Conv (program ds) A (.univ 0) ∧ tested (program ds) x) ∨
    (Conv (program ds) A P ∧ pairs x)

private theorem atU {x : Term (16+n)} : member x (.univ 0) ↔ tested (program ds) x := by
  refine ⟨?_,fun h => .inl ⟨.refl _,h⟩⟩
  rintro (⟨_,h⟩|⟨e,_⟩)
  · exact h
  · exact (distinct e.symm).elim

private theorem atP {x : Term (16+n)} : member x P ↔ pairs x := by
  refine ⟨?_,fun h => .inr ⟨.refl _,h⟩⟩
  rintro (⟨e,_⟩|⟨_,h⟩)
  · exact (distinct e).elim
  · exact h

private theorem moveP {r : Ren (16+n) (16+m)} (p : LocalRen r) :
    P.rename r = P := pairMove p _ _

def M : Ordinary (program ds) where
  Form A := A = .univ 0 ∨ A = P
  Comp := member
  sn := by
    intro n A e
    rcases e with rfl|rfl
    · exact (oneType (program ds)).sn rfl
    · exact snP
  cand := by
    intro n A e
    rcases e with rfl|rfl
    · simp only [atU]
      exact (oneType (program ds)).cand (A := .univ 0) rfl
    · simp only [atP]
      exact pairCand
  move := by
    intro n m r A p e
    rcases e with rfl|rfl
    · exact .inl rfl
    · exact .inr (moveP p)
  rename := by
    intro n m r x A p hx
    rcases hx with ⟨e,h⟩|⟨e,h⟩
    · exact .inl ⟨e.rename p.fixed,(oneType (program ds)).rename (A := .univ 0) p h⟩
    · have eq := e.rename p.fixed
      rw [moveP p] at eq
      exact .inr ⟨eq,pairRename p h⟩
  conv := by
    intro n x A B h e
    rcases h with ⟨eq,h⟩|⟨eq,h⟩
    · exact .inl ⟨e.symm.trans eq,h⟩
    · exact .inr ⟨e.symm.trans eq,h⟩
  pi := by
    intro n q A x B e
    rcases e with h|h <;> contradiction

theorem formU : M.Form (n := n) (.univ 0) := .inl rfl

theorem compU {x : Term (16+n)} : M.Comp x (.univ 0) ↔ tested (program ds) x := atU

theorem layerForm : LayerForm M (unindexed 16 n) false pairRef D s (.univ 0) := by
  refine ⟨declared,.inr rfl,by intros; contradiction,by decide,rfl,rfl,?_,?_,?_⟩
  · intro a ha
    have eq : a = ctor := List.mem_singleton.mp ha
    subst a
    exact ⟨row,marked⟩
  · intro a ha r hr
    have eq : a = ctor := List.mem_singleton.mp ha
    subst a
    rw [marked] at hr
    cases hr
    refine ⟨formU,?_⟩
    intro m ρ hρ x hx
    exact ⟨⟨formU,fun _ _ => rfl⟩,fun _ _ _ => True.intro⟩
  · intro x
    refine atP.trans ⟨?_,?_⟩
    · intro h
      refine ⟨h.1,?_⟩
      intro a ys hit gs path
      have eq : a = ctor := List.mem_singleton.mp (List.mem_of_find?_eq_some hit)
      subst a
      obtain ⟨A,B,u,v,rfl⟩ := four gs
      obtain ⟨hu,hv,e⟩ := h.2 _ gs path
      exact ⟨rfl,compU.mpr hu,rfl,compU.mpr hv,e⟩
    · intro h
      refine ⟨h.1,?_⟩
      intro ys gs path
      obtain ⟨A,B,u,v,rfl⟩ := four gs
      have fields := h.2 ctor _ rfl gs path
      exact ⟨compU.mp fields.2.1,compU.mp fields.2.2.2.1,fields.2.2.2.2⟩

end Linea.Core.Mixed.Marked.PairModel
