import Linea.Core
import CoreTests.RowDecision

/-! A List test with a type parameter, a head and a tail in the local
scope. The constructor supplies a β expansion of the parameter retained
by the eliminator. The linear method returns its erased tail, so the test
asks for static typing without imposing a use bound. -/
namespace ReducibilityTests
open Linea.Core Reducibility ListShape

def L : ListShape 5 :=
  ⟨⟨0,0⟩,⟨1,1⟩,⟨2,2⟩,(⟨3,3⟩,.one),[(⟨4,4⟩,.many)]⟩
def raw : Families 5 := [L.family]
def ds : Library 5 := Library.ofFamilies raw
theorem admitted : ds.admit = true := by decide +kernel
theorem loaded : L.Loaded raw := ⟨by decide +kernel,List.mem_cons_self ..⟩

abbrev T := Term (5+3)
def A : T := .var 2
def B : T := .app .zero (.lam .zero (.univ 0) (.var 0)) A
def x : T := .var 1
def tail : T := .var 0
def ty : T := .app .zero L.typeKey.term A
def locals : Locals 5 3 := ((Locals.empty.push (.univ 0)).push (.var 0)).push
  (.app .zero L.typeKey.term (.var 1))
def P : T := .lam .zero ty ty.weaken
def r := L.family.rule
def projectionTerm (q c : Grade) : T := .lam q A (.lam c ty.weaken (.lam q ty.weaken.weaken (.var 1)))
def project := projectionTerm .one .zero
def E : T := op r A P (L.nil A) project
def node : T := L.cons B x tail
def call : T := .app .one E node

private def stops {n} (t : Term (5+n)) : Bool :=
  match Mixed.Marked.reductionCase ds.program t with
  | .done _ => true
  | .next .. => false

private theorem sn {n} {t : Term (5+n)} (h : stops t = true) : StronglyNormalizing raw t := by
  unfold stops at h
  cases e : Mixed.Marked.reductionCase ds.program t with
  | done p => exact .intro _ fun _ s => (RowDecision.normal raw p s).elim
  | next _ _ => simp [e] at h

abbrev Members : Pred (5+3) := Lists raw L A (StronglyNormalizing raw)
theorem memberCandidate : Candidate raw Members := loaded.candidate

theorem projection (q c : Grade) : Acts raw q (StronglyNormalizing raw)
    (Acts raw c Members (Acts raw q Members Members)) (projectionTerm q c) := by
  have b : StronglyNormalizing raw (Term.lam c ty.weaken (.lam q ty.weaken.weaken (.var 1))) :=
    snLam _ (sn (by decide +kernel)) (snLam _ (sn (by decide +kernel)) (sn (by decide +kernel)))
  unfold projectionTerm
  apply ((memberCandidate.acts memberCandidate q).acts memberCandidate c).lam snCandidate
    (sn (by decide +kernel)) b
  intro h _
  change Acts raw c Members (Acts raw q Members Members)
    (.lam c ty (.lam q ty.weaken (.var 1)))
  apply (memberCandidate.acts memberCandidate q).lam memberCandidate
    (sn (by decide +kernel)) (snLam _ (sn (by decide +kernel)) (sn (by decide +kernel)))
  intro t ht
  change Acts raw q Members Members (.lam q ty t.weaken)
  apply memberCandidate.lam memberCandidate (sn (by decide +kernel)) (LocalRen.weaken.sn ht.sn)
  intro u _
  exact (Term.instantiate_weaken t u).symm ▸ ht

theorem projectLists {j : Rule 5} (rule : j ∈ L.family.rules) {w : T} (hw : Members w) :
    Members (.app j.scrut (op j A P (L.nil A)
      (projectionTerm (j.scheme.fieldGrade .one) (j.scheme.childGrade .one))) w) := by
  have acts := projection (j.scheme.fieldGrade .one) (j.scheme.childGrade .one)
  have sa : StronglyNormalizing raw A := sn (by decide +kernel)
  refine loaded.eliminate (r := j) (P := P) (R := fun _ => Members) (s := _)
    (z := L.nil A) rule sa (sn (by decide +kernel)) acts.1
    ⟨fun _ _ => memberCandidate,fun _ _ _ => rfl⟩ (loaded.nil sa (.refl _)) ?_ hw
  intro h t u hh ht hu
  exact ((acts.2 h hh).2 t ht).2 u hu

theorem nodeMember : Members node := by
  have sa : StronglyNormalizing raw A := sn (by decide +kernel)
  have sb : StronglyNormalizing raw B := snCandidate.beta
    (sn (by decide +kernel)) (sn (by decide +kernel)) sa sa
  exact loaded.cons sb (.symm (.red .beta)) snCandidate (sn (by decide +kernel))
    (memberCandidate.loc 0)

theorem openTail : Steps raw call tail := by
  have e : Step raw call (branch r project x tail (.app .one E tail)) := .root (by decide +kernel)
  exact .snoc (.snoc (.snoc (.snoc .nil e) (.appL (.appL .beta))) (.appL .beta)) .beta

theorem normalizeBoth : StronglyNormalizing raw call ∧ StronglyNormalizing raw ty :=
  ⟨(projectLists (j := r) (List.mem_cons_self ..) nodeMember).sn,sn (by decide +kernel)⟩

theorem typed : Checker.EqualAt ds locals call tail ty :=
  Checker.accepted (r := Checker.tryEqual ds 12 locals call tail ty) (by decide +kernel)

def neutral : T := .app .one E tail
def replaceTail : Subst (5+3) (5+3) := Slot.cons node (fun i => .var i.succ)

/-- The operator is stuck before substitution. The replacement has its own
List evidence, so the same elimination lemma covers the newly exposed root. -/
theorem substitution :
    Fixed (d := 5) (n := 3) (m := 3) replaceTail ∧
    Dispatch.step raw neutral = none ∧ Members neutral ∧
    neutral.subst replaceTail = call ∧ Members (neutral.subst replaceTail) ∧
    Steps raw (neutral.subst replaceTail) tail :=
  ⟨by intro c; simp only [replaceTail,Slot.decl_succ,Slot.cons_succ,Fin.castLE_refl],
    rfl,projectLists (j := r) (List.mem_cons_self ..) (memberCandidate.loc 0),
    rfl,projectLists (j := r) (List.mem_cons_self ..) nodeMember,openTail⟩

def unrestricted : Rule 5 := ⟨L.family,(⟨4,4⟩,.many)⟩
def callW : T := .app .many (op unrestricted A P (L.nil A) (projectionTerm .many .many)) node

theorem many : Members callW ∧ Checker.EqualAt ds locals callW tail ty :=
  ⟨projectLists (j := unrestricted) (.tail _ (List.mem_cons_self ..)) nodeMember,
    Checker.accepted (r := Checker.tryEqual ds 12 locals callW tail ty) (by decide +kernel)⟩

end ReducibilityTests
