import CoreTests.Declarations

namespace DeclarationTests
open Linea.Core

namespace Capture

abbrev lib : Library 4 := Library.ofFamilies [bit]
abbrev L : Locals 4 1 := .push .empty bit.key.term
abbrev Γ := L.context lib.signature
abbrev B : Term (4+1) := bit.key.term
abbrev x : Term (4+1) := .var 0
abbrev linear := Budget.single (0 : Fin 1)
def motive : Term (4+1) := .lam .zero B B.weaken
def first : Term (4+1) := .app .one (.app .zero bit.elim.term motive) x
def both : Term (4+1) := .app .one first x
def fn : Term (4+1) := .pi .one B B.weaken
def caller : Term (4+1) := .lam .one fn (.app .one (.var 0) tag.weaken)
def run := Term.app .one caller both
def twice := Term.app .one both x

theorem valid : L.Valid lib.signature (Literal.literal 4) :=
  ⟨trivial,0,Library.check_term (Library.loaded choiceAdmitted) rfl _⟩

theorem literal {t a : Term (4+1)} (h : Literal.infer Γ t = some a) : Mixed.Typed lib Γ t a :=
  Literal.transport _ (Mixed.atLocals (Library.loaded choiceAdmitted) valid h)

theorem inputs : Mixed.Typed lib Γ both fn := by
  have w := Mixed.Ready.ofValid (Mixed.ofLiteral valid) (Library.loaded choiceAdmitted)
  let z : Term (4+1) := .var (Slot.decl (d := 4) (n := 1) 2)
  let l := Term.app .zero motive tag
  let r := Term.app .zero motive z
  let out := Term.pi .one B (.app .zero motive.weaken (.var 0))
  have head : Mixed.Typed lib Γ (.app .zero bit.elim.term motive)
      (.pi .one l (Term.pi .one r out.weaken).weaken) := literal rfl
  have hx : Mixed.Typed lib Γ x B := .var
  have e : Mixed.Conv lib.program B l := .symm (.red .beta)
  have f := w.apply head hx e
  rw [Term.instantiate_weaken] at f
  have g := w.apply f hx (.symm (.red .beta))
  rw [Term.instantiate_weaken] at g
  exact .conv g (literal (a := .univ 0) rfl) (.pi _ (.refl _) (.red .beta))

theorem source : Mixed.Checked lib L run B linear := by
  refine (checks_iff ..).mpr ⟨(Mixed.ofLiteral valid),?_,by decide +kernel⟩
  have w := Mixed.Ready.ofValid (Mixed.ofLiteral valid) (Library.loaded choiceAdmitted)
  have call : Mixed.Typed lib Γ caller (.pi .one fn B.weaken) := literal rfl
  have h := w.apply call inputs (.refl _)
  rwa [Term.instantiate_weaken] at h

theorem path : Mixed.Steps lib.program run x :=
  .snoc (.snoc .nil .beta) (.root (by decide +kernel))

theorem residual {t} (e : Mixed.Steps lib.program run t) : Mixed.Checked lib L t B linear :=
  Mixed.Checked.preserve (Library.loaded choiceAdmitted) source e

-- Two live arguments cannot both be funded by the same linear local.
-- The same capture pays for both alternative methods, then the tag costs extra.
theorem duplicate : Mixed.Typed lib Γ twice B ∧ ¬ Usage.Demand lib.signature twice linear := by
  have w := Mixed.Ready.ofValid (Mixed.ofLiteral valid) (Library.loaded choiceAdmitted)
  have h := w.apply inputs (show Mixed.Typed lib Γ x B from .var) (.refl _)
  rw [Term.instantiate_weaken] at h
  refine ⟨h,?_⟩
  rw [← Usage.check_iff]
  decide +kernel

#guard Usage.check lib.signature twice (fun _ => .many)
#guard !Usage.check lib.signature first linear
#guard Usage.check lib.signature both linear
#guard !Usage.check lib.signature (select tag) linear

-- The unfinished group has no live budget. It still has a type and can
-- replace an erased variable in a checked term.
theorem erasedImage :
    ∃ W, Mixed.Typed lib Γ first W ∧
      Mixed.Checked lib L (.app .zero (.lam .zero W tag.weaken) first) B Budget.empty := by
  obtain ⟨a,b,h,_,_⟩ := inputs.app_inv
  let W := Term.pi .one a b
  have v := (Mixed.ofLiteral valid)
  obtain ⟨i,H⟩ := h.regular (Mixed.Ready.ofValid v (Library.loaded choiceAdmitted)).valid
  have hb : Mixed.Typed lib Γ B (.univ 0) := literal rfl
  have ht : Mixed.Typed lib Γ tag B := literal rfl
  have erased : Mixed.Typed lib Γ (.app .zero (.lam .zero W tag.weaken) first) B := by
    have p := HasType.app (q := .zero) H (hb.weaken W) (.lam H (hb.weaken W) (ht.weaken W)) h
    rwa [Term.instantiate_weaken] at p
  refine ⟨W,h,v,erased,?_⟩
  unfold Usage.Demand
  rw [Usage.scan,Usage.scan]
  exact Usage.Paid.seq (a := Budget.empty) (b := Budget.empty)
    (by unfold Usage.Paid; rw [← Cost.check_iff]; decide +kernel) Usage.Paid.erase

theorem underBinder :
    Mixed.Steps lib.program (n := 0) (.lam .one bit.key.term run) (.lam .one bit.key.term x) :=
  path.map (S := @Mixed.Step 4 lib.program 0) (Term.lam .one (bit.key.term (n := 0))) Mixed.Step.lamR

theorem closedIdentity : Mixed.Checked lib .empty
    (.lam .one bit.key.term x) (.pi .one bit.key.term B) Budget.empty := by
  have h : Mixed.Checked lib .empty (.lam .one bit.key.term run)
      (.pi .one bit.key.term B) Budget.empty := by
    apply (checks_iff ..).mpr
    exact ⟨trivial,.lam (.var (i := Slot.decl 0)) (.var (i := Slot.decl 0)) source.2.1,
      by decide +kernel⟩
  exact Mixed.Checked.preserve (Library.loaded choiceAdmitted) h underBinder

end Capture

namespace Indexed
-- Open p, P, the two methods and the child. The selector's parameter
-- can reduce independently of the parameter on the constructor.
abbrev D := chain false
abbrev l₁ : Locals 7 1 := .push .empty unit.key.term
abbrev l₂ := l₁.push D.motive

def methodAt {n} (c : D.Ctor) (p P : Term (7+n)) :=
  let s := Subst.ofLocals (n := 1) (Nat.le_refl 7) (fun _ => p)
  D.method ((D.head D.key).subst s) P ((D.head c.key).subst s) s c.fields

def l₃ := l₂.push (methodAt D.ctors[0] (.var 1) (.var 0))
def l₄ := l₃.push (methodAt D.ctors[1] (.var 2) (.var 1))
def L := l₄.push (.app .zero (.app .zero D.key.term (.var 3)) (.var 3))
abbrev T₅ := Term (7+5)
def op : T₅ := Dispatch.block D [.var 4] (.var 3) [.var 2,.var 1]
def value : T₅ := .app .one (.app .zero (.var (Slot.decl (d := 7) (n := 5) 5)) (.var 4)) (.var 0)
def lhs : T₅ := .app .one (.app .zero op (.var 4)) value
def rhs : T₅ := .app .one (.app .zero (.var 1) (.var 0)) (.app .one (.app .zero op (.var 4)) (.var 0))
def result : T₅ := .app .zero (.app .zero (.var 3) (.var 4)) value
def limit : Budget 5 := Budget.extend .one (Budget.extend .many
  (Budget.extend .many Budget.empty))

theorem loaded : ds.load = true := Library.loaded admitted

theorem extend {n} {l : Locals 7 n} {t : Term (7+n)} (v : l.Valid ds.signature (Literal.literal 7))
    (i : Nat) (e : Literal.infer (l.context ds.signature) t = some (.univ i)) :
    (l.push t).Valid ds.signature (Literal.literal 7) :=
  ⟨v,i,Mixed.atLocals loaded v e⟩

set_option maxHeartbeats 1000000 in
theorem valid : L.Valid ds.signature (Literal.literal 7) := by
  have a : l₁.Valid ds.signature (Literal.literal 7) :=
    ⟨trivial,0,Library.check_term loaded rfl _⟩
  have b : l₂.Valid ds.signature (Literal.literal 7) := extend a 1 rfl
  have c : l₃.Valid ds.signature (Literal.literal 7) := extend b 0 rfl
  have d : l₄.Valid ds.signature (Literal.literal 7) := extend c 0 rfl
  exact extend d 0 rfl

theorem source : Mixed.Checked ds L lhs result limit := by
  refine (checks_iff ..).mpr ⟨(Mixed.ofLiteral valid),?_,by decide +kernel⟩
  exact Literal.transport _ (Mixed.atLocals loaded valid (by decide +kernel))

theorem open_step : Mixed.Checked ds L rhs result limit :=
  Mixed.Checked.preserve loaded source (.snoc .nil (.root (by decide +kernel)))

def betaP : T₅ := .app .one (.lam .one unit.key.term (.var 0)) (.var 4)
def nodeAt (p : T₅) := Term.app .one
  (.app .zero (.var (Slot.decl (d := 7) (n := 5) 5)) p) (.var 0)
def familyAt (p : T₅) := Term.app .zero (.app .zero D.key.term p) p
def peak : T₅ := .app .one (.app .zero op (.var 4)) (nodeAt betaP)
def middle : T₅ := .app .one (.app .zero (.var 1) (.var 0))
  (.app .one (.app .zero op betaP) (.var 0))
def expected : T₅ := .app .zero (.app .zero (.var 3) (.var 4)) (nodeAt betaP)

theorem lit {t a : T₅} (h : Literal.infer (L.context ds.signature) t = some a) :
    Mixed.Typed ds (L.context ds.signature) t a := Literal.transport _ (Mixed.atLocals loaded valid h)

set_option maxHeartbeats 1200000 in
theorem unequal : Mixed.Checked ds L peak expected limit := by
  have w := Mixed.Ready.ofValid source.1 loaded
  have k : Mixed.Conv ds.program betaP (.var (4 : Fin (7+5))) := .red .beta
  have eq : Mixed.Conv ds.program (familyAt betaP) (familyAt (.var 4)) := .app _ (.app _ (.refl _) k) k
  have ctor : Mixed.Typed ds (L.context ds.signature)
      (.app .zero (.var (Slot.decl (d := 7) (n := 5) 5)) betaP)
      (.pi .one (familyAt betaP) (familyAt betaP).weaken) := lit rfl
  have child : Mixed.Typed ds (L.context ds.signature) (.var 0) (familyAt (.var 4)) := .var
  have node := w.apply ctor child eq.symm
  rw [Term.instantiate_weaken] at node
  have elim : Mixed.Typed ds (L.context ds.signature) (.app .zero op (.var 4))
      (.pi .one (familyAt (.var 4)) (.app .zero (.app .zero (.var 4) (.var 5)) (.var 0))) := lit rfl
  exact (checks_iff ..).mpr ⟨source.1,w.apply elim node eq,by decide +kernel⟩

theorem bothPaths : Mixed.Steps ds.program peak lhs ∧ Mixed.Steps ds.program peak middle ∧
    Mixed.Steps ds.program lhs rhs ∧ Mixed.Steps ds.program middle rhs ∧
    Mixed.Checked ds L rhs expected limit := by
  have left : Mixed.Steps ds.program peak lhs := .snoc .nil (.appR (.appL (.appR .beta)))
  have right : Mixed.Steps ds.program peak middle := .snoc .nil (.root (by decide +kernel))
  have finish : Mixed.Steps ds.program middle rhs := .snoc .nil (.appR (.appL (.appR .beta)))
  exact ⟨left,right,.snoc .nil (.root (by decide +kernel)),finish,
    Mixed.Checked.preserve loaded unequal (right.trans finish)⟩

end Indexed

namespace Negative
theorem preservedLoop : Mixed.Checked blocks .empty loop empty.key.term Budget.empty := by
  have h : Mixed.Checked blocks .empty loop empty.key.term Budget.empty :=
    (checks_iff ..).mpr ⟨trivial,Mixed.Typed.ofBeta typed,by decide +kernel⟩
  have path : Mixed.Steps blocks.program loop loop := .snoc (.snoc .nil (.root cycle.1)) .beta
  exact Mixed.Checked.preserve loads h path
end Negative
end DeclarationTests
