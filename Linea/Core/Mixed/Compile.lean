import Linea.Core.Mixed.Data
import Linea.Core.Mixed.Action

/-! Compile a mixed table to ordered dispatch rules. Each observation
has a selection arm for roll and a generated mapper for each intro.
Only the producer spine supplies arguments to either contractum. -/
namespace Linea.Core.Mixed
open Dispatch
variable {d k n : Nat}

def observerGrades (B : Receiver d) :=
  List.replicate (depth B.arity B.index.isSome) Grade.zero

def rollGrades (B : Receiver d) :=
  observerGrades B ++ List.replicate B.methods.length Grade.one

def introGrades (B : Receiver d) :=
  List.replicate (B.arity+1) Grade.zero ++ List.replicate B.methods.length Grade.many ++
    (if B.index.isSome then [.zero] else []) ++ [.one]

/-- Allocate locals for both matched spines, skipping all observer locals. -/
def producerArm (B : Receiver d) (key : Key d) (gs : List Grade)
    (body : ∀ {n}, Args (d+n) → Term (d+n)) : Arm d :=
  let all := observerGrades B ++ gs
  ⟨key.level, gs, all.length, body ((variables d all).drop (observerGrades B).length)⟩

def rollArm (B : Receiver d) (j : Nat) : Arm d :=
  producerArm B B.roll (rollGrades B) fun ys => arg ys ((observerGrades B).length+j)

def underMethodIndex (b : Bool) (t : Term (d+k)) : Term (d+depth k b) :=
  match b with
  | false => t
  | true => t.weaken

/-- After the method parameters and optional index, bind the seed
carrier, callback and offer. The receiver carrier still awaits its
index. Generate once with variables even when the actual carriers agree. -/
def template (cat : Catalog d) (B : Receiver d)
    (res : Result d B.index.isSome (depth B.arity B.index.isSome)) (I : Intro d) :
    Option (Term (d+(depth B.arity B.index.isSome+3))) :=
  let R := B.params.applyTo B.key.term (fun i => .var (Slot.loc i))
  let C := underMethodIndex (d := d) B.index.isSome R
  action (n := depth B.arity B.index.isSome+3) cat I.level res
    (fun i => .var i.succ.succ.succ) (.var 2) C.weaken.weaken.weaken (.var 1) (.var 0)

def applyTemplate (t : Term (k+3)) (s : Subst k n) (S g x : Term n) : Term n :=
  t.subst (Slot.cons x (Slot.cons g (Slot.cons S s)))

/-- The callback closes over the parameters, seed carrier and every
transition. Each successor supplies its own index and seed later. -/
def callback (B : Receiver d) (I : Intro d) (ys : Args (d+n)) :=
  applyArgs I.key.term (ys.take (B.arity+1+B.methods.length))

def currentIndex (B : Receiver d) (ys : Args (d+n)) : Args (d+n) :=
  if B.index.isSome then [(.zero, arg ys (B.arity+1+B.methods.length))] else []

def offer (B : Receiver d) (j : Nat) (ys : Args (d+n)) :=
  let f := arg ys (B.arity+1+j)
  let seed := arg ys (depth (B.arity+1+B.methods.length) B.index.isSome)
  Term.app .one (applyArgs f (currentIndex B ys)) seed

def introContract (B : Receiver d) (j : Nat) (I : Intro d)
    (t : Term (d+(depth B.arity B.index.isSome+3))) (ys : Args (d+n)) :=
  let s := parameters (d := d) (depth B.arity B.index.isSome)
    (ys.take B.arity ++ currentIndex B ys)
  applyTemplate t s (arg ys B.arity) (callback B I ys) (offer B j ys)

def introArm (B : Receiver d) (j : Nat) (I : Intro d)
    (t : Term (d+(depth B.arity B.index.isSome+3))) : Arm d :=
  producerArm B I.key (introGrades B) (introContract B j I t)

def compileMethod (cat : Catalog d) (B : Receiver d)
    (p : Method d B.index.isSome (depth B.arity B.index.isSome) × Nat) : Option (Code d) := do
  let arms ← B.intros.mapM fun I =>
    (template cat B p.1.result I).map (introArm B p.2 I)
  return ⟨p.1.key.level, p.1.grade, observerGrades B, rollArm B p.2 :: arms⟩

def compileBlock (cat : Catalog d) : Block d → Option (Program d)
  | .data a => some (a.family.rules.map dataCode)
  | .codata B => B.methods.zipIdx.mapM (compileMethod cat B)

def compile (cat : Catalog d) : Library d → Option (Program d)
  | [] => some []
  | b :: ds => do
    let rs ← compileBlock cat b
    let rest ← compile cat ds
    return rs ++ rest

theorem compile_data (cat lib : Catalog d) :
    compile cat (lib.map Block.data) = some (dataProgram (lib.map Instance.family)) := by
  induction lib with
  | nil => rfl
  | cons a lib ih =>
    rw [List.map_cons, compile, compileBlock, ih]
    simp [dataProgram]

theorem mapM_keys {α β γ : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (a : α → γ) (b : β → γ) (same : ∀ x y, f x = some y → b y = a x)
    (h : xs.mapM f = some ys) : ys.map b = xs.map a := by
  induction xs generalizing ys with
  | nil =>
    change some [] = some ys at h
    cases h
    rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases e : f x with
    | none => rw [e] at h; contradiction
    | some y =>
      cases g : xs.mapM f with
      | none => rw [e,g] at h; contradiction
      | some zs =>
        rw [e,g] at h
        change some (y :: zs) = some ys at h
        cases h
        rw [List.map_cons, List.map_cons, same x y e, ih g]

theorem compileMethod_keys {cat : Catalog d} {B : Receiver d}
    {p : Method d B.index.isSome (depth B.arity B.index.isSome) × Nat} {r : Code d}
    (h : compileMethod cat B p = some r) :
    r.key = p.1.key.level ∧
      r.arms.map Arm.key = B.roll.level :: B.intros.map (fun I => I.key.level) := by
  unfold compileMethod at h
  cases e : B.intros.mapM (fun I => (template cat B p.1.result I).map (introArm B p.2 I)) with
  | none => rw [e] at h; contradiction
  | some arms =>
    rw [e] at h
    cases h
    refine ⟨rfl, congrArg (List.cons B.roll.level) (mapM_keys _ _ ?_ e)⟩
    intro I a ha
    cases ht : template cat B p.1.result I with
    | none => rw [ht] at ha; contradiction
    | some t => rw [ht] at ha; cases ha; rfl

end Linea.Core.Mixed
