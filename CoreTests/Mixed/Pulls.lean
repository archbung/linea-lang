import Linea.Core.Mixed.Scripts

/-! A monomorphic Core instance of sourcePull on alternating bits.
Bounded checks certify the open reduction templates. The number of
elements consumed by the induction is unbounded. -/
namespace Linea.Core.Mixed.PullTests
open Dispatch (applyArgs)
open Linea.Core.Mixed.Checker

abbrev T (n : Nat) := Term (23+n)
def key (i : Fin 23) : Key 23 := ⟨i.val,i⟩
def h {n} (i : Fin 23) : T n := (key i).term

private def unitF : Family 23 :=
  ⟨key 0,0,.nil,none,0,[⟨key 1,.result .none⟩],key 2,.one,[]⟩
private def bitF : Family 23 :=
  ⟨key 3,0,.nil,none,0,[⟨key 4,.result .none⟩,⟨key 5,.result .none⟩],key 6,.one,[]⟩
private def pairF : Family 23 :=
  ⟨key 7,2,.snoc (.snoc .nil (.univ 0)) (.univ 0),none,0,
    [⟨key 8,.field .one (.var 1) (.field .one (.var 1) (.result .none))⟩],
    key 9,.one,[]⟩
private def natF : Family 23 :=
  ⟨key 10,0,.nil,none,0,[⟨key 11,.result .none⟩,
    ⟨key 12,.child .one .none (.result .none)⟩],key 13,.one,[]⟩
private def listF : Family 23 :=
  ⟨key 14,1,.snoc .nil (.univ 0),none,0,[⟨key 15,.result .none⟩,
    ⟨key 16,.field .one (.var 0) (.child .one .none (.result .none))⟩],
    key 17,.one,[]⟩
private def sourceF : Receiver 23 :=
  ⟨⟨5,[0]⟩,key 18,1,.snoc .nil (.univ 0),none,0,
    [⟨key 19,.one,.layer ⟨⟨2,[0,0]⟩,1,1,[.var 0],none⟩⟩,
     ⟨key 20,.one,.fixed (h 0)⟩],key 21,[⟨key 22,0⟩]⟩
def ds : Library 23 :=
  [.data ⟨⟨0,[]⟩,unitF⟩, .data ⟨⟨1,[]⟩,bitF⟩, .data ⟨⟨2,[0,0]⟩,pairF⟩,
   .data ⟨⟨3,[]⟩,natF⟩, .data ⟨⟨4,[0]⟩,listF⟩, .codata sourceF]

example : admit ds = true := by decide +kernel

variable {n : Nat}

def pair (a b : T n) : T n := applyArgs (h 7) [(.zero,a),(.zero,b)]
def mk (a b x y : T n) : T n := applyArgs (h 8) [(.zero,a),(.zero,b),(.one,x),(.one,y)]
def R : T n := .app .zero (h 18) (h 3)
def bit (b : Bool) : T n := if b then h 5 else h 4
private def branch (a x y : T n) : T n :=
  .lam .one (h 3) (applyArgs (@h (n+1) 6)
    [(.zero,.lam .zero (@h (n+1) 3) a.weaken.weaken),(.one,x.weaken),(.one,y.weaken),(.one,.var 0)])
private def send : T n :=
  branch (pair (h 3) (h 3)) (mk (h 3) (h 3) (h 4) (h 5)) (mk (h 3) (h 3) (h 5) (h 4))
private def stop : T n := branch (h 0) (h 1) (h 1)
def source (b : Bool) : T n :=
  applyArgs (h 22) [(.zero,h 3),(.zero,h 3),(.many,send),(.many,stop),(.one,bit b)]
def next (s : T n) : T n := applyArgs (h 19) [(.zero,h 3),(.one,s)]
def close (s : T n) : T n := applyArgs (h 20) [(.zero,h 3),(.one,s)]

private theorem reduced {x y : T n} (cert : (search ds x 24).map Subtype.val = some y) :
    Steps (program ds) x y := by
  obtain ⟨r,_,eq⟩ := Option.map_eq_some_iff.mp cert
  exact eq ▸ r.property.1

theorem checked (b : Bool) : Judgment ds .empty (source b) R Budget.empty := by
  apply accepted (r := tryCheck ds 8 .empty (source b) R Budget.empty)
  cases b <;> decide +kernel

theorem next_step (b : Bool) : Steps (program ds) (n := 0) (next (source b))
    (mk (h 3) R (bit b) (source (!b))) := by
  apply reduced
  cases b <;> decide +kernel

theorem close_step (b : Bool) : Steps (program ds) (n := 0) (close (source b)) (h 1) := by
  apply reduced
  cases b <;> decide +kernel

def bits : T n := .app .zero (h 14) (h 3)
def nil : T n := .app .zero (h 15) (h 3)
def cons (x xs : T n) : T n := applyArgs (h 16) [(.zero,h 3),(.one,x),(.one,xs)]
def output : T n := pair bits R
def done (xs s : T n) : T n := mk bits R xs s
def succ (k : T n) : T n := .app .one (h 12) k

private def unpack (a : T n) (f p : T n) : T n :=
  applyArgs (h 9) [(.zero,a),(.zero,R),(.zero,.lam .zero (pair a R) (@output (n+1))),
    (.one,f),(.one,p)]

private def finish (x p : T n) : T n :=
  unpack bits (.lam .one bits (.lam .one (@R (n+1))
    (@done (n+2) (cons x.weaken.weaken (.var 1)) (.var 0)))) p

private def resultFn : T n := .pi .one R (@output (n+1))
private def base : T n := .lam .one R (@done (n+1) nil (.var 0))
private def stepFn : T n :=
  .lam .zero (h 10) (.lam .one (@resultFn (n+1)) (.lam .one (@R (n+2))
    (@unpack (n+3) (h 3)
      (.lam .one (h 3) (.lam .one (@R (n+4))
        (@finish (n+5) (.var 1) (.app .one (.var 3) (.var 0)))))
      (next (.var 0)))))

def pullFn : T n :=
  applyArgs (h 13) [(.zero,.lam .zero (h 10) (@resultFn (n+1))),(.many,base),(.many,stepFn)]
def pull (k s : T n) : T n := .app .one (.app .one pullFn k) s

private theorem pullFn_checked :
    Judgment ds .empty pullFn (.pi .one (h 10) (@resultFn 1)) Budget.empty := by
  apply accepted (r := tryCheck ds 8 .empty pullFn (.pi .one (h 10) (@resultFn 1)) Budget.empty)
  decide +kernel

private theorem base_step (b : Bool) :
    Steps (program ds) (n := 0) (pull (h 11) (source b)) (done nil (source b)) := by
  apply reduced
  cases b <;> decide +kernel

private theorem succ_template (b : Bool) :
    Steps (program ds) (n := 1) (pull (succ (.var 0)) (source b))
      (finish (bit b) (pull (.var 0) (source (!b)))) := by
  apply reduced
  cases b <;> decide +kernel

private theorem finish_template (b : Bool) :
    Steps (program ds) (n := 2) (finish (bit b) (done (.var 1) (.var 0)))
      (done (cons (bit b) (.var 1)) (.var 0)) := by
  apply reduced
  cases b <;> decide +kernel

private theorem open_pull (k : T 0) (b : Bool) (x : T 1) :
    (pull x (source b)).instantiate k = @pull 0 (x.instantiate k) (source b) := by
  have lift : @pullFn 1 = (@pullFn 0).weaken := by decide +kernel
  simp only [pull, lift, Term.open_app, Term.instantiate_weaken]
  cases b <;> rfl

private theorem open_finish (k : T 0) (b : Bool) (x : T 1) :
    (finish (bit b) x).instantiate k = @finish 0 (bit b) (x.instantiate k) := by
  cases b <;> rfl

private theorem succ_step (k : T 0) (b : Bool) :
    Steps (program ds) (n := 0) (pull (succ k) (source b))
      (finish (bit b) (pull k (source (!b)))) := by
  have tr : Steps (program ds) (n := 0)
      ((pull (succ (.var 0)) (source b)).instantiate k)
      ((finish (bit b) (pull (.var 0) (source (!b)))).instantiate k) :=
    (succ_template b).subst (Subst.preserves_instantiate (n := 0) k)
  rw [open_pull, open_finish, open_pull] at tr
  exact tr

private theorem finish_step (b : Bool) (xs s : T 0) :
    Steps (program ds) (n := 0) (finish (bit b) (done xs s))
      (done (cons (bit b) xs) s) := by
  have tr := (finish_template b).subst (Subst.preserves_ofLocals (m := 0) (Nat.le_refl 23)
    (fun i => if i.val == 0 then s else xs))
  cases b <;> exact tr

def count : Nat → T 0
  | 0 => h 11
  | k+1 => succ (count k)

def items : List Bool → T 0
  | [] => nil
  | x :: xs => cons (bit x) (items xs)

def values : Nat → Bool → List Bool
  | 0,_ => []
  | k+1,b => b :: values k (!b)

def rest : Nat → Bool → Bool
  | 0,b => b
  | k+1,b => rest k (!b)

theorem pulls (k : Nat) (b : Bool) :
    Steps (program ds) (n := 0) (pull (count k) (source b))
      (done (items (values k b)) (source (rest k b))) := by
  induction k generalizing b with
  | zero => exact base_step b
  | succ k ih =>
    exact (succ_step (count k) b).trans
      (((ih (!b)).map (finish (bit b)) Step.appR).trans (finish_step b _ _))

private theorem applyChecked {f x a c : T 0}
    (fn : Judgment ds .empty f (.pi .one a c.weaken) Budget.empty)
    (arg : Judgment ds .empty x a Budget.empty) :
    Judgment ds .empty (.app .one f x) c Budget.empty :=
  let cursor : Runtime.Script.Cursor ds := ⟨x,a,arg⟩
  (cursor.plug ⟨f,c,.one,by decide,fn⟩).checked

theorem next_checked (b : Bool) :
    Judgment ds .empty (next (source b)) (pair (h 3) R) Budget.empty := by
  apply accepted (r := tryCheck ds 8 .empty (next (source b)) (pair (h 3) R) Budget.empty)
  cases b <;> decide +kernel

theorem close_checked (b : Bool) :
    Judgment ds .empty (close (source b)) (h 0) Budget.empty := by
  apply accepted (r := tryCheck ds 8 .empty (close (source b)) (h 0) Budget.empty)
  cases b <;> decide +kernel

private theorem count_checked (k : Nat) :
    Judgment ds .empty (count k) (h 10) Budget.empty := by
  induction k with
  | zero =>
    apply accepted (r := tryCheck ds 8 .empty (h 11) (h 10) Budget.empty)
    decide +kernel
  | succ k ih =>
    apply applyChecked (f := h 12) _ ih
    apply accepted (r := tryCheck ds 8 .empty (h 12) (.pi .one (h 10) (@h 1 10)) Budget.empty)
    decide +kernel

theorem pull_checked (k : Nat) (b : Bool) :
    Judgment ds .empty (pull (count k) (source b)) output Budget.empty :=
  applyChecked (applyChecked (c := resultFn) pullFn_checked (count_checked k)) (checked b)

private abbrev NF (t : T 0) := Marked.Normal (program ds) (n := 0) t

private theorem fixedNormal {t : T 0} (cert : (search ds (n := 0) t 1).isSome = true) :
    NF t := by
  unfold search at cert
  split at cert
  · assumption
  · contradiction

private theorem inertApp {q} {f y x : T 0}
    (left : NF (.app q f y)) (right : NF x)
    (inert : Mixed.step (program ds) (n := 0) (.app .one (.app q f y) x) = none) :
    NF (.app .one (.app q f y) x) := by
  intro _ e
  cases e with
  | root step => rw [inert] at step; contradiction
  | appL step => exact left step
  | appR step => exact right step

private theorem inert (i : Fin 23) {f x : T 0} (xs : Dispatch.Args 23)
    (view : Dispatch.view (n := 0) (d := 23) f [] = some (i,xs))
    (absent : (lookup (program ds) i).isNone = true) :
    Mixed.step (program ds) (n := 0) (.app .one f x) = none := by
  rw [Mixed.step,view]
  cases Dispatch.view (d := 23) (n := 0) x [] with
  | none => rfl
  | some v =>
    cases v
    simp [Option.isNone_iff_eq_none.mp absent]

private theorem items_normal (xs : List Bool) : NF (items xs) := by
  induction xs with
  | nil => apply fixedNormal; decide +kernel
  | cons x xs ih =>
    refine inertApp ?_ ih ?_
    · apply fixedNormal
      cases x <;> decide +kernel
    · exact inert 16 [(.zero,@h 0 3),(.one,@bit 0 x)] rfl (by decide +kernel)

private theorem done_normal (xs : List Bool) (b : Bool) : NF (done (items xs) (source b)) := by
  apply inertApp
  · refine inertApp ?_ (items_normal xs) ?_
    · apply fixedNormal; decide +kernel
    · exact inert 8 [(.zero,@bits 0),(.zero,@R 0)] rfl (by decide +kernel)
  · apply fixedNormal
    cases b <;> decide +kernel
  · exact inert 8 [(.zero,@bits 0),(.zero,@R 0),(.one,items xs)] rfl (by decide +kernel)

theorem evaluated (k : Nat) (b : Bool) :
    (evaluateTotal (pull_checked k b)).value = done (items (values k b)) (source (rest k b)) :=
  ((evaluateTotal (pull_checked k b)).uniqueValue (pulls k b) (done_normal _ _)).symm

private theorem partition (m k : Nat) (b : Bool) :
    values (m+k) b = values m b ++ values k (rest m b) ∧
      rest (m+k) b = rest k (rest m b) := by
  induction m generalizing b with
  | zero => rw [Nat.zero_add]; exact ⟨rfl,rfl⟩
  | succ m ih =>
    rw [Nat.succ_add]
    exact ⟨congrArg (List.cons b) (ih (!b)).1,(ih (!b)).2⟩

/-- Both segments start at checked sources. Their lists concatenate
to the uninterrupted result and both runs leave exactly the same producer. -/
theorem split_pull (m k : Nat) (b : Bool) :
    let first := values m b
    let pause := rest m b
    let last := values k pause
    let final := source (n := 0) (rest k pause)
    (evaluateTotal (pull_checked m b)).value = done (items first) (source pause) ∧
    (evaluateTotal (pull_checked k pause)).value = done (items last) final ∧
    (evaluateTotal (pull_checked (m+k) b)).value = done (items (first ++ last)) final := by
  refine ⟨evaluated m b,evaluated k (rest m b),?_⟩
  rw [evaluated, (partition m k b).1, (partition m k b).2]

private def firstBit : T 0 → Option (T 0)
  | .app _ (.app _ _ (.app _ (.app _ _ x) _)) _ => some x
  | _ => none

/-- Restarting at the old seed after one pull gives the wrong first bit
at every positive length, even though both programs check. -/
theorem restart_wrong (k : Nat) (b : Bool) :
    firstBit (evaluateTotal (pull_checked (k+1) (rest 1 b))).value ≠
    firstBit (evaluateTotal (pull_checked (k+1) b)).value := by
  rw [evaluated, evaluated]
  change some (@bit 0 (!b)) ≠ some (@bit 0 b)
  cases b <;> decide +kernel

end Linea.Core.Mixed.PullTests
