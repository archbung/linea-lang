import Linea.Core.Mixed.Static
import Linea.Core.Mixed.Roots

/-! Conversion at a receiver determines all erased parameter images,
including the optional index. No typing premise is needed. -/
namespace Linea.Core.Mixed
open Dispatch (applyArgs head uniform)
variable {d n k : Nat} {ds : Library d}

def Receiver.head (B : Receiver d) : Term (d+B.arity) :=
  B.params.applyTo B.key.term (fun i => .var (Slot.loc i))

def Receiver.atIndex (b : Bool) (R : Term (d+k)) : Term (d+depth k b) :=
  match b with
  | false => R
  | true => .app .zero R.weaken (.var (0 : Fin (d+k+1)))

private theorem head_sub (B : Receiver d) {s : Subst (d+B.arity) (d+n)} (hs : Fixed s) :
    B.head.subst s = applyArgs (head B.key.level) (uniform .zero (B.params.values s)) := by
  rw [Receiver.head, Core.Parameters.applied, Key.term, Term.subst, hs B.key.level]
  rfl

theorem Receiver.inject {B : Receiver d} (ok : load ds = true) (hb : Block.codata B ∈ ds)
    {s t : Subst (d+depth B.arity B.index.isSome) (d+n)} (hs : Fixed s) (ht : Fixed t)
    (e : Conv (program ds) ((Receiver.atIndex (d := d) B.index.isSome B.head).subst s)
      ((Receiver.atIndex (d := d) B.index.isSome B.head).subst t)) : Related ds s t := by
  have miss := receiver_rigid ok hb
  generalize B.index.isSome = b at s t
  cases b with
  | false =>
    change Conv _ (B.head.subst s) (B.head.subst t) at e
    erw [head_sub B hs, head_sub B ht] at e
    have rel := (Conv.apps_inj (disjoint ok) miss miss e).2
    exact (Parameters.inject (ds := ds) B.params (xs := []) (ys := []) hs ht
      (by simpa only [List.append_nil] using rel)).1
  | true =>
    have tail {r : Subst (d+(B.arity+1)) (d+n)} (v : Fixed r) :
        Fixed (n := B.arity) (fun i => r i.succ) := by
      intro j
      dsimp only
      rw [← Slot.decl_succ]
      exact v j
    have sub {r : Subst (d+(B.arity+1)) (d+n)} (v : Fixed r) :
        (Receiver.atIndex (d := d) true B.head).subst r =
          applyArgs (Dispatch.head B.key.level)
            (uniform .zero (B.params.values (fun i => r i.succ)) ++ [(.zero,r 0)]) := by
      rw [Dispatch.append, ← head_sub B (tail v)]
      simp only [Receiver.atIndex, Term.subst, Term.weaken, Term.subst_rename]
      rfl
    erw [sub hs, sub ht] at e
    obtain ⟨front,last⟩ := Parameters.inject B.params (tail hs) (tail ht)
      (Conv.apps_inj (disjoint ok) miss miss e).2
    cases last with
    | cons same _ =>
      intro i
      cases i using Fin.cases
      · exact same
      · exact front _

end Linea.Core.Mixed
