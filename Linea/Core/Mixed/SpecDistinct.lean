import Linea.Core.Mixed.SpecBase

/-! Check the identities retained in a resolved branch. `distinct_sound`
gives unique block identities and unique seed levels within each receiver
under every assignment satisfying the branch's disequalities. -/
namespace Linea.Core.Mixed.Spec
variable {p d : Nat} {L : Scheme.Labels p} {xs : Scheme.Apart p} {ρ : Scheme.Val p}

/-- Tuples differ when they have different lengths or one coordinate
is known to differ. Other coordinates may coincide. -/
private def apartTuple (L : Scheme.Labels p) (xs : Scheme.Apart p) :
    List Nat → List Nat → Bool
  | [], [] => false
  | u :: us, v :: vs => Scheme.apart xs (L u) (L v) || apartTuple L xs us vs
  | _, _ => true

private theorem apartTuple_sound (h : Scheme.Valid xs ρ) {us vs : List Nat}
    (ok : apartTuple L xs us vs = true) :
    us.map (Scheme.assign L ρ) ≠ vs.map (Scheme.assign L ρ) := by
  intro eq
  induction us generalizing vs with
  | nil => cases vs <;> contradiction
  | cons u us ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨heads,tails⟩ := List.cons.inj eq
      rcases Bool.or_eq_true_iff.mp ok with diff | rest
      · exact Scheme.apart_sound h diff heads
      · exact ih rest tails

def distinct (L : Scheme.Labels p) (xs : Scheme.Apart p) (ds : Library d) : Bool :=
  decide (ds.Pairwise fun a b =>
    a.id.origin ≠ b.id.origin ∨ apartTuple L xs a.id.levels b.id.levels = true) &&
  ds.all fun
    | .data _ => true
    | .codata B => decide (B.intros.Pairwise fun i j =>
        Scheme.apart xs (L i.level) (L j.level) = true)

private theorem block_id (f : Nat → Nat) (b : Block d) : (block f b).id = ident f b.id := by
  cases b with
  | data => rfl
  | codata B =>
    obtain ⟨_,_,_,_,ix,_,_,_,_⟩ := B
    cases ix <;> rfl

theorem distinct_sound {ds : Library d} (h : Scheme.Valid xs ρ) (ok : distinct L xs ds = true) :
    ((table (Scheme.assign L ρ) ds).map Block.id).Nodup ∧
    ∀ B, Block.codata B ∈ ds → ((receiver (Scheme.assign L ρ) B).intros.map Intro.level).Nodup := by
  obtain ⟨ids,seeds⟩ := Bool.and_eq_true_iff.mp ok
  constructor
  · rw [table, List.nodup_iff_pairwise_ne, List.pairwise_map, List.pairwise_map]
    apply List.Pairwise.imp _ (of_decide_eq_true ids)
    intro a b apart eq
    rw [block_id, block_id] at eq
    rcases apart with origin | levels
    · have same := congrArg InstanceId.origin eq
      exact origin same
    · exact apartTuple_sound h levels (congrArg InstanceId.levels eq)
  · intro B mem
    have pairs : B.intros.Pairwise fun i j => Scheme.apart xs (L i.level) (L j.level) = true :=
      of_decide_eq_true (List.all_eq_true.mp seeds _ mem)
    obtain ⟨_,_,_,_,ix,_,_,_,_⟩ := B
    cases ix <;> rw [receiver, List.nodup_iff_pairwise_ne, List.pairwise_map, List.pairwise_map]
    all_goals exact pairs.imp fun a => Scheme.apart_sound h a

end Linea.Core.Mixed.Spec
