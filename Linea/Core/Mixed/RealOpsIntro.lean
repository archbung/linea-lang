import Linea.Core.Mixed.OfferCodeSite
import Linea.Core.Mixed.RealOpsReceiver

/-! The producer callback returns to its own global slot. Induct on
the depth of the requested result, keeping the initial index and state
arbitrary so that a reply can change both. -/
namespace Linea.Core.Mixed.Real
open Semantics Domain GraphBase GraphBuild Operations

variable {d : Nat} {ds : Library d} {codes : Val d} {B : Receiver d} {I : Intro d}
    {e : Val (d+B.arity)} {S : D} {ys : List D}

def Sends (B : Receiver d) (e : Val (d+B.arity)) (S g : D) (X : D → D) :=
  ∀ i, valid B.index e i → ∀ x, H x (atArg B.index.isSome S i) →
    H (app (atArg B.index.isSome g i) x) (X i)

def MethodLaws (cat : Catalog d) (B : Receiver d) (e : Val (d+B.arity)) :=
  ∀ m ∈ B.methods, ∀ i, valid B.index e i →
    OfferLaws cat B e m.result (ext B.index e i)

private theorem feed_callback (b : Bool) (g i x : D) (xs : List D) :
    app (atArg b (feed g xs) i) x = feed g (xs ++ indices b i ++ [x]) := by
  rw [at_feed,feedAppend,feedAppend]
  rfl

/-- At the successor depth, unfold the generated slot once. Every
method then uses the induction hypothesis for the same callback at
the previous depth, including under a sequence of requests. -/
theorem introCuts (ok : load ds = true) (hb : Block.codata B ∈ ds) (hi : I ∈ B.intros)
    (fit : Fits (world ds codes) B.params e)
    (maps : MethodLaws (catalog ds) B e)
    (hs : H S (den (seedTy B.index.isSome (B.index.getD (.univ 0)) I.level) e))
    (len : ys.length = B.methods.length)
    (steps : ∀ m (j : Nat), B.methods[j]? = some m → ∃ f, ys[j]? = some f ∧
      H f (den (Observation.transition (k := B.arity) (catalog ds) I.level B.index m) (push e S)))
    (n : Nat) : Sends B e S (feed (Graph.globals ds codes I.key.level) (prefixArgs B e S ys))
      (Cuts.cut (offers (catalog ds) B e) n) := by
  have h := offers_laws_of_methods maps
  induction n with
  | zero => exact fun i _ _ _ => h.zeroH i _
  | succ n ih =>
    intro i hi' x hx
    rw [feed_callback,Graph.get_intro ok hb hi,Graph.feed_intro _ _ _ _ _ (input_len len i x),
      Graph.results]
    apply h.succH n hi'
    apply offers_pack (h.small _ (Cuts.cutC n) (h.cutU n) i hi') (List.length_map _)
    intro m j hj
    obtain ⟨f,hf,hstep⟩ := steps m j hj
    rw [List.getElem?_map,hj,Option.map_some]
    refine ⟨_,rfl,?_⟩
    rw [responseEq ok hb hi fit pinned len hj hf]
    apply (maps m (List.mem_of_getElem? hj) i hi').action hi (fun _ h' => seedAt hs h')
      (Cuts.cutC n) (h.cutU n) ih
    exact transitionApply hstep hi' hx

theorem introReal (ok : load ds = true) (hb : Block.codata B ∈ ds) (hi : I ∈ B.intros)
    (shared : world ds codes (Slot.decl (n := 0) B.key.level) =
      receiverInterp (catalog ds) B (world ds codes))
    (maps : ∀ e, Fits (world ds codes) B.params e → MethodLaws (catalog ds) B e)
    (s : Sorted (den (introType (catalog ds) B I) (world ds codes))) :
    H (Graph.globals ds codes I.key.level) (den (introType (catalog ds) B I) (world ds codes)) := by
  rw [Observation.introEq] at s ⊢
  apply opened s
  intro e fit st
  apply piIntro st
  intro S hs su
  apply methodsIntro su
  intro ys len steps sv
  apply finishIntro sv
  intro i hi' x hx
  have h := offers_laws_of_methods (maps e fit)
  rw [headDen fit shared,at_carrier h.carrierC hi',params_feed fit]
  apply (h.allCuts i hi' _).mpr
  intro n
  have cuts := introCuts ok hb hi fit (maps e fit) hs len steps n i hi' x hx
  rw [prefixArgs,feedAppend,feedAppend] at cuts
  exact cuts

theorem receiverEntries (ok : load ds = true) (hb : Block.codata B ∈ ds)
    (rc : codes B.key.level = receiverInterp (catalog ds) B (world ds codes))
    (maps : ∀ e, Fits (world ds codes) B.params e → MethodLaws (catalog ds) B e)
    {k : Key d} {T : Term d} (row : (k,T) ∈ (Block.codata B).entries (catalog ds))
    (s : Sorted (den T (world ds codes))) :
    H (world ds codes (Slot.decl (n := 0) k.level)) (den T (world ds codes)) := by
  have laws := fun e fit => offers_laws_of_methods (maps e fit)
  have shared := (pinned (ds := ds) (codes := codes) B.key.level).trans
    ((Graph.get_receiver ok hb).trans rc)
  rw [Block.entries,List.mem_cons,List.mem_append,List.mem_cons] at row
  rcases row with eq | row | eq | row
  · cases eq
    rw [shared]
    exact receiverReal laws s
  · obtain ⟨m,hm,eq⟩ := List.mem_map.mp row
    cases eq
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hm
    have hit : B.methods[j]? = some m := List.getElem?_eq_some_iff.mpr ⟨hj,eq⟩
    have mem : (m,j) ∈ B.methods.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hit
    rw [pinned,Graph.get_observer ok hb mem]
    exact observerReal laws shared hit s
  · cases eq
    rw [pinned,Graph.get_roll ok hb]
    exact rollReal laws shared s
  · obtain ⟨i,hi,eq⟩ := List.mem_map.mp row
    cases eq
    rw [pinned]
    exact introReal ok hb hi shared maps s

end Linea.Core.Mixed.Real
