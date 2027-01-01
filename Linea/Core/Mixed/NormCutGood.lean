import Linea.Core.Mixed.NormCoverCuts

/-! Within a single ordinary interpretation, comparison at convertible
domains follows directly from conversion. No smaller universe graph is
required for coherence or for changing a marked predicate on unused indices. -/
namespace Linea.Core.Mixed.Marked
variable {d n k : Nat} {ds : Library d} {b c : Bool}
  {M : Ordinary (program ds)} {I : Indices d n} {X Y : FamilyAt d n}
  {s : Subst (d+k) (d+n)} {F : Term (d+n)}

private def ordinaryRel (M : Ordinary (program ds)) : Rel d :=
  fun a P => P = fun x => M.Comp x a

private theorem ordinaryAgreement (M : Ordinary (program ds)) :
    CoverAgreement ds (ordinaryRel M) (ordinaryRel M) := by
  intro n a b P Q hp hq e
  unfold ordinaryRel at hp hq
  rw [hp,hq]
  funext x
  exact propext ⟨fun h => M.conv h e, fun h => M.conv h e.symm⟩

private theorem ordinaryDomain (M : Ordinary (program ds)) (a : Term (d+n)) :
    DomainCover M (ordinaryRel M) a := fun _ _ => rfl

private theorem formedReply {p : Reply d b k} (h : ReplyForm M I F p s) :
    ReplyCover M (ordinaryRel M) I p s := by
  induction p generalizing n with
  | direct i =>
    have e := h.2 id LocalRen.id
    cases i <;> simp only [indexAt,Option.map,Term.rename_id] at e ⊢ <;> exact e
  | bind _ _ _ ih =>
    exact ⟨ordinaryDomain _ _, fun r hr y hy => ih (h.2.2 r hr y hy)⟩

private theorem formedRow {row : ResponseRow d c b k} (h : RowForm M I F row s) :
    RowCover M (ordinaryRel M) I row s := by
  induction row generalizing n with
  | result => trivial
  | field _ _ _ ih =>
    exact ⟨ordinaryDomain _ _, fun r hr y hy => ih (h.2 r hr y hy)⟩
  | child _ _ _ ih => exact ⟨formedReply h.1, fun r hr y => ih (h.2 r hr y)⟩

private theorem formedResult {res : Result d b k} (h : ResultForm M none I F s res) :
    ResultCover M (ordinaryRel M) I F s res := by
  induction res generalizing n with
  | fixed => exact ordinaryDomain _ _
  | direct => exact h.2
  | layer L =>
    obtain ⟨D,e,f⟩ := h
    intro T et a ha row hm
    cases e.symm.trans et
    exact formedRow (f.rows a ha row hm)
  | request _ _ _ ih =>
    exact ⟨ordinaryDomain _ _, fun r hr y hy => ih (h.2.2 r hr y hy)⟩

/-- Only the indices reached in a formed result need agree. -/
theorem resultAt_ext {res : Result d b k} (h : ResultForm M none I F s res)
    (agree : ∀ {m} (r : Ren (d+n) (d+m)), LocalRen r → ∀ i, I r i → X r i = Y r i)
    (good : Good (program ds) I X) : resultAt M none X F s res = resultAt M none Y F s res := by
  refine resultAgreement (formedResult h) (formedResult h) (ordinaryAgreement M) ?_
    (fun _ => .refl _) (.refl _)
  intro m r hr i j hi hj e
  refine Eq.trans ?_ (agree r hr j hj)
  cases i <;> cases j
  · rfl
  · contradiction
  · contradiction
  · exact good.conv r hr _ _ hi hj e

private theorem anyReply (p : Reply d b k) :
    ReplyCover M (ordinaryRel M) (fun _ _ => True) p s := by
  induction p generalizing n with
  | direct => trivial
  | bind _ _ _ ih => exact ⟨ordinaryDomain _ _, fun _ _ _ _ => ih⟩

private theorem anyRow (row : ResponseRow d c b k) :
    RowCover M (ordinaryRel M) (fun _ _ => True) row s := by
  induction row generalizing n with
  | result => trivial
  | field _ _ _ ih => exact ⟨ordinaryDomain _ _, fun _ _ _ _ => ih⟩
  | child _ _ _ ih => exact ⟨anyReply _, fun _ _ _ => ih⟩

private theorem anyResult (res : Result d b k) :
    ResultCover M (ordinaryRel M) (fun _ _ => True) F s res := by
  induction res generalizing n with
  | fixed => exact ordinaryDomain _ _
  | direct => trivial
  | layer => exact fun _ _ _ _ row _ => anyRow row
  | request _ _ _ ih => exact ⟨ordinaryDomain _ _, fun _ _ _ _ => ih⟩

variable {B : Receiver d} {p : Subst (d+B.arity) (d+n)} {l : Nat}

/-- For coherence of one interpretation, use every index and all
ordinary predicates. This does not assert formation of the domains. -/
theorem cutGood (ok : load ds = true) : Good (program ds) I (cut M B p l) := by
  have h : AllMethods M B p (fun _ _ => True) (ordinaryRel M) :=
    ⟨fun _ _ _ _ _ _ => trivial, fun _ _ _ _ a _ => anyResult a.result⟩
  refine ⟨fun _ _ _ _ => cut_cand ok, ?_, fun _ _ _ hs _ _ _ hx => cut_rename hs hx⟩
  intro m r hr i j _ _ e
  exact cutAgreement h h (ordinaryAgreement M) (fun _ => .refl _) l
    r hr (some i) (some j) trivial trivial e

theorem receiverGood (ok : load ds = true) : Good (program ds) I (receiver M B p) :=
  goodInter (fun _ => cutGood ok)

end Linea.Core.Mixed.Marked
