import FLatticePaper.Tiles.LOppPureTwoRunGlue

/-! # Family pieces in the positive pure-two correction

The family stem and head placements have the printed domains. These identities
allow the two endpoint contacts to be read in the connected family list. -/

namespace FLatticePaper.Tiles.LOppPureTwoFamily

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily SurgicalWeak LCorrecProps
open LOppPureTwoGeometry LOppPureTwoExceptions LOppPureTwoStemContact

/-- The spatial move of the positive pure-two correction is zero. -/
theorem plus_move_zero (m k : ℕ) :
    evenLInitOff (word m (k + 1)) true - CorrectedEvenRows.start (word m k) true true +
      CorrectedHeadColumn.evenOff (word m k) true true = 0 := by
  have h := (CorrectedLQOpp.head_moved cellData
    (fun w => domOdo (oddTile w)) (fun w => domOdo (evenTile w))
    (fun w => domOdo (altOddT w)) (fun w => domOdo (altEvenT w)) (word m k) true 0).1
  change ConnectedAltL.eHeadPos (word m k ++ [Digit.three]) true 0 = ConnectedAltL.eHeadPos (word m k) true 0 + _ at h
  rw [← word_succ, head_offset, head_offset] at h
  simp only [Nat.cast_zero, zero_smul, add_zero] at h
  apply add_left_cancel (a := ((0, 2) : Site))
  rw [add_zero]
  exact h.symm

/-- The short family list consists of its first stem, the moved prior
elongated family list, and its last head. -/
theorem short_family_split (D : JointData) (f : Word → JSlice) (m k : ℕ) :
    let v := word m k
    let u := word m (k + 1)
    let pO := fun w => (below f u w).tOdd
    let pE := fun w => (below f u w).tEven
    let aO := fun w => (below f u w).aOdd
    let aE := fun w => (below f u w).aEven
    let prior := evenLPieces D.S (fun w => (below f v w).tOdd) (fun w => (below f v w).tEven)
      (fun w => (below f v w).aOdd) (fun w => (below f v w).aEven) v true true
    let s := evenLInitOff u true - CorrectedEvenRows.start v true true + CorrectedHeadColumn.evenOff v true true
    let a := evenLInitAff u true - CorrectedLAdjacentP.startAff v true true +
      CorrectedHeadHeights.outerAff v true true
    evenLPieces D.S pO pE aO aE u true false =
      stdPiece (regOdo D.S pO pE (regsAt (stripTrailing Digit.three v)).1 true)
          (evenLInitOff u true) (evenLInitAff u true) ::
        (prior.map (CorrectedLAdjacentP.moved s a) ++ [JointRot.eHead D.S pO pE aO aE u true (2 * (k + 1))]) := by
  dsimp only
  have lv : (word m k).length < (word m (k + 1)).length := by
    rw [word_succ]
    simp
  have hcf : evenLPieces D.S (fun w => (below f (word m (k + 1)) w).tOdd)
      (fun w => (below f (word m (k + 1)) w).tEven)
      (fun w => (below f (word m (k + 1)) w).aOdd)
      (fun w => (below f (word m (k + 1)) w).aEven) (word m k) true true =
    evenLPieces D.S (fun w => (below f (word m k) w).tOdd)
      (fun w => (below f (word m k) w).tEven) (fun w => (below f (word m k) w).aOdd)
      (fun w => (below f (word m k) w).aEven) (word m k) true true :=
    CorrectedLAdjacentP.congr_family D.S _ _ _ _ _ _ _ _ (word m k) true true (fun x hx => by
      simp only [JointRot.below_of_lt f (word m (k + 1)) x (hx.trans lv),
        JointRot.below_of_lt f (word m k) x hx, and_self])
  have h := CorrectedLQOppStd.snoc_three_long D.S
    (fun w => (below f (word m (k + 1)) w).tOdd) (fun w => (below f (word m (k + 1)) w).tEven)
    (fun w => (below f (word m (k + 1)) w).aOdd) (fun w => (below f (word m (k + 1)) w).aEven)
    (word m k) true
  rw [← word_succ m k, hcf, word_trailingCount] at h
  exact h

/-- A family stem has the same placed set as its printed standard stem. -/
theorem family_stem_placed (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (f : Word → JSlice) (m k i : ℕ) (hg : JointInduction.GoodBelow D f (word m k).length) :
    (JointRot.eStem D.S (fun w => (below f (word m k) w).tOdd)
      (fun w => (below f (word m k) w).tEven) (word m k) true i).placed =
      (positiveStem m k i).placed := by
  have hd := CorrectedDomainsFamily.reg_dom D hS f (word m k) hg
    (regsAt (stripTrailing Digit.three (word m k))).1 true
    (fun u hu => lt_of_lt_of_le (JointInduction.regsAt_lt _ u (Or.inl hu))
      (JointRot.stripTrailing_length_le _ _))
  change (regOdo D.S (fun w => (below f (word m k) w).tOdd)
      (fun w => (below f (word m k) w).tEven)
      (regsAt (stripTrailing Digit.three (word m k))).1 true).dom.image
        (· + ConnectedAltL.eStemPos (word m k) true i) =
    (regOdo cellData (fun w => domOdo (oddTile w)) (fun w => domOdo (evenTile w))
      (regsAt (stripTrailing Digit.three (word m k))).1 true).dom.image
        (· + ConnectedAltL.eStemPos (word m k) true i)
  rw [hd]

/-- A family head has the same placed set as its printed alternate head. -/
theorem family_head_placed (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (m k i : ℕ) (hg : JointInduction.GoodBelow D f (word m k).length) :
    (JointRot.eHead D.S (fun w => (below f (word m k) w).tOdd)
      (fun w => (below f (word m k) w).tEven) (fun w => (below f (word m k) w).aOdd)
      (fun w => (below f (word m k) w).aEven) (word m k) true i).placed =
      (positiveHead m k i).placed := by
  have hd := CorrectedDomainsFamily.alt_reg_dom D hS hB f (word m k) hg
    (regsAt (stripTrailing Digit.three (word m k))).1 true
    (fun u hu => lt_of_lt_of_le (JointInduction.regsAt_lt _ u (Or.inl hu))
      (JointRot.stripTrailing_length_le _ _))
  change (regOdo D.S (fun w => (below f (word m k) w).aOdd)
      (fun w => (below f (word m k) w).aEven)
      (regsAt (stripTrailing Digit.three (word m k))).1 true).dom.image
        (· + ConnectedAltL.eHeadPos (word m k) true i) =
    (regOdo cellData (fun w => domOdo (altOddT w)) (fun w => domOdo (altEvenT w))
      (regsAt (stripTrailing Digit.three (word m k))).1 true).dom.image
        (· + ConnectedAltL.eHeadPos (word m k) true i)
  rw [hd]

/-- The first piece in the short family split is its stem of index zero. -/
theorem family_first_eq_stem (D : JointData) (f : Word → JSlice) (m k : ℕ) :
    let v := word m k
    let u := word m (k + 1)
    let pO := fun w => (below f u w).tOdd
    let pE := fun w => (below f u w).tEven
    stdPiece (regOdo D.S pO pE (regsAt (stripTrailing Digit.three v)).1 true)
        (evenLInitOff u true) (evenLInitAff u true) =
      JointRot.eStem D.S pO pE u true 0 := by
  dsimp only
  simp [JointRot.eStem, word_strip, altOff, altAff, SurgicalAlt.coeffOff, SurgicalAlt.coeffAffine,
    show ((0, 0) : Site) = 0 from rfl]

/-- A noninitial family head and its printed counterpart have no exceptions. -/
theorem family_head_exc (D : JointData) (f : Word → JSlice) (m k i : ℕ) (hi : i ≠ 0) :
    (JointRot.eHead D.S (fun w => (below f (word m k) w).tOdd)
      (fun w => (below f (word m k) w).tEven) (fun w => (below f (word m k) w).aOdd)
      (fun w => (below f (word m k) w).aEven) (word m k) true i).exc =
      (positiveHead m k i).exc := by
  simp [JointRot.eHead, positiveHead, hi]

private theorem placed_eq_of_domain_offset (p q : Piece) (hdom : p.odo.dom = q.odo.dom)
    (hoff : p.off = q.off) : p.placed = q.placed := by
  simp only [Piece.placed, hdom, hoff]

/-- The moved prior stem and head have the placements needed by the two
endpoint contacts. -/
theorem family_middle_placements (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (f : Word → JSlice) (m k : ℕ) (a : Site)
    (hg : JointInduction.GoodBelow D f (word m k).length) :
    let prior := evenLPieces D.S (fun w => (below f (word m k) w).tOdd)
      (fun w => (below f (word m k) w).tEven) (fun w => (below f (word m k) w).aOdd)
      (fun w => (below f (word m k) w).aEven) (word m k) true true
    (∃ v ∈ prior, (positiveStem m (k + 1) 1).placed = (CorrectedLAdjacentP.moved 0 a v).placed) ∧
      (∃ v ∈ prior, (positiveHead m (k + 1) (2 * (k + 1) - 1)).placed = (CorrectedLAdjacentP.moved 0 a v).placed) := by
  dsimp only
  let pO := fun w => (below f (word m k) w).tOdd
  let pE := fun w => (below f (word m k) w).tEven
  let aO := fun w => (below f (word m k) w).aOdd
  let aE := fun w => (below f (word m k) w).aEven
  have hmove (v : Piece) : (CorrectedLAdjacentP.moved 0 a v).placed = v.placed := by
    simp [CorrectedLAdjacentP.moved, Piece.placed]
  have hstem : (positiveStem m (k + 1) 1).placed = (positiveStem m k 0).placed := by
    apply placed_eq_of_domain_offset
    · simp only [positiveStem, JointRot.eStem, stdPiece, word_strip]
    · change ConnectedAltL.eStemPos (word m (k + 1)) true 1 = ConnectedAltL.eStemPos (word m k) true 0
      rw [stem_offset m (k + 1) 1 (by omega), stem_offset m k 0 (by omega)]
      simp
  have hhead : (positiveHead m (k + 1) (2 * (k + 1) - 1)).placed =
      (positiveHead m k (2 * k + 1)).placed := by
    apply placed_eq_of_domain_offset
    · simp only [positiveHead, JointRot.eHead, word_strip]
    · change ConnectedAltL.eHeadPos (word m (k + 1)) true (2 * (k + 1) - 1) =
        ConnectedAltL.eHeadPos (word m k) true (2 * k + 1)
      have hi : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [hi, head_offset, head_offset]
  constructor
  · refine ⟨JointRot.eStem D.S pO pE (word m k) true 0, ?_, ?_⟩
    · rw [JointRot.evenLPieces_split]
      simp only [List.mem_append, List.mem_map, List.mem_range, word_trailingCount]
      exact Or.inl (Or.inl ⟨0, by omega, rfl⟩)
    · rw [hmove, family_stem_placed D hS f m k 0 hg]
      exact hstem
  · refine ⟨JointRot.eHead D.S pO pE aO aE (word m k) true (2 * k + 1), ?_, ?_⟩
    · rw [JointRot.evenLPieces_split]
      simp only [List.mem_append, List.mem_map, List.mem_range, word_trailingCount, if_true, Nat.sub_zero]
      exact Or.inr ⟨2 * k + 1, by omega, rfl⟩
    · rw [hmove, family_head_placed D hS hB f m k (2 * k + 1) hg]
      exact hhead

/-- Transport a piece while omitting an additional set from its good points. -/
theorem transl_sub_avoiding (G L : PartialOdometer) (qs ls : List Piece)
    (hR : RespectsPieces G qs) (hL : RespectsPieces L ls)
    (off aff : Site) (hentry : stdPiece L off aff ∈ qs) (X p : Piece) (hX : X ∈ ls)
    (t α : Site) (E : Set Site) (ho : p.odo = X.odo)
    (hoff : p.off = X.off + off + t) (haff : p.aff = X.aff + aff + α)
    (hexc : ∀ x ∈ p.placed, x ∉ p.exc → x ∉ E → x - t - off ∉ X.exc) :
    ∃ κ : ℤ, ∀ x ∈ p.placed, x ∉ p.exc → x ∉ E → x - t ∈ G.dom ∧
      G.val (x - t) = JointGlue.pieceVal p x + dotS (-α) x + κ := by
  let p' : Piece := { p with exc := p.exc ∪ E }
  obtain ⟨κ, hκ⟩ := CorrectedLQ.transl_sub G L qs ls hR hL off aff hentry X p' hX t α
    ho hoff haff (fun x hx he => by
      have he' : x ∉ p.exc ∧ x ∉ E := by simpa only [p', Set.mem_union, not_or] using he
      exact hexc x hx he'.1 he'.2)
  refine ⟨κ, fun x hx he hE => ?_⟩
  have he' : x ∉ p'.exc := by simpa only [p', Set.mem_union, not_or] using And.intro he hE
  exact hκ x hx he'

/-- The last head transports through the opposite-sign first head away from
the enlarged last-head exception. -/
theorem last_head_transport (G L : PartialOdometer) (qs ls : List Piece)
    (hR : RespectsPieces G qs) (hL : RespectsPieces L ls)
    (S : WeakData) (pO pE aO aE : Word → PartialOdometer) (m k : ℕ) (off aff : Site)
    (hentry : stdPiece L off aff ∈ qs) (q : Piece)
    (hX : JointRot.eHead S pO pE aO aE (word m k) false 0 ∈ ls) (t α : Site)
    (ho : q.odo = (JointRot.eHead S pO pE aO aE (word m k) false 0).odo)
    (hoff : q.off = (JointRot.eHead S pO pE aO aE (word m k) false 0).off + off + t)
    (haff : q.aff = (JointRot.eHead S pO pE aO aE (word m k) false 0).aff + aff + α)
    (hqoff : q.off = ConnectedAltL.eHeadPos (word m (k + 1)) true (2 * (k + 1))) :
    ∃ κ : ℤ, ∀ x ∈ q.placed, x ∉ q.exc → x ∉ lastHeadExceptions m (k + 1) →
      x - t ∈ G.dom ∧ G.val (x - t) = JointGlue.pieceVal q x + dotS (-α) x + κ := by
  apply transl_sub_avoiding G L qs ls hR hL off aff hentry
    (JointRot.eHead S pO pE aO aE (word m k) false 0) q hX t α
    (lastHeadExceptions m (k + 1)) ho hoff haff
  intro x _ _ hx
  apply LOppPureTwoRunGlue.transported_head_avoids_exception S pO pE aO aE m k off t x
  · exact hoff.symm.trans hqoff
  · exact hx

/-- The last head of the short correction is the translated first head of the
opposite elongated correction, both in odometer and in its placement data. -/
theorem family_last_alignment (D : JointData) (f : Word → JSlice) (m k : ℕ) :
    let v := word m k
    let u := word m (k + 1)
    let q := JointRot.eHead D.S (fun w => (below f u w).tOdd) (fun w => (below f u w).tEven)
      (fun w => (below f u w).aOdd) (fun w => (below f u w).aEven) u true (2 * (k + 1))
    let X := JointRot.eHead D.S (fun w => (below f v w).tOdd) (fun w => (below f v w).tEven)
      (fun w => (below f v w).aOdd) (fun w => (below f v w).aEven) v false 0
    q.odo = X.odo ∧
      q.off = X.off + CorrectedHeadColumn.evenOff v false true + (evenLInitOff u true - CorrectedEvenRows.start v true true) ∧
      q.aff = X.aff + CorrectedHeadHeights.outerAff v false true +
        (evenLInitAff u true - CorrectedLAdjacentP.startAff v true true) := by
  let v := word m k
  let u := word m (k + 1)
  let pO := fun w => (below f u w).tOdd
  let pE := fun w => (below f u w).tEven
  let aO := fun w => (below f u w).aOdd
  let aE := fun w => (below f u w).aEven
  let q := JointRot.eHead D.S pO pE aO aE u true (2 * (k + 1))
  let X := JointRot.eHead D.S (fun w => (below f v w).tOdd) (fun w => (below f v w).tEven)
    (fun w => (below f v w).aOdd) (fun w => (below f v w).aEven) v false 0
  change q.odo = X.odo ∧
    q.off = X.off + CorrectedHeadColumn.evenOff v false true + (evenLInitOff u true - CorrectedEvenRows.start v true true) ∧
    q.aff = X.aff + CorrectedHeadHeights.outerAff v false true +
      (evenLInitAff u true - CorrectedLAdjacentP.startAff v true true)
  have huv : u = v ++ [Digit.three] := word_succ m k
  have lv : v.length < u.length := by rw [huv]; simp
  have hstrip : stripTrailing Digit.three u = stripTrailing Digit.three v := by
    rw [huv, JointRot.stripTrailing_snoc]
    rfl
  have hm := CorrectedLQOpp.head_moved D.S pO pE aO aE v true (2 * (k + 1))
  have hc := CorrectedLQOpp.column_end D.S pO pE aO aE v true
  have hcount : trailingCount Digit.three v = k := word_trailingCount m k
  rw [hcount] at hc
  simp only [Bool.not_true] at hc
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [q, X, JointRot.eHead]
    rw [hstrip]
    cases hreg : (regsAt (stripTrailing Digit.three v)).1 with
    | none => rfl
    | some w =>
      have hw : w.length < v.length := lt_of_lt_of_le
        (JointInduction.regsAt_lt _ w (Or.inl hreg)) (JointRot.stripTrailing_length_le _ v)
      simp only [regOdo, aO, JointRot.below_of_lt f u w (hw.trans lv), JointRot.below_of_lt f v w hw]
  · have hq : q.off = (JointRot.eHead D.S pO pE aO aE v true (2 * (k + 1))).off +
        (evenLInitOff u true - CorrectedEvenRows.start v true true + CorrectedHeadColumn.evenOff v true true) := by
      dsimp only [q]
      rw [huv]
      exact hm.1
    have hX : X.off = (JointRot.eHead D.S pO pE aO aE v false 0).off := rfl
    rw [hq, hX]
    rw [← hc.1]
    abel
  · have hq : q.aff = (JointRot.eHead D.S pO pE aO aE v true (2 * (k + 1))).aff +
        (evenLInitAff u true - CorrectedLAdjacentP.startAff v true true +
          CorrectedHeadHeights.outerAff v true true) := by
      dsimp only [q]
      rw [huv]
      exact hm.2
    have hX : X.aff = (JointRot.eHead D.S pO pE aO aE v false 0).aff := rfl
    rw [hq, hX]
    rw [← hc.2]
    abel

/-- The first stem and every piece of the same-sign prior list transport
through the alternate family with a common affine factor. -/
theorem family_same_sign_transports (D : JointData) (f : Word → JSlice) (m k : ℕ)
    (hg : JointInduction.GoodBelow D f (word m (k + 1) ++ [Digit.three]).length) :
    let v := word m k
    let u := word m (k + 1)
    let pO := fun w => (below f u w).tOdd
    let pE := fun w => (below f u w).tEven
    let first := stdPiece (regOdo D.S pO pE (regsAt (stripTrailing Digit.three v)).1 true)
      (evenLInitOff u true) (evenLInitAff u true)
    let prior := evenLPieces D.S (fun w => (below f v w).tOdd) (fun w => (below f v w).tEven)
      (fun w => (below f v w).aOdd) (fun w => (below f v w).aEven) v true true
    let t := evenLInitOff u true - CorrectedEvenRows.start v true true
    let α := evenLInitAff u true - CorrectedLAdjacentP.startAff v true true
    let s := t + CorrectedHeadColumn.evenOff v true true
    let a := α + CorrectedHeadHeights.outerAff v true true
    (∃ κ : ℤ, ∀ x ∈ first.placed, x ∉ first.exc → x - t ∈ (f u).aEven.dom ∧
      (f u).aEven.val (x - t) = JointGlue.pieceVal first x + dotS (-α) x + κ) ∧
    (∀ X ∈ prior, ∃ κ : ℤ, ∀ x ∈ (CorrectedLAdjacentP.moved s a X).placed, x ∉ (CorrectedLAdjacentP.moved s a X).exc →
      x - t ∈ (f u).aEven.dom ∧
      (f u).aEven.val (x - t) = JointGlue.pieceVal (CorrectedLAdjacentP.moved s a X) x + dotS (-α) x + κ) := by
  let v := word m k
  let u := word m (k + 1)
  let pO := fun w => (below f u w).tOdd
  let pE := fun w => (below f u w).tEven
  let first := stdPiece (regOdo D.S pO pE (regsAt (stripTrailing Digit.three v)).1 true)
    (evenLInitOff u true) (evenLInitAff u true)
  let prior := evenLPieces D.S (fun w => (below f v w).tOdd) (fun w => (below f v w).tEven)
    (fun w => (below f v w).aOdd) (fun w => (below f v w).aEven) v true true
  let t := evenLInitOff u true - CorrectedEvenRows.start v true true
  let α := evenLInitAff u true - CorrectedLAdjacentP.startAff v true true
  let s := t + CorrectedHeadColumn.evenOff v true true
  let a := α + CorrectedHeadHeights.outerAff v true true
  change (∃ κ : ℤ, ∀ x ∈ first.placed, x ∉ first.exc → x - t ∈ (f u).aEven.dom ∧
      (f u).aEven.val (x - t) = JointGlue.pieceVal first x + dotS (-α) x + κ) ∧
    (∀ X ∈ prior, ∃ κ : ℤ, ∀ x ∈ (CorrectedLAdjacentP.moved s a X).placed, x ∉ (CorrectedLAdjacentP.moved s a X).exc →
      x - t ∈ (f u).aEven.dom ∧
      (f u).aEven.val (x - t) = JointGlue.pieceVal (CorrectedLAdjacentP.moved s a X) x + dotS (-α) x + κ)
  have huv : u = v ++ [Digit.three] := word_succ m k
  have lu : u.length < (u ++ [Digit.three]).length := by simp
  have lv : v.length < u.length := by rw [huv]; simp
  have hn : ¬ IsBase u := word_nonbase m k
  have hdef : EvenLDefined v := by
    have h := (CorrectedAdjacentPCompat.defined v (by simpa [← huv] using hn)).1
    exact h
  have hJu := (hg u lu).1
  have hJv := (hg v (lv.trans lu)).1
  have hRG : RespectsPieces (f u).aEven (TileStepAssembly.aEP D f u) :=
    (hJu.2.2.1.2.1 hn).2.2.2
  have hRL : RespectsPieces ((f v).lEven true true) prior := (hJv.2.2.2.2 true true hdef).1
  obtain ⟨hEL, hEP⟩ := CorrectedLAdjacentP.entries D f v true true
  simp only [if_true] at hEL hEP
  rw [← huv] at hEL hEP
  constructor
  · refine CorrectedLQ.transl_entry _ _ hRG _ _ (List.mem_of_getElem? hEP) t α ?_ ?_ ?_ ?_
    · dsimp only [first, stdPiece, pO, pE]
      have hr : (regsAt u).1 = (regsAt (stripTrailing Digit.three v)).1 := by
        rw [huv, CorrectedLAdjacentP.regs_fst]
      rw [hr]
    · dsimp only [first, t, stdPiece]
      abel
    · dsimp only [first, α, stdPiece]
      abel
    · intro x _ _
      exact Set.notMem_empty _
  · intro X hX
    refine CorrectedLQ.transl_sub _ _ _ _ hRG hRL _ _ (List.mem_of_getElem? hEL) X _ hX t α rfl ?_ ?_ ?_
    · simp only [CorrectedLAdjacentP.moved, s]
      abel
    · simp only [CorrectedLAdjacentP.moved, a]
      abel
    · intro x _ hx
      simp only [CorrectedLAdjacentP.moved, Set.mem_setOf_eq] at hx
      have he : x - t - CorrectedHeadColumn.evenOff v true true = x - s := by dsimp only [s]; abel
      rwa [he]

/-- The last family head transports through the first head of the opposite
sign away from the additional exceptional points. -/
theorem family_last_transport (D : JointData) (f : Word → JSlice) (m k : ℕ)
    (hg : JointInduction.GoodBelow D f (word m (k + 1) ++ [Digit.three]).length) :
    let v := word m k
    let u := word m (k + 1)
    let q := JointRot.eHead D.S (fun w => (below f u w).tOdd) (fun w => (below f u w).tEven)
      (fun w => (below f u w).aOdd) (fun w => (below f u w).aEven) u true (2 * (k + 1))
    let t := evenLInitOff u true - CorrectedEvenRows.start v true true
    let α := evenLInitAff u true - CorrectedLAdjacentP.startAff v true true
    ∃ κ : ℤ, ∀ x ∈ q.placed, x ∉ q.exc → x ∉ lastHeadExceptions m (k + 1) →
      x - t ∈ (f u).aEven.dom ∧ (f u).aEven.val (x - t) = JointGlue.pieceVal q x + dotS (-α) x + κ := by
  let v := word m k
  let u := word m (k + 1)
  let q := JointRot.eHead D.S (fun w => (below f u w).tOdd) (fun w => (below f u w).tEven)
    (fun w => (below f u w).aOdd) (fun w => (below f u w).aEven) u true (2 * (k + 1))
  let X := JointRot.eHead D.S (fun w => (below f v w).tOdd) (fun w => (below f v w).tEven)
    (fun w => (below f v w).aOdd) (fun w => (below f v w).aEven) v false 0
  let prior := evenLPieces D.S (fun w => (below f v w).tOdd) (fun w => (below f v w).tEven)
    (fun w => (below f v w).aOdd) (fun w => (below f v w).aEven) v false true
  let t := evenLInitOff u true - CorrectedEvenRows.start v true true
  let α := evenLInitAff u true - CorrectedLAdjacentP.startAff v true true
  change ∃ κ : ℤ, ∀ x ∈ q.placed, x ∉ q.exc → x ∉ lastHeadExceptions m (k + 1) →
    x - t ∈ (f u).aEven.dom ∧ (f u).aEven.val (x - t) = JointGlue.pieceVal q x + dotS (-α) x + κ
  have huv : u = v ++ [Digit.three] := word_succ m k
  have lu : u.length < (u ++ [Digit.three]).length := by simp
  have lv : v.length < u.length := by rw [huv]; simp
  have hn : ¬ IsBase u := word_nonbase m k
  have hdef : EvenLDefined v := (CorrectedAdjacentPCompat.defined v (by simpa [← huv] using hn)).1
  have hJu := (hg u lu).1
  have hJv := (hg v (lv.trans lu)).1
  have hRG : RespectsPieces (f u).aEven (TileStepAssembly.aEP D f u) :=
    (hJu.2.2.1.2.1 hn).2.2.2
  have hRL : RespectsPieces ((f v).lEven false true) prior := (hJv.2.2.2.2 false true hdef).1
  obtain ⟨hEL, -⟩ := CorrectedLAdjacentP.entries D f v false true
  simp only [if_true, Bool.false_eq_true, if_false] at hEL
  rw [← huv] at hEL
  have hX : X ∈ prior := by
    dsimp only [X, prior]
    rw [JointRot.evenLPieces_split]
    simp only [List.mem_append, List.mem_map, List.mem_range]
    exact Or.inr ⟨0, by simp, rfl⟩
  obtain ⟨ho, hoff, haff⟩ := family_last_alignment D f m k
  have hqoff : q.off = ConnectedAltL.eHeadPos (word m (k + 1)) true (2 * (k + 1)) := rfl
  exact last_head_transport _ _ _ _ hRG hRL D.S _ _ _ _ m k _ _ (List.mem_of_getElem? hEL)
    q hX t α ho hoff haff hqoff

/-- The positive short correction and the alternate even odometer agree up to
one affine change and one constant away from the last-head exceptions. -/
theorem short_family_ext (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hB : PaperAltBdry D)
    (f : Word → JSlice) (m k : ℕ)
    (hg : JointInduction.GoodBelow D f (word m (k + 1) ++ [Digit.three]).length) :
    let v := word m k
    let u := word m (k + 1)
    ∃ c : ℤ, ∀ y ∈ ((f u).lEven true false).dom, y ∉ lastHeadExceptions m (k + 1) →
      y - (evenLInitOff u true - CorrectedEvenRows.start v true true) ∈ (f u).aEven.dom ∧
      (f u).aEven.val (y - (evenLInitOff u true - CorrectedEvenRows.start v true true)) =
        ((f u).lEven true false).val y +
          dotS (-(evenLInitAff u true - CorrectedLAdjacentP.startAff v true true)) y + c := by
  let v := word m k
  let u := word m (k + 1)
  let pO := fun w => (below f u w).tOdd
  let pE := fun w => (below f u w).tEven
  let aO := fun w => (below f u w).aOdd
  let aE := fun w => (below f u w).aEven
  let prior := evenLPieces D.S (fun w => (below f v w).tOdd) (fun w => (below f v w).tEven)
    (fun w => (below f v w).aOdd) (fun w => (below f v w).aEven) v true true
  let p := stdPiece (regOdo D.S pO pE (regsAt (stripTrailing Digit.three v)).1 true)
    (evenLInitOff u true) (evenLInitAff u true)
  let q := JointRot.eHead D.S pO pE aO aE u true (2 * (k + 1))
  let t := evenLInitOff u true - CorrectedEvenRows.start v true true
  let α := evenLInitAff u true - CorrectedLAdjacentP.startAff v true true
  let s := t + CorrectedHeadColumn.evenOff v true true
  let a := α + CorrectedHeadHeights.outerAff v true true
  change ∃ c : ℤ, ∀ y ∈ ((f u).lEven true false).dom, y ∉ lastHeadExceptions m (k + 1) →
    y - t ∈ (f u).aEven.dom ∧ (f u).aEven.val (y - t) =
      ((f u).lEven true false).val y + dotS (-α) y + c
  have huv : u = v ++ [Digit.three] := word_succ m k
  have lu : u.length < (u ++ [Digit.three]).length := by simp
  have lv : v.length < u.length := by rw [huv]; simp
  have hn : ¬ IsBase u := word_nonbase m k
  obtain ⟨hdefv, hdefu'⟩ := CorrectedAdjacentPCompat.defined v (by simpa [← huv] using hn)
  have hdefu : EvenLDefined u := by rw [huv]; exact hdefu'
  have gu : JointInduction.GoodBelow D f u.length := fun x hx => hg x (hx.trans lu)
  have gv : JointInduction.GoodBelow D f v.length := fun x hx => gu x (hx.trans lv)
  have hJu := (hg u lu).1
  have hRu := (hJu.2.2.2.2 true false hdefu).1
  have hconn : (overlapGraph (JointGlue.goodPart prior)).Connected :=
    ConnectedL.connEvenL_of D hS hA f v (fun x hx => (gv x hx).1)
      (fun x hx => (gv x hx).2.2.1) true true hdefv
  have hpriorcov : JointGlue.PiecesCovered prior :=
    JointGlue.evenLPieces_covered _ _ _ _ _ _ _ _
  have hfullcov := JointGlue.evenLPieces_covered D.S pO pE aO aE u true false
  have hsplit := short_family_split D f m k
  change evenLPieces D.S pO pE aO aE u true false = p :: (prior.map (CorrectedLAdjacentP.moved s a) ++ [q]) at hsplit
  rw [hsplit] at hRu hfullcov
  obtain ⟨hfirst, hprior⟩ := family_same_sign_transports D f m k hg
  have hlast := family_last_transport D f m k hg
  have hs : s = 0 := plus_move_zero m k
  have hmiddle := family_middle_placements D hS hB f m k a gv
  have hstem : ∃ X ∈ prior, (positiveStem m (k + 1) 1).placed = (CorrectedLAdjacentP.moved s a X).placed := by
    rw [hs]
    exact hmiddle.1
  have hhead : ∃ X ∈ prior,
      (positiveHead m (k + 1) (2 * (k + 1) - 1)).placed = (CorrectedLAdjacentP.moved s a X).placed := by
    rw [hs]
    exact hmiddle.2
  have hpEq : p = JointRot.eStem D.S pO pE u true 0 := family_first_eq_stem D f m k
  have hp : p.placed = (positiveStem m (k + 1) 0).placed := by
    rw [hpEq]
    exact family_stem_placed D hS f m (k + 1) 0 gu
  have hpe : p.exc = (positiveStem m (k + 1) 0).exc := by
    rw [hpEq]
    simp [JointRot.eStem, positiveStem, stdPiece]
  have hq : q.placed = (positiveHead m (k + 1) (2 * (k + 1))).placed :=
    family_head_placed D hS hB f m (k + 1) (2 * (k + 1)) gu
  have hqe : q.exc = (positiveHead m (k + 1) (2 * (k + 1))).exc :=
    family_head_exc D f m (k + 1) (2 * (k + 1)) (by omega)
  exact LOppPureTwoRunGlue.common_ext ((f u).lEven true false) (f u).aEven prior p q m k s a t (-α)
    hRu hconn hpriorcov hfullcov hprior hfirst hlast hp hpe hq hqe hstem hhead

end FLatticePaper.Tiles.LOppPureTwoFamily
