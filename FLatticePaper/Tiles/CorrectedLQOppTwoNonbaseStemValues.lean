import FLatticePaper.Tiles.CorrectedLQOppTwoNonbaseStem
import FLatticePaper.Tiles.CorrectedLQOppTwoNonbaseHead

/-! # The common extension for the opposite stem

The first stem, first head, and selected even register are translates of
three entries of the same alternate even decomposition.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppTwoNonbaseStemValues

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly LCorrecProps CorrectedHeadHeights
open AltParentSharedCopies AltParentSharedSites AltParentMinusSites

/-- The positive stem at its physical offset and affine factor. -/
def placedStem (f : Word → JSlice) (v : Word) : Piece :=
  let u := v ++ [Digit.two]
  stdPiece (f v).tOdd
    (ConnectedAltL.eStemPos u true 0 + CorrectedHeadColumn.evenOff u true false)
    (TileHalfTurnL.eAffAt u true (TileHalfTurnL.eStemC u true 0) + outerAff u true false)

/-- The selected Q register in the physical frame of the opposite child. -/
def placedQ (f : Word → JSlice) (v q : Word) : Piece :=
  let u := v ++ [Digit.two]
  let C := CorrectedHeadColumn.evenOff u true false +
    CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true
  stdPiece (f q).tEven (C + q0Off u .q1Plus)
    (CorrectedLQOpp.oppAff (u ++ [Digit.three]) true + q0Aff u .q1Plus)

set_option maxHeartbeats 400000 in
/-- The three physical pieces are the corresponding alternate entries
translated by the offset of the short correction. -/
theorem common_frame (D : JointData) (f : Word → JSlice) (v q : Word) :
    let u := v ++ [Digit.two]
    let O := CorrectedHeadColumn.evenOff u true false
    placedStem f v = stdPiece (f v).tOdd (stdCorner v false + O) 0 ∧
    placedQ f v q = stdPiece (f q).tEven (negCorner v false + O) (rise v) ∧
    head D f u false true 0 = stdPiece (f v).aOdd (headCorner v false + O) (headAff v false) ∧
    outerAff u true false = 0 := by
  dsimp only
  let u := v ++ [Digit.two]
  let O := CorrectedHeadColumn.evenOff u true false
  have hpre : stripTrailing Digit.three u = u := by
    simp [u, JointRot.stripTrailing_snoc]
  have hcount : trailingCount Digit.three u = 0 := by
    simp [u, JointRot.trailingCount_snoc]
  have hlast : u.getLast? = some Digit.two := by simp [u]
  have hphase : W1Odd u = W1Odd v := ConnectedAltL.W1Odd_snoc_two v
  have hphase3 : W1Odd (u ++ [Digit.three]) = W1Odd v := by
    rw [ConnectedAltL.W1Odd_snoc_three, hphase]
  have hword : u ++ [Digit.three] = v ++ [Digit.two, Digit.three] := by simp [u]
  have hphaseFlat : W1Odd (v ++ [Digit.two, Digit.three]) = W1Odd v := hword ▸ hphase3
  have hparents : parentsAt (v ++ [Digit.two, Digit.three]) =
      ((parentsAt v).step Digit.two).step Digit.three := by
    rw [← hword, parentsAt_append_singleton]
    simp [u, parentsAt_append_singleton]
  have hodo : (head D f u false true 0).odo = (f v).aOdd :=
    CorrectedLQOppTwo.head_odo D f v true
  have hSoff : ConnectedAltL.eStemPos u true 0 = stdCorner v false := by
    cases ho : W1Odd v <;> apply Prod.ext
    all_goals simp [ConnectedAltL.eStemPos, evenLInitOff, stdCorner, stdOff,
      q0Off, offsetQ0, altOff, coeffOff, hpre, hphase, ho, u,
      vP1, vP2, vQ1, vQ2, parentsAt_append_singleton, Parents.step,
      Parents.current, Parents.combine, texV1Odd, texV1Even, texV2]
  have hSaff : TileHalfTurnL.eAffAt u true (TileHalfTurnL.eStemC u true 0) = 0 := by
    cases ho : W1Odd v <;> apply Prod.ext
    all_goals simp [TileHalfTurnL.eAffAt, TileHalfTurnL.eStemC, evenLInitAff,
      q0Aff, altAff, coeffAffine, pairAffine, offsetA, hpre, hlast, hphase, ho]
  have hOaff : outerAff u true false = 0 := by
    cases ho : W1Odd v <;> apply Prod.ext
    all_goals simp [outerAff, p0Aff, pairAffine, offsetA, hphase3, ho]
  have hQoff : CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true + q0Off u .q1Plus =
      negCorner v false := by
    cases ho : W1Odd v <;> apply Prod.ext
    all_goals simp [CorrectedLQOppStd.oppStd, p0Off, q0Off, offsetP0, offsetQ0,
      negCorner, negOff, hphase, hphaseFlat, hparents, ho, u, vP1, vP2, vQ1, vQ2,
      parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine,
      texV1Odd, texV1Even, texV2]
    all_goals ring
  have hQaff : CorrectedLQOpp.oppAff (u ++ [Digit.three]) true + q0Aff u .q1Plus = rise v := by
    cases ho : W1Odd v <;> apply Prod.ext
    all_goals simp [CorrectedLQOpp.oppAff, p0Aff, q0Aff, pairAffine, offsetA, rise,
      aP2, aQ2, hphase, hphaseFlat, hparents, ho, u, parentsAt_append_singleton,
      Parents.step, Parents.current, Parents.combine] <;> ring
  have hc := CorrectedLQOppTwoNonbaseHead.head_coordinates D f v
  change (head D f u false true 0).off -
      (O + CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true + q0Off u .q1Plus) =
      headCorner v false - negCorner v false ∧ _ at hc
  have hHoff : (head D f u false true 0).off = headCorner v false + O := by
    have h := hc.1
    rw [show O + CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true + q0Off u .q1Plus =
      O + (CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true + q0Off u .q1Plus) by abel,
      hQoff] at h
    calc
      (head D f u false true 0).off =
          ((head D f u false true 0).off - (O + negCorner v false)) + (O + negCorner v false) := by abel
      _ = headCorner v false + O := by rw [h]; abel
  have hHaff : (head D f u false true 0).aff = headAff v false := by
    have h := hc.2.2
    change (head D f u false true 0).aff + aP2 v =
      CorrectedLQOpp.oppAff (u ++ [Digit.three]) true + q0Aff u .q1Plus at h
    rw [hQaff] at h
    simp only [headAff, Bool.false_eq_true, if_false, rise] at h ⊢
    calc
      (head D f u false true 0).aff =
          ((head D f u false true 0).aff + aP2 v) - aP2 v := by abel
      _ = aQ2 v := by rw [h]; abel
  refine ⟨?_, ?_, ?_, hOaff⟩
  · simp [placedStem, u, hSoff, hSaff, hOaff]
  · simp only [placedQ]
    rw [hQaff]
    congr 1
    rw [show O + CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true + q0Off u .q1Plus =
      O + (CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true + q0Off u .q1Plus) by abel,
      hQoff]
    abel
  · change stdPiece (head D f u false true 0).odo
      (head D f u false true 0).off (head D f u false true 0).aff = _
    rw [hodo, hHoff, hHaff]

/-- Entry four of the alternate even decomposition is the standard odd
predecessor in the common frame. -/
theorem inherited_stem_entry (D : JointData) (f : Word → JSlice) (v : Word) :
    (aEP D f (v ++ [Digit.two]))[4]? =
      some (stdPiece (f v).tOdd (stdCorner v false) 0) := by
  have hb : below f (v ++ [Digit.two]) v = f v := below_of_lt f _ _ (by simp)
  have hr : (regsAt (v ++ [Digit.two])).1 = some v := by
    rw [WeakStepPaper.regsAt_snoc]
    rfl
  have hphase : W1Odd (v ++ [Digit.two]) = W1Odd v := ConnectedAltL.W1Odd_snoc_two v
  cases ho : W1Odd v <;>
    simp [aEP, tileAltEvenPieces, hr, regOdo, hb, hphase, ho, stdCorner, stdOff,
      altQ0Coeff, altOff, altAff, coeffOff, coeffAffine,
      vP1, vP2, vQ1, vQ2, parentsAt_append_singleton,
      Parents.step, Parents.current, Parents.combine, texV1Odd, texV1Even, texV2] <;>
    rfl

/-- The three placed pieces are read by the same alternate even odometer,
with one constant for each entry. -/
theorem case_three_readings (D : JointData) (f : Word → JSlice) (v q : Word)
    (hv : ¬ IsBase v) (hq : (regsAt v).2 = some q) (n : ℕ)
    (hg : GoodBelow D f n) (hlen : (v ++ [Digit.two]).length < n) :
    let u := v ++ [Digit.two]
    let O := CorrectedHeadColumn.evenOff u true false
    let S := placedStem f v
    let Q := placedQ f v q
    let H := head D f u false true 0
    ∃ cS cQ cH : ℤ,
      (∀ z ∈ S.placed, (f u).aEven.val (z - O) = pieceVal S z + cS) ∧
      (∀ z ∈ Q.placed, (f u).aEven.val (z - O) = pieceVal Q z + cQ) ∧
      (∀ z ∈ H.placed, (f u).aEven.val (z - O) = pieceVal H z + cH) := by
  dsimp only
  let u := v ++ [Digit.two]
  let O := CorrectedHeadColumn.evenOff u true false
  let S := placedStem f v
  let Q := placedQ f v q
  let H := head D f u false true 0
  let ES := stdPiece (f v).tOdd (stdCorner v false) 0
  let EQ := stdPiece (f q).tEven (negCorner v false) (rise v)
  let EH := stdPiece (f v).aOdd (headCorner v false) (headAff v false)
  change ∃ cS cQ cH : ℤ,
    (∀ z ∈ S.placed, (f u).aEven.val (z - O) = pieceVal S z + cS) ∧
    (∀ z ∈ Q.placed, (f u).aEven.val (z - O) = pieceVal Q z + cQ) ∧
    (∀ z ∈ H.placed, (f u).aEven.val (z - O) = pieceVal H z + cH)
  have hnu : ¬ IsBase u := CorrectedSixCopyAlternates.nonbase_append v [Digit.two] hv
  have hR := (((hg u hlen).1.2.2.1.2.1 hnu).2.2.2 : RespectsPieces (f u).aEven (aEP D f u))
  have he := CorrectedLQOppTwoNonbaseHead.inherited_entries D f v q hq
  have hs : ES ∈ aEP D f u := List.mem_of_getElem? (inherited_stem_entry D f v)
  have hq' : EQ ∈ aEP D f u := List.mem_of_getElem? he.2
  have hh : EH ∈ aEP D f u := List.mem_of_getElem? he.1
  have frame := common_frame D f v q
  change S = stdPiece (f v).tOdd (stdCorner v false + O) 0 ∧
    Q = stdPiece (f q).tEven (negCorner v false + O) (rise v) ∧
    H = stdPiece (f v).aOdd (headCorner v false + O) (headAff v false) ∧
    outerAff u true false = 0 at frame
  obtain ⟨cS, hs⟩ := CorrectedLQ.transl_entry (f u).aEven (aEP D f u) hR ES S hs O 0
    (by rw [frame.1]; simp [ES, stdPiece])
    (by rw [frame.1]; simp [ES, stdPiece])
    (by rw [frame.1]; simp [ES, stdPiece])
    (by intro z _ _; simp [ES, stdPiece])
  obtain ⟨cQ, hqv⟩ := CorrectedLQ.transl_entry (f u).aEven (aEP D f u) hR EQ Q hq' O 0
    (by rw [frame.2.1]; simp [EQ, stdPiece])
    (by rw [frame.2.1]; simp [EQ, stdPiece])
    (by rw [frame.2.1]; simp [EQ, stdPiece])
    (by intro z _ _; simp [EQ, stdPiece])
  obtain ⟨cH, hhv⟩ := CorrectedLQ.transl_entry (f u).aEven (aEP D f u) hR EH H hh O 0
    (by rw [frame.2.2.1]; simp [EH, stdPiece])
    (by rw [frame.2.2.1]; simp [EH, stdPiece])
    (by rw [frame.2.2.1]; simp [EH, stdPiece])
    (by intro z _ _; simp [EH, stdPiece])
  refine ⟨cS, cQ, cH, ?_, ?_, ?_⟩
  · intro z hz
    have h := (hs z hz (by rw [frame.1]; simp [stdPiece])).2
    simpa [dotS] using h
  · intro z hz
    have h := (hqv z hz (by rw [frame.2.1]; simp [stdPiece])).2
    simpa [dotS] using h
  · intro z hz
    have h := (hhv z hz (by rw [frame.2.2.1]; simp [stdPiece])).2
    simpa [dotS] using h

/-- The first local stem and entry four of the alternate even decomposition
are the same placed odd predecessor. -/
theorem local_stem_entry (D : JointData) (f : Word → JSlice) (v : Word) :
    let u := v ++ [Digit.two]
    JointRot.eStem D.S (fun w => (below f u w).tOdd) (fun w => (below f u w).tEven) u true 0 =
      stdPiece (f v).tOdd (stdCorner v false) 0 := by
  dsimp only
  let u := v ++ [Digit.two]
  let O := CorrectedHeadColumn.evenOff u true false
  have frame := common_frame D f v []
  change placedStem f v = stdPiece (f v).tOdd (stdCorner v false + O) 0 ∧ _ at frame
  have ho := congrArg Piece.off frame.1
  change ConnectedAltL.eStemPos u true 0 + O = stdCorner v false + O at ho
  have ho' : ConnectedAltL.eStemPos u true 0 = stdCorner v false := add_right_cancel ho
  have ha := congrArg Piece.aff frame.1
  change TileHalfTurnL.eAffAt u true (TileHalfTurnL.eStemC u true 0) + outerAff u true false = 0 at ha
  rw [frame.2.2.2] at ha
  have ha' : TileHalfTurnL.eAffAt u true (TileHalfTurnL.eStemC u true 0) = 0 := by simpa using ha
  have hpre : stripTrailing Digit.three u = u := by simp [u, JointRot.stripTrailing_snoc]
  have hr : (regsAt u).1 = some v := by
    rw [show u = v ++ [Digit.two] from rfl, WeakStepPaper.regsAt_snoc]
    rfl
  have hb : below f u v = f v := below_of_lt f _ _ (by simp [u])
  change stdPiece (regOdo D.S (fun w => (below f u w).tOdd) (fun w => (below f u w).tEven)
      (regsAt (stripTrailing Digit.three u)).1 true)
    (ConnectedAltL.eStemPos u true 0) (TileHalfTurnL.eAffAt u true (TileHalfTurnL.eStemC u true 0)) = _
  rw [hpre, hr]
  simp [regOdo, hb, ho', ha']

/-- The short correction reads its physical first stem with one constant. -/
theorem stem_reading (D : JointData) (f : Word → JSlice) (v : Word)
    (n : ℕ) (hg : GoodBelow D f n) (hlen : (v ++ [Digit.two]).length < n) :
    let u := v ++ [Digit.two]
    ∃ c : ℤ, ∀ z ∈ (placedStem f v).placed,
      pieceVal (outer f u true false) z = pieceVal (placedStem f v) z + c := by
  dsimp only
  let u := v ++ [Digit.two]
  let O := CorrectedHeadColumn.evenOff u true false
  let S := placedStem f v
  let E := stdPiece (f v).tOdd (stdCorner v false) 0
  let ps := evenLPieces D.S (fun w => (below f u w).tOdd) (fun w => (below f u w).tEven)
    (fun w => (below f u w).aOdd) (fun w => (below f u w).aEven) u true false
  change ∃ c : ℤ, ∀ z ∈ S.placed, pieceVal (outer f u true false) z = pieceVal S z + c
  have hdef : EvenLDefined u := ⟨v, Digit.two, 0, by decide, by simp [u]⟩
  have hR := ((hg u hlen).1.2.2.2.2 true false hdef).1
  change RespectsPieces ((f u).lEven true false) ps at hR
  have hp : E ∈ ps := by
    dsimp only [ps]
    rw [JointRot.evenLPieces_split]
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), local_stem_entry D f v⟩
  obtain ⟨c, hc⟩ := hR.2 E hp
  have frame := common_frame D f v []
  change S = stdPiece (f v).tOdd (stdCorner v false + O) 0 ∧ _ at frame
  refine ⟨c, ?_⟩
  intro z hz
  have hl : z - O ∈ E.placed := by
    have h := JointRot.mem_placed.mp hz
    rw [frame.1] at h
    change z - (stdCorner v false + O) ∈ (f v).tOdd.dom at h
    apply JointRot.mem_placed.mpr
    change z - O - stdCorner v false ∈ (f v).tOdd.dom
    have he : z - O - stdCorner v false = z - (stdCorner v false + O) := by abel
    rwa [he]
  have h := hc (z - O) hl (by simp [E, stdPiece])
  change ((f u).lEven true false).val (z - O) =
    (f v).tOdd.val (z - O - stdCorner v false) + dotS 0 (z - O) + c at h
  have he : z - O - stdCorner v false = z - (stdCorner v false + O) := by abel
  rw [he] at h
  rw [frame.1]
  change ((f u).lEven true false).val (z - O) + dotS (outerAff u true false) z =
    (f v).tOdd.val (z - (stdCorner v false + O)) + dotS 0 z + c
  rw [frame.2.2.2]
  simpa [dotS] using h

/-- The actual opposite even child reads its selected Q register with one
constant on the whole placed copy. -/
theorem selected_q_reading (D : JointData) (f : Word → JSlice) (v q : Word)
    (hv : ¬ IsBase v) (hq : (regsAt v).2 = some q) (n : ℕ)
    (hg : GoodBelow D f n) (hlen : (v ++ [Digit.two]).length < n) :
    let u := v ++ [Digit.two]
    let C := CorrectedHeadColumn.evenOff u true false +
      CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true
    ∃ c : ℤ, ∀ z ∈ (placedQ f v q).placed,
      (f u).tEven.val (z - C) + dotS (CorrectedLQOpp.oppAff (u ++ [Digit.three]) true) z =
        pieceVal (placedQ f v q) z + c := by
  dsimp only
  let u := v ++ [Digit.two]
  let C := CorrectedHeadColumn.evenOff u true false +
    CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true
  let a := CorrectedLQOpp.oppAff (u ++ [Digit.three]) true
  let E := stdPiece (f q).tEven (q0Off u .q1Plus) (q0Aff u .q1Plus)
  let Q := placedQ f v q
  change ∃ c : ℤ, ∀ z ∈ Q.placed,
    (f u).tEven.val (z - C) + dotS a z = pieceVal Q z + c
  have hnu : ¬ IsBase u := CorrectedSixCopyAlternates.nonbase_append v [Digit.two] hv
  have hqu : (regsAt u).2 = some q := by
    rw [show u = v ++ [Digit.two] from rfl, WeakStepPaper.regsAt_snoc]
    simpa [regStep] using hq
  have hqv : q.length < v.length := JointInduction.regsAt_lt v q (Or.inr hq)
  have hql : q.length < u.length := lt_trans hqv (by simp [u])
  have hb : below f u q = f q := below_of_lt f u q hql
  have hR := (((hg u hlen).1.2.2.1.2.1 hnu).2.1 : RespectsPieces (f u).tEven (tEP D f u))
  have he : (tEP D f u)[4]? = some E := by
    simp [E, tEP, tileEvenPieces, hqu, regOdo, hb]
  have hm : E ∈ tEP D f u := List.mem_of_getElem? he
  obtain ⟨c, hc⟩ := hR.2 E hm
  refine ⟨c - dotS (q0Aff u .q1Plus) C, ?_⟩
  intro z hz
  have hl : z - C ∈ E.placed := by
    have h := JointRot.mem_placed.mp hz
    change z - (C + q0Off u .q1Plus) ∈ (f q).tEven.dom at h
    apply JointRot.mem_placed.mpr
    change z - C - q0Off u .q1Plus ∈ (f q).tEven.dom
    have heq : z - C - q0Off u .q1Plus = z - (C + q0Off u .q1Plus) := by abel
    rwa [heq]
  have h := hc (z - C) hl (by simp [E, stdPiece])
  change (f u).tEven.val (z - C) = (f q).tEven.val (z - C - q0Off u .q1Plus) +
    dotS (q0Aff u .q1Plus) (z - C) + c at h
  have heq : z - C - q0Off u .q1Plus = z - (C + q0Off u .q1Plus) := by abel
  rw [heq] at h
  change (f u).tEven.val (z - C) + dotS a z =
    (f q).tEven.val (z - (C + q0Off u .q1Plus)) +
      dotS (a + q0Aff u .q1Plus) z + (c - dotS (q0Aff u .q1Plus) C)
  simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, mul_sub] at h ⊢
  linarith

/-- The stem/Q and head/Q comparisons use one selected-Q normalization.
A shared physical stem/head site identifies their two differences. -/
theorem stem_head_q_comparisons (D : JointData) (f : Word → JSlice) (v q : Word)
    (hv : ¬ IsBase v) (hq : (regsAt v).2 = some q) (n : ℕ)
    (hg : GoodBelow D f n) (hlen : (v ++ [Digit.two] ++ [Digit.three]).length ≤ n) :
    let u := v ++ [Digit.two]
    let C := CorrectedHeadColumn.evenOff u true false +
      CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true
    let F : Site → ℤ := pieceVal (outer f u true false)
    let G : Site → ℤ := fun z => (f u).tEven.val (z - C) +
      dotS (CorrectedLQOpp.oppAff (u ++ [Digit.three]) true) z
    ∃ cS cH : ℤ,
      (∀ z ∈ (placedStem f v).placed, z ∈ (placedQ f v q).placed → F z - G z = cS) ∧
      (∀ z ∈ (head D f u false true 0).placed, z ∈ (placedQ f v q).placed → F z - G z = cH) ∧
      (∀ z ∈ (placedStem f v).placed, z ∈ (head D f u false true 0).placed → cS = cH) := by
  dsimp only
  let u := v ++ [Digit.two]
  let O := CorrectedHeadColumn.evenOff u true false
  let C := O + CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true
  let S := placedStem f v
  let Q := placedQ f v q
  let H := head D f u false true 0
  let F : Site → ℤ := pieceVal (outer f u true false)
  let G : Site → ℤ := fun z => (f u).tEven.val (z - C) +
    dotS (CorrectedLQOpp.oppAff (u ++ [Digit.three]) true) z
  change ∃ cS cH : ℤ,
    (∀ z ∈ S.placed, z ∈ Q.placed → F z - G z = cS) ∧
    (∀ z ∈ H.placed, z ∈ Q.placed → F z - G z = cH) ∧
    (∀ z ∈ S.placed, z ∈ H.placed → cS = cH)
  have hu : u.length < n := by simp [u] at hlen ⊢; omega
  have hgood : GoodBelow D f (v ++ [Digit.two] ++ [Digit.three]).length := by
    intro w hw
    exact hg w (lt_of_lt_of_le hw hlen)
  have hchild : ¬ IsBase (v ++ [Digit.two] ++ [Digit.three]) := by
    simpa [List.append_assoc] using
      CorrectedSixCopyAlternates.nonbase_append v [Digit.two, Digit.three] hv
  obtain ⟨kS, kQ, kH, hS, hQ, hH⟩ := case_three_readings D f v q hv hq n hg hu
  obtain ⟨bS, hbS⟩ := stem_reading D f v n hg hu
  obtain ⟨bQ, hbQ⟩ := selected_q_reading D f v q hv hq n hg hu
  obtain ⟨bH, hbH⟩ := CorrectedLQOppTwo.head_value D f v hgood hchild
    (CorrectedLQOppTwoNonbaseHead.not_double v hv) true
  refine ⟨bS - kS + kQ - bQ, bH - kH + kQ - bQ, ?_, ?_, ?_⟩
  · intro z hz hqz
    have h1 := hS z hz
    have h2 := hQ z hqz
    have h3 := hbS z hz
    have h4 := hbQ z hqz
    change F z = pieceVal S z + bS at h3
    change G z = pieceVal Q z + bQ at h4
    linarith
  · intro z hz hqz
    have h1 := hH z hz
    have h2 := hQ z hqz
    have h3 := hbH z hz
    have h4 := hbQ z hqz
    change F z = pieceVal H z + bH at h3
    change G z = pieceVal Q z + bQ at h4
    linarith
  · intro z hz hhz
    have h1 := hS z hz
    have h2 := hH z hhz
    have h3 := hbS z hz
    have h4 := hbH z hhz
    change F z = pieceVal S z + bS at h3
    change F z = pieceVal H z + bH at h4
    linarith

/-- The positive stem has one difference against the actual opposite even
child. The head/Q comparison keeps the same selected-register reading, and
a shared stem/head site identifies the two constants. -/
theorem positive_stem_comparison (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (f : Word → JSlice) (v q : Word) (hv : ¬ IsBase v) (hq : (regsAt v).2 = some q)
    (n : ℕ) (hg : GoodBelow D f n)
    (hlen : (v ++ [Digit.two] ++ [Digit.three]).length ≤ n) :
    let u := v ++ [Digit.two]
    let C := CorrectedHeadColumn.evenOff u true false +
      CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true
    let F : Site → ℤ := pieceVal (outer f u true false)
    let G : Site → ℤ := fun z => (f u).tEven.val (z - C) +
      dotS (CorrectedLQOpp.oppAff (u ++ [Digit.three]) true) z
    ∃ cS cH : ℤ,
      (∀ z ∈ (placedStem f v).placed, z - C ∈ (f u).tEven.dom → F z - G z = cS) ∧
      (∀ z ∈ (head D f u false true 0).placed,
        z - (C + q0Off u .q1Plus) ∈ (f q).tEven.dom → F z - G z = cH) ∧
      (∀ z ∈ (placedStem f v).placed, z ∈ (head D f u false true 0).placed → cS = cH) := by
  dsimp only
  let u := v ++ [Digit.two]
  let C := CorrectedHeadColumn.evenOff u true false +
    CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true
  let S := placedStem f v
  let Q := placedQ f v q
  let H := head D f u false true 0
  let F : Site → ℤ := pieceVal (outer f u true false)
  let G : Site → ℤ := fun z => (f u).tEven.val (z - C) +
    dotS (CorrectedLQOpp.oppAff (u ++ [Digit.three]) true) z
  change ∃ cS cH : ℤ,
    (∀ z ∈ S.placed, z - C ∈ (f u).tEven.dom → F z - G z = cS) ∧
    (∀ z ∈ H.placed, z - (C + q0Off u .q1Plus) ∈ (f q).tEven.dom → F z - G z = cH) ∧
    (∀ z ∈ S.placed, z ∈ H.placed → cS = cH)
  have hu : u.length < n := by simp [u] at hlen ⊢; omega
  obtain ⟨cS, cH, hs, hh, htie⟩ := stem_head_q_comparisons D f v q hv hq n hg hlen
  have hcover := CorrectedLQOppTwoNonbaseStem.placed_stem_opposite_only_q D hS f v q hv hq n hg hu
  change ∀ z ∈ S.placed, z - C ∈ (f u).tEven.dom →
    z - (C + q0Off u .q1Plus) ∈ (f q).tEven.dom at hcover
  refine ⟨cS, cH, ?_, ?_, htie⟩
  · intro z hz ho
    have hqz := hcover z hz ho
    have hQ : z ∈ Q.placed := by
      apply (LTransport.mem_placed_std _ _ _ _).2
      exact hqz
    exact hs z hz hQ
  · intro z hz hqz
    have hQ : z ∈ Q.placed := by
      apply (LTransport.mem_placed_std _ _ _ _).2
      exact hqz
    exact hh z hz hQ

set_option maxHeartbeats 400000 in
/-- The positive stem and first head share a physical site. The site is a
standard corner and is read in the first alternate odd subpiece. -/
theorem stem_head_contact (D : JointData) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v) (n : ℕ) (hg : GoodBelow D f n)
    (hlen : (v ++ [Digit.two]).length < n) :
    ∃ z : Site, z ∈ (placedStem f v).placed ∧
      z ∈ (head D f (v ++ [Digit.two]) false true 0).placed := by
  let u := v ++ [Digit.two]
  let O := CorrectedHeadColumn.evenOff u true false
  let X : Site := if W1Odd v then vP1 u + vP2 u + (1, -1) else vP2 u + (1, 0)
  let Y : Site := if W1Odd v then vP1 v + vP2 v + (1, -1) else vP2 v + (1, 0)
  let z := stdCorner v false + O + X
  have hvl : v.length < n := lt_trans (by simp) hlen
  have hJ : ∀ w : Word, w.length < v.length → IsJointSlice D f w := by
    intro w hw
    exact (hg w (lt_trans hw hvl)).1
  have hGrand := (JointRot.stdCorners_reg D f v hv hJ).1
  have hr : (regsAt u).1 = some v := by
    rw [show u = v ++ [Digit.two] from rfl, WeakStepPaper.regsAt_snoc]
    rfl
  have hb : below f u v = f v := below_of_lt f u v (by simp [u])
  have hStd := ConnectedAltL.stdCorners_fst' D f (below f u) u v hr hb (hg v hvl).1
  rw [hr] at hStd
  change StdCorners (below f u v).tOdd (vP1 u) (vP2 u) at hStd
  rw [hb] at hStd
  have hx : X ∈ (f v).tOdd.dom := by
    cases ho : W1Odd v
    · simpa [X, ho] using hStd.cY1
    · simpa [X, ho] using hStd.cD
  have hy : Y ∈ (regOdo D.S (fun w => (below f v w).tOdd) (fun w => (below f v w).tEven)
      (regsAt v).1 true).dom := by
    cases ho : W1Odd v
    · simpa [Y, ho] using hGrand.cY1
    · simpa [Y, ho] using hGrand.cD
  have hAlt := (ConnectedL.altO_sub D f v hv (hg v hvl).1).1 Y hy
  have frame := common_frame D f v []
  change placedStem f v = stdPiece (f v).tOdd (stdCorner v false + O) 0 ∧ _ at frame
  have hHoff : (head D f u false true 0).off = headCorner v false + O := by
    rw [frame.2.2.1]
    rfl
  have hHodo : (head D f u false true 0).odo = (f v).aOdd :=
    CorrectedLQOppTwo.head_odo D f v true
  have hcoord : z - (headCorner v false + O) =
      altOff v (altP0Coeff (W1Odd v) .dsP1Plus) + Y := by
    cases ho : W1Odd v <;> apply Prod.ext
    all_goals simp [z, X, Y, ho, stdCorner, stdOff, headCorner, headOff,
      altOff, altP0Coeff, coeffOff, u, vP1, vP2, vQ1, vQ2,
      parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine,
      texV1Odd, texV1Even, texV2]
    all_goals ring
  refine ⟨z, ?_, ?_⟩
  · rw [frame.1]
    apply JointRot.mem_placed.mpr
    change z - (stdCorner v false + O) ∈ (f v).tOdd.dom
    have he : z - (stdCorner v false + O) = X := by dsimp [z]; abel
    rwa [he]
  · apply JointRot.mem_placed.mpr
    rw [hHodo, hHoff, hcoord]
    exact hAlt

/-- The actual positive stem and the even-register branch of the first
head have the same difference against the opposite standard even child. -/
theorem positive_stem_head_q_comparison (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (f : Word → JSlice) (v q : Word) (hv : ¬ IsBase v) (hq : (regsAt v).2 = some q)
    (n : ℕ) (hg : GoodBelow D f n)
    (hlen : (v ++ [Digit.two] ++ [Digit.three]).length ≤ n) :
    let u := v ++ [Digit.two]
    let C := CorrectedHeadColumn.evenOff u true false +
      CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true
    let F : Site → ℤ := pieceVal (outer f u true false)
    let G : Site → ℤ := fun z => (f u).tEven.val (z - C) +
      dotS (CorrectedLQOpp.oppAff (u ++ [Digit.three]) true) z
    ∃ c : ℤ,
      (∀ z ∈ (placedStem f v).placed, z - C ∈ (f u).tEven.dom → F z - G z = c) ∧
      (∀ z ∈ (head D f u false true 0).placed,
        z - (C + q0Off u .q1Plus) ∈ (f q).tEven.dom → F z - G z = c) := by
  dsimp only
  have hu : (v ++ [Digit.two]).length < n := by simp at hlen ⊢; omega
  obtain ⟨cS, cH, hs, hh, htie⟩ := positive_stem_comparison D hS f v q hv hq n hg hlen
  obtain ⟨z, hzS, hzH⟩ := stem_head_contact D f v hv n hg hu
  have he := htie z hzS hzH
  subst cH
  exact ⟨cS, hs, hh⟩

end FLatticePaper.Tiles.CorrectedLQOppTwoNonbaseStemValues
