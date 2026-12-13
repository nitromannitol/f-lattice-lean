import FLatticePaper.Tiles.LOppAltZeroEntryTwoDirect
import FLatticePaper.Tiles.LPiecesGeneric

/-! # Rotated contacts for the direct entry-two comparison

The entry-two anchor and the standard row contact have distinguished
coordinates in the quarter-turn charts of their register odometers. -/

namespace FLatticePaper.Tiles.LOppAltZeroEntryTwoRotation

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly LCorrecProps CorrectedHeadHeights SiteStrings
open LOppAltZeroEntryTwoContact LOppAltZeroEntryTwoDirect

/-- The direct alternate anchor is a rotated even-parent corner, while
the actual standard row contact is the rotated odd half-turn of zero. -/
theorem direct_rotated_coordinates (D : JointData) (f : Word → JSlice) (v : Word)
    (hp : W1Odd v = true) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true 1
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    let R := physicalEntryTwo f v
    let contact := localContact f v + CorrectedLQ.offQ w false
    let cf := texV1Even (fracEven v) - ((0 : ℤ), (1 : ℤ))
    let center := TileHalfTurnStd.cOdd (fracOdd (swapW v))
    JointRot.rotR (R.off - H.off - (altCf v true).1) =
        vQ1 (swapW v) + ((1 : ℤ), (0 : ℤ)) ∧
      JointRot.rotR (contact - Q.off - cf) = center := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let H := head D f u true true 1
  let Q := LOppAltZeroStemHeadFrame.physicalRow f v
  let R := physicalEntryTwo f v
  let contact := localContact f v + CorrectedLQ.offQ w false
  let cf := texV1Even (fracEven v) - ((0 : ℤ), (1 : ℤ))
  let center := TileHalfTurnStd.cOdd (fracOdd (swapW v))
  have haxes := JointRot.vecs_swapW v
  have hrotY : JointRot.rotR (vP2 v) = vQ1 (swapW v) := by
    rw [haxes.2.2.1]
    apply Prod.ext <;> simp [JointRot.rotR, vP2, texV2, add_comm]
  have hA := LOppAltZeroUnshiftedHead.odd_even_first_period_relation v
  have hcf : (altCf v true).1 = vQ1 u - ((0 : ℤ), (1 : ℤ)) := by
    rw [LOppAltZeroHeadSupport.direct_head_rotation_offset v hp, hA]
    abel
  have hframe := LOppAltZeroEntryTwoUnshifted.unshifted_frame v
  simp only [hp, if_true] at hframe
  have hhead : R.off - H.off = vP2 v + vQ1 u := by
    rw [head_entry_two_offset D f v, hframe]
  have hparents := AltParentSharedSites.axes_at v true
  have hperiod : vQ2 u = vP2 v + vP2 v + vQ2 v := by
    simpa [u, CorrectedPlacementFrames.exit] using hparents.2.2.2
  have hstd : texV1Even (fracEven v) = vQ1 u := by
    apply Prod.ext <;>
      simp [u, fracEven, vQ1, parentsAt_append_singleton, Parents.step,
        Parents.current, Parents.combine, texV1Even]
  have hrow : contact - Q.off = vQ2 u + ((1 : ℤ), (0 : ℤ)) := by
    have h := (direct_contact_coordinates f v hp).2
    change contact - Q.off - (2 : ℤ) • vP2 v = vQ2 v + ((1 : ℤ), (0 : ℤ)) at h
    rw [hperiod]
    simp only [two_smul] at h
    calc
      contact - Q.off = (contact - Q.off - (vP2 v + vP2 v)) + (vP2 v + vP2 v) := by abel
      _ = _ := by rw [h]; abel
  have hcenter : center = vP1 (swapW v) + (2 : ℤ) • vQ1 (swapW v) +
      vP2 (swapW v) + vQ2 (swapW v) + ((1 : ℤ), (-1 : ℤ)) := by
    apply Prod.ext <;>
      simp [center, TileHalfTurnStd.cOdd, fracOdd, vP1, vP2, vQ1, vQ2,
        Parents.current, Parents.combine, texV1Odd, texV1Even, texV2] <;> ring
  constructor
  · rw [hhead, hcf]
    calc
      JointRot.rotR (vP2 v + vQ1 u - (vQ1 u - ((0 : ℤ), (1 : ℤ)))) =
          JointRot.rotR (vP2 v + ((0 : ℤ), (1 : ℤ))) := by congr 1; abel
      _ = JointRot.rotR (vP2 v) + ((1 : ℤ), (0 : ℤ)) := by
        apply Prod.ext <;> simp [JointRot.rotR]
      _ = _ := by rw [hrotY]
  · change JointRot.rotR (contact - Q.off - cf) = center
    dsimp only [cf]
    rw [hrow, hstd, hperiod, hcenter, haxes.1, haxes.2.1,
      haxes.2.2.1, haxes.2.2.2.1]
    apply Prod.ext <;>
      simp [u, JointRot.rotR, vP2, vQ1, vQ2, texV2, texV1Even,
        parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine] <;> ring

/-- Both rotated readings use actual supported sites. The standard value
at the row contact is the half-turn value of the swapped odd origin. -/
theorem direct_rotated_readings (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hB : PaperAltBdry D) (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = true) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true 1
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    let R := physicalEntryTwo f v
    let contact := localContact f v + CorrectedLQ.offQ w false
    let a := vQ1 (swapW v) + ((1 : ℤ), (0 : ℤ))
    let center := TileHalfTurnStd.cOdd (fracOdd (swapW v))
    ∃ cAlt cStd : ℤ,
      R.off ∈ H.placed ∧ contact ∈ Q.placed ∧
      a ∈ (f (swapW v)).aEven.dom ∧ center ∈ (f (swapW v)).tOdd.dom ∧
      pieceVal H R.off = (f (swapW v)).aEven.val a + h0 a - cAlt + dotS H.aff R.off ∧
      2 * (pieceVal Q contact - (f (swapW v)).tOdd.val 0 - h0 center + cStd -
        dotS Q.aff contact) = dotS (TileHalfTurnStd.aF (fracOdd (swapW v))) center := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let H := head D f u true true 1
  let Q := LOppAltZeroStemHeadFrame.physicalRow f v
  let R := physicalEntryTwo f v
  let contact := localContact f v + CorrectedLQ.offQ w false
  let a := vQ1 (swapW v) + ((1 : ℤ), (0 : ℤ))
  let center := TileHalfTurnStd.cOdd (fracOdd (swapW v))
  let cf := texV1Even (fracEven v) - ((0 : ℤ), (1 : ℤ))
  have hvlen : v.length < w.length := by simp [u, w]
  have hswlen : (swapW v).length < w.length := by rwa [JointRot.length_swapW]
  have sl (k : Word) (hk : k.length < w.length) :=
    JointRot.family_slopes D f k.length (fun l hl => (hg l (lt_of_le_of_lt hl hk)).1)
      (JointRot.baseSlopes_paper D hS hA) k le_rfl
  have hback (x : Site) : mulI (JointRot.rotR x) = x := by
    apply Prod.ext <;> simp [mulI, JointRot.rotR]
  have hcoords := direct_rotated_coordinates D f v hp
  have haltcoord : mulI a + (altCf v true).1 = R.off - H.off := by
    have h := congrArg mulI hcoords.1
    simp only [hback] at h
    rw [← h]
    abel
  have hstdcoord : mulI center + cf = contact - Q.off := by
    have h := congrArg mulI hcoords.2
    simp only [hback] at h
    change contact - Q.off - cf = mulI center at h
    calc
      mulI center + cf = (contact - Q.off - cf) + cf := by rw [h]
      _ = contact - Q.off := by abel
  have hzH : R.off ∈ H.placed :=
    (LOppAltZeroEntryTwoIncrement.direct_zero_anchor D hB f v hv hg hp).2.2.2.1
  have hcQ : contact ∈ Q.placed := (standard_entry_contact D f v hg).2.2.2.2.2
  have hrawH : R.off - H.off ∈ (f v).aOdd.dom := by
    have h := JointRot.mem_placed.mp hzH
    rw [LOppAltZeroHeadTrace.head_odo D f v Digit.one (by decide) 1] at h
    exact h
  obtain ⟨_, _, tileV, _⟩ := (hg v hvlen).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hdo, _⟩ := tileV
  have hdomO : (f v).aOdd.dom = altOddT v := hdo.trans (hB v).1
  obtain ⟨_, _, tileR, _⟩ := (hg (swapW v) hswlen).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hde⟩ := tileR
  have hdomE : (f (swapW v)).aEven.dom = altEvenT (swapW v) := hde.trans (hB (swapW v)).2
  have ha : a ∈ (f (swapW v)).aEven.dom := by
    rw [hdomE]
    apply ((CorrectedCellRotation.alt_odd v) a).2
    rw [haltcoord, ← hdomO]
    exact hrawH
  obtain ⟨β, hβ⟩ := (sl (swapW v) hswlen).1
  have hzero : (0 : Site) ∈ (f (swapW v)).tOdd.dom :=
    (hβ 0 (JointRot.shape_00 ZTile.one)).1
  have hturn := (TileHalfTurnInput.raw_below D hS hA f w.length hg (swapW v) hswlen).1 0 hzero
  change center - (0 : Site) ∈ (f (swapW v)).tOdd.dom ∧
    2 * ((f (swapW v)).tOdd.val (center - 0) - (f (swapW v)).tOdd.val 0) =
      dotS (TileHalfTurnStd.aF (fracOdd (swapW v))) center -
        2 * dotS (TileHalfTurnStd.aF (fracOdd (swapW v))) 0 at hturn
  have hcenter : center ∈ (f (swapW v)).tOdd.dom := by
    simpa only [sub_zero] using hturn.1
  have hturnval : 2 * ((f (swapW v)).tOdd.val center - (f (swapW v)).tOdd.val 0) =
      dotS (TileHalfTurnStd.aF (fracOdd (swapW v))) center := by
    simpa only [sub_zero, dotS, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero] using hturn.2
  have haltrot := JointRot.rawRot_of_altRotation_slopes (f v).aOdd (f (swapW v)).aEven
    (altCf v true).1 (altCf v true).2 (hg v hvlen).2.2.2.1.2.2.1
    (sl v hvlen).2.2.1 (sl (swapW v) hswlen).2.2.2
  have hstdrot := JointRot.rawRot_of_tileRotation_slopes (f v).tEven (f (swapW v)).tOdd
    (texV1Even (fracEven v)) (hg v hvlen).2.2.2.1.2.1
    (sl v hvlen).2.1 (sl (swapW v) hswlen).1
  obtain ⟨cAlt, hAlt⟩ := haltrot
  obtain ⟨cStd, hStd⟩ := hstdrot
  have haVal := (hAlt a ha).2
  have hsVal := (hStd center hcenter).2
  rw [haltcoord] at haVal
  change (f (swapW v)).tOdd.val center =
    (f v).tEven.val (mulI center + cf) - h0 center + dotS 0 center + cStd at hsVal
  rw [hstdcoord] at hsVal
  have hfactor : (altCf v true).2 = 0 := by simp [altCf, hp]
  rw [hfactor] at haVal
  simp only [dotS, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero] at haVal hsVal
  have hHval : pieceVal H R.off = (f v).aOdd.val (R.off - H.off) + dotS H.aff R.off := by
    change H.odo.val (R.off - H.off) + dotS H.aff R.off = _
    have hodo : H.odo = (f v).aOdd :=
      LOppAltZeroHeadTrace.head_odo D f v Digit.one (by decide) 1
    rw [hodo]
  have hQval : pieceVal Q contact = (f v).tEven.val (contact - Q.off) + dotS Q.aff contact := rfl
  refine ⟨cAlt, cStd, hzH, hcQ, ha, hcenter, ?_, ?_⟩
  · linarith only [hHval, haVal]
  · linarith only [hQval, hsVal, hturnval]

/-- The direct overlap comparison is equivalent to a rotated scalar
identity with the same constant as the existing row comparison. -/
theorem direct_rotated_scalar (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = true) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true
    let L := outer f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    let R := physicalEntryTwo f v
    let contact := localContact f v + P.off
    let a := vQ1 (swapW v) + ((1 : ℤ), (0 : ℤ))
    let center := TileHalfTurnStd.cOdd (fracOdd (swapW v))
    (tEP D f u)[2]? = some (localEntryTwo f v) ∧
      (tEP D f u)[4]? = some (LOppAltZeroRegister.rowOne f u v) ∧
      (aEP D f w)[0]? = some L ∧ (aEP D f w)[2]? = some P ∧
      contact ∈ R.placed ∧ contact ∈ Q.placed ∧
      R.off ∈ (H 1).placed ∧ R.off ∈ R.placed ∧
      a ∈ (f (swapW v)).aEven.dom ∧ center ∈ (f (swapW v)).tOdd.dom ∧
      ∃ C K bQ bH d cAlt cStd : ℤ,
        K = C + (pieceVal Q contact - pieceVal R contact) + bQ - bH ∧
        (∀ z ∈ Q.placed, pieceVal P z = pieceVal Q z + bQ) ∧
        (∀ z ∈ (H 1).placed, pieceVal L z = pieceVal (H 1) z + bH) ∧
        (∀ z ∈ Q.placed,
          (z ∈ (LOppAltZeroStemHeadFrame.physicalStem f v).placed ∨
            z ∈ (H 0).placed ∨ z ∈ (H 1).placed) → pieceVal L z - pieceVal P z = C) ∧
        (∀ y ∈ placedSites (vRevStringAt (vWordOf v false).reverse 0),
          y + altOffsetS v ∈ (f v).aOdd.dom ∧ y ∈ (f v).tOdd.dom ∧
          (f v).aOdd.val (y + altOffsetS v) = (f v).tOdd.val y +
            (if W1Odd v then dotS (aP2 v) y else 0) + d) ∧
        pieceVal (H 1) R.off = (f (swapW v)).aEven.val a + h0 a - cAlt +
          dotS (H 1).aff R.off ∧
        2 * (pieceVal Q contact - (f (swapW v)).tOdd.val 0 - h0 center + cStd -
          dotS Q.aff contact) = dotS (TileHalfTurnStd.aF (fracOdd (swapW v))) center ∧
        ((∀ z ∈ (H 1).placed, z ∈ R.placed → pieceVal L z - pieceVal P z = C) ↔
          2 * ((f (swapW v)).aEven.val a + h0 a - cAlt + dotS (H 1).aff R.off -
            (f (swapW v)).tOdd.val 0 - h0 center + cStd - dotS Q.aff contact -
            (C + bQ - bH - R.aff.1)) =
              dotS (TileHalfTurnStd.aF (fracOdd (swapW v))) center) := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let H := head D f u true true
  let L := outer f u true true
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let Q := LOppAltZeroStemHeadFrame.physicalRow f v
  let R := physicalEntryTwo f v
  let contact := localContact f v + P.off
  let a := vQ1 (swapW v) + ((1 : ℤ), (0 : ℤ))
  let center := TileHalfTurnStd.cOdd (fracOdd (swapW v))
  obtain ⟨he2, he4, heL, heP, hcR, hcQ, hzH, hzR, _, _, C, K, bQ, bH, d,
    hK, hQ, hH, hC, hleft, hreduce⟩ :=
      direct_contact_scalar D hS hA hB hAnc hlS f v hv hg hp
  obtain ⟨cAlt, cStd, _, _, ha, hcenter, halt, hstd⟩ :=
    direct_rotated_readings D hS hA hB f v hv hg hp
  change pieceVal (H 1) R.off = (f (swapW v)).aEven.val a + h0 a - cAlt +
    dotS (H 1).aff R.off at halt
  change 2 * (pieceVal Q contact - (f (swapW v)).tOdd.val 0 - h0 center + cStd -
    dotS Q.aff contact) = dotS (TileHalfTurnStd.aF (fracOdd (swapW v))) center at hstd
  refine ⟨he2, he4, heL, heP, hcR, hcQ, hzH, hzR, ha, hcenter,
    C, K, bQ, bH, d, cAlt, cStd, hK, hQ, hH, hC, hleft, halt, hstd, ?_⟩
  constructor
  · intro hall
    have h := hreduce.1 hall
    change pieceVal (H 1) R.off - pieceVal Q contact = C + bQ - bH - R.aff.1 at h
    change 2 * ((f (swapW v)).aEven.val a + h0 a - cAlt + dotS (H 1).aff R.off -
      (f (swapW v)).tOdd.val 0 - h0 center + cStd - dotS Q.aff contact -
      (C + bQ - bH - R.aff.1)) = dotS (TileHalfTurnStd.aF (fracOdd (swapW v))) center
    linarith only [h, halt, hstd]
  · intro h
    change 2 * ((f (swapW v)).aEven.val a + h0 a - cAlt + dotS (H 1).aff R.off -
      (f (swapW v)).tOdd.val 0 - h0 center + cStd - dotS Q.aff contact -
      (C + bQ - bH - R.aff.1)) = dotS (TileHalfTurnStd.aF (fracOdd (swapW v))) center at h
    apply hreduce.2
    change pieceVal (H 1) R.off - pieceVal Q contact = C + bQ - bH - R.aff.1
    linarith only [h, halt, hstd]

/-- The rotated alternate anchor is read by an actual scheduled piece
of the swapped even alternate tile, without choosing a uniform copy. -/
theorem direct_rotated_alternate_piece (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hB : PaperAltBdry D) (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = true) :
    let a := vQ1 (swapW v) + ((1 : ℤ), (0 : ℤ))
    ∃ (i : ℕ) (p : Piece) (b : ℤ),
      (aEP D f (swapW v))[i]? = some p ∧ a ∈ p.placed ∧
        ∀ x ∈ p.placed, (f (swapW v)).aEven.val x = pieceVal p x + b := by
  let w := (v ++ [Digit.one]) ++ [Digit.three]
  let a := vQ1 (swapW v) + ((1 : ℤ), (0 : ℤ))
  have hswlen : (swapW v).length < w.length := by
    rw [JointRot.length_swapW]
    simp [w]
  obtain ⟨_, _, _, _, ha, _, _, _⟩ := direct_rotated_readings D hS hA hB f v hv hg hp
  have hR : RespectsPieces (f (swapW v)).aEven (aEP D f (swapW v)) :=
    ((hg (swapW v) hswlen).1.2.2.1.2.1 (Standard.nonbase_swap hv)).2.2.2
  have haUnion : a ∈ pieceUnion (aEP D f (swapW v)) := by rw [← hR.1]; exact ha
  obtain ⟨p, hp', hap⟩ := JointGlue.mem_pieceUnion.mp haUnion
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp'
  obtain ⟨b, hb⟩ := hR.2 p hp'
  have hexc : p.exc = ∅ := LPiecesGeneric.tileAltEven_exc D.S
    (fun x => (below f (swapW v) x).tOdd) (fun x => (below f (swapW v) x).tEven)
    (fun x => (below f (swapW v) x).aOdd) (fun x => (below f (swapW v) x).aEven)
    (fun x => (below f (swapW v) x).lEven) (swapW v) p hp'
  refine ⟨i, p, b, hi, hap, ?_⟩
  intro x hx
  have h := hb x hx (by rw [hexc]; simp)
  simpa only [pieceVal] using h

end FLatticePaper.Tiles.LOppAltZeroEntryTwoRotation
