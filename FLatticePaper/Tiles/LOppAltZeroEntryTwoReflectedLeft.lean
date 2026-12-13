import FLatticePaper.Tiles.LOppAltZeroEntryTwoReflectedTrace
import FLatticePaper.Tiles.LOppAltZeroSecondWordPeriod
import FLatticePaper.Tiles.VerticalRight

/-! # The unrotated reflected left trace

The actual odd first-period overlap lies on one standard left trace. When
the translated point has the same support, the two alternate readings use
that trace with one intercept.
-/

namespace FLatticePaper.Tiles.LOppAltZeroEntryTwoReflectedLeft

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly LCorrecProps CorrectedHeadHeights SiteStrings StandardBoundary MixedCompatEdges
open LOppAltZeroEntryTwoContact LOppAltZeroEntryTwoUnshifted

/-- An odd first-period overlap point lies on the standard left boundary
used by the odd side trace. -/
theorem odd_left_edge_of_overlap (v : Word) (z : Site)
    (hz : z ∈ oddTile v) (hzA : z + texV1Odd (fracOdd v) ∈ oddTile v) :
    edge (hWordOf v false) (hWordOf (swapW v) true)
      (texV1Odd (fracOdd v)) (texV2 (fracOdd v)) .vMinus z := by
  have hwalk := OverlapSides.odd_left_of_overlap v z hz hzA
  have hrot : oddRight v = (gH (hWordOf (swapW v) true)).map Unit4.mulI := by
    rw [VerticalRight.oddRight_eq_gV, gV]
    exact congrArg (fun s => (gH s).map Unit4.mulI) (VerticalRight.flipW_vWordOf v false)
  rw [hrot, VerticalRight.walk_zero_map_mulI, List.mem_map] at hwalk
  obtain ⟨y, hy, hpoint⟩ := hwalk
  have hsum : F2Word.sum (oddRight v) = texV2 (fracOdd v) + ((1 : ℤ), (0 : ℤ)) := by
    have h := H3Data.sum_oddRight_eq v
    simpa [texV2, fracOdd] using h
  have hm : mulI y = texV2 (fracOdd v) + ((1 : ℤ), (0 : ℤ)) - z := by
    rw [← hrot, hsum] at hpoint
    exact hpoint
  change ∃ y ∈ F2Word.walk 0 (gH (hWordOf (swapW v) true)),
    texV1Odd (fracOdd v) + texV2 (fracOdd v) + ((1 : ℤ), (-1 : ℤ)) - z =
      mulI y + (texV1Odd (fracOdd v) - ((0 : ℤ), (1 : ℤ)))
  refine ⟨y, hy, ?_⟩
  have e : ((1, -1) : Site) = ((1, 0) : Site) - (0, 1) := by decide
  rw [hm, e]
  abel

set_option maxHeartbeats 400000 in
/-- The standard odd first-period overlap has a single left-trace
intercept and its actual reversed-string support. -/
theorem odd_first_overlap_trace (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    ∃ J : ℤ, ∀ s ∈ oddTile v, s + vP1 (v ++ [Digit.one]) ∈ oddTile v →
      s ∈ placedSites (vRevStringAt (vWordOf v false).reverse 0) ∧
      s ∈ (f v).tOdd.dom ∧
      (f v).tOdd.val s = centeredQuarterTurnCorrection s + J := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  have hv : v.length < w.length := by simp [u, w]
  have hdom : (f v).tOdd.dom = oddTile v := by
    rw [(WeakStepAssembly.slice_domains D f v (hg v hv).1).1, hS]
    rfl
  obtain ⟨J, hJ⟩ := LOppAltZeroSecondWordPeriod.odd_side_trace D hS hA f v w.length hg hv .vMinus
  refine ⟨J, ?_⟩
  intro s hs hsA
  have hstr := LOppAltZeroLeftAnchor.actual_left_string v s hs hsA
  have hsdom : s ∈ (f v).tOdd.dom := by rwa [hdom]
  have hsA' : s + texV1Odd (fracOdd v) ∈ oddTile v := by
    simpa only [LOppAltZeroHeadSupport.head_first_period] using hsA
  have hedge := odd_left_edge_of_overlap v s hs hsA'
  have hval := hJ s hsdom hedge
  simp only [edgeHeight, JointFamily.h0] at hval
  refine ⟨hstr, hsdom, ?_⟩
  linarith only [hval]

/-- The old odd transverse vector has the affine factor of its harmonic
increment. -/
theorem half_old_odd_period (v : Word) : hHalf (vP2 v) = aP2 v := by
  apply Prod.ext <;> simp [hHalf, vP2, texV2, aP2, offsetA] <;> omega

/-- The centered correction has the old odd period's exact affine
increment at every integer site. -/
theorem correction_old_odd_period (v : Word) (s : Site) :
    centeredQuarterTurnCorrection (s + vP2 v) - centeredQuarterTurnCorrection s =
      dotS (aP2 v) s + centeredQuarterTurnCorrection (vP2 v) := by
  have he : EvenSite (vP2 v) := (LOppAltZeroAffine.period_vectors_even v).2.1
  have h := JointRot.h0_sub (s + vP2 v) (vP2 v) he
  rw [add_sub_cancel_right, half_old_odd_period] at h
  rw [JointRot.dotS_add] at h
  simp only [JointFamily.h0] at h
  linarith only [h]

set_option maxHeartbeats 400000 in
/-- The point one step from the register contact has the indicated
added-head and row coordinates in the reflected frame. -/
theorem reflected_calibration_coordinates (D : JointData) (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = false) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true 1
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    let R := physicalEntryTwo f v
    let contact := localContact f v + P.off
    let zstar := contact + ((1 : ℤ), (0 : ℤ))
    contact ∈ R.placed ∧ contact ∈ Q.placed ∧
      zstar = R.off + vP1 u + ((1 : ℤ), (-1 : ℤ)) ∧
      zstar - H.off = vP2 v + ((1 : ℤ), (-1 : ℤ)) ∧
      zstar - Q.off = vQ1 u + vQ2 u + ((1 : ℤ), (-1 : ℤ)) := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let H := head D f u true true 1
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let Q := LOppAltZeroStemHeadFrame.physicalRow f v
  let R := physicalEntryTwo f v
  let contact := localContact f v + P.off
  let zstar := contact + ((1 : ℤ), (0 : ℤ))
  have hc := LOppAltZeroEntryTwoReflectedTrace.reflected_contact_coordinates D f v hg hp
  change contact - R.off = vP1 u - ((0 : ℤ), (1 : ℤ)) ∧
    contact - Q.off = vQ1 u + vQ2 u - ((0 : ℤ), (1 : ℤ)) ∧
    contact ∈ R.placed ∧ contact ∈ Q.placed at hc
  have hd := head_entry_two_offset D f v
  change R.off - H.off = entryTwoHeadDisplacement v at hd
  have hf := unshifted_frame v
  simp only [hp, Bool.false_eq_true, if_false] at hf
  rw [hf] at hd
  have e : ((1, -1) : Site) = ((1, 0) : Site) - (0, 1) := by decide
  have hzstar : zstar = R.off + vP1 u + ((1 : ℤ), (-1 : ℤ)) := by
    dsimp [zstar]
    calc
      contact + ((1 : ℤ), (0 : ℤ)) = (contact - R.off) + R.off + (1, 0) := by abel
      _ = _ := by rw [hc.1, e]; abel
  refine ⟨hc.2.2.1, hc.2.2.2, hzstar, ?_, ?_⟩
  · change zstar - H.off = vP2 v + ((1 : ℤ), (-1 : ℤ))
    rw [hzstar]
    calc
      R.off + vP1 u + ((1 : ℤ), (-1 : ℤ)) - H.off =
          (R.off - H.off) + vP1 u + (1, -1) := by abel
      _ = _ := by rw [hd]; abel
  · change contact + ((1 : ℤ), (0 : ℤ)) - Q.off = vQ1 u + vQ2 u + ((1 : ℤ), (-1 : ℤ))
    calc
      contact + ((1 : ℤ), (0 : ℤ)) - Q.off = (contact - Q.off) + (1, 0) := by abel
      _ = _ := by rw [hc.2.1, e]; abel

set_option maxHeartbeats 400000 in
/-- If both points have the actual odd first-period support, the
alternate readings have the old odd period's harmonic increment. -/
theorem common_left_increment (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = false) :
    let u := v ++ [Digit.one]
    ∃ d J : ℤ, ∀ s ∈ oddTile v, s + vP1 u ∈ oddTile v →
      s + vP2 v ∈ oddTile v → s + vP2 v + vP1 u ∈ oddTile v →
      s ∈ placedSites (vRevStringAt (vWordOf v false).reverse 0) ∧
      s + vP2 v ∈ placedSites (vRevStringAt (vWordOf v false).reverse 0) ∧
      s ∈ (f v).aOdd.dom ∧ s + vP2 v ∈ (f v).aOdd.dom ∧
      (f v).aOdd.val s = centeredQuarterTurnCorrection s + J + d ∧
      (f v).aOdd.val (s + vP2 v) = centeredQuarterTurnCorrection (s + vP2 v) + J + d ∧
      (f v).aOdd.val (s + vP2 v) - (f v).aOdd.val s - dotS (aP2 v) s =
        centeredQuarterTurnCorrection (vP2 v) := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  have hvlen : v.length < w.length := by simp [u, w]
  obtain ⟨d, hd⟩ := AltStdLeft.alt_std_left D hS hA hB hAnc hlS f w.length hg v hvlen hv
  obtain ⟨J, hJ⟩ := odd_first_overlap_trace D hS hA f v hg
  have hp' : (phase v == 1) = false := hp
  have hshift : altOffsetS v = 0 := by simp [altOffsetS, hp']
  refine ⟨d, J, ?_⟩
  intro s hs hsA hr hrA
  have h1 := hJ s hs hsA
  have h2 := hJ (s + vP2 v) hr hrA
  have ha1 := hd s h1.1
  have ha2 := hd (s + vP2 v) h2.1
  simp only [hshift, add_zero, hp, Bool.false_eq_true, if_false] at ha1 ha2
  have hval1 : (f v).aOdd.val s = centeredQuarterTurnCorrection s + J + d := by
    linarith only [ha1.2.2, h1.2.2]
  have hval2 : (f v).aOdd.val (s + vP2 v) =
      centeredQuarterTurnCorrection (s + vP2 v) + J + d := by
    linarith only [ha2.2.2, h2.2.2]
  have hperiod := correction_old_odd_period v s
  exact ⟨h1.1, h2.1, ha1.1, ha2.1, hval1, hval2, by linarith only [hval1, hval2, hperiod]⟩

set_option maxHeartbeats 400000 in
/-- The original reflected comparison reduces to one scalar whenever the
translated point has the two actual odd first-period memberships. -/
theorem normalized_reflected_left_scalar (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = false) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true
    let L := outer f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    let R := physicalEntryTwo f v
    let contact := localContact f v + P.off
    (tEP D f u)[2]? = some (localEntryTwo f v) ∧
      (tEP D f u)[4]? = some (LOppAltZeroRegister.rowOne f u v) ∧
      (aEP D f w)[0]? = some L ∧ (aEP D f w)[2]? = some P ∧
      contact ∈ R.placed ∧ contact ∈ Q.placed ∧
      ∃ C K bQ bH d : ℤ,
        K = C + (pieceVal Q contact - pieceVal R contact) + bQ - bH ∧
        (∀ z ∈ Q.placed, pieceVal P z = pieceVal Q z + bQ) ∧
        (∀ z ∈ (H 1).placed, pieceVal L z = pieceVal (H 1) z + bH) ∧
        (∀ z ∈ Q.placed,
          (z ∈ (LOppAltZeroStemHeadFrame.physicalStem f v).placed ∨
            z ∈ (H 0).placed ∨ z ∈ (H 1).placed) → pieceVal L z - pieceVal P z = C) ∧
        (∀ z ∈ (H 1).placed, z ∈ R.placed →
          let s := z - R.off - vP1 u
          s ∈ oddTile v ∧ s + vP1 u ∈ oddTile v ∧
          s ∈ placedSites (vRevStringAt (vWordOf v false).reverse 0) ∧
          s + vP2 v ∈ (f v).aOdd.dom ∧
          (s + vP2 v ∈ oddTile v → s + vP2 v + vP1 u ∈ oddTile v →
            (pieceVal L z - pieceVal P z = C ↔
              centeredQuarterTurnCorrection (vP2 v) =
                K - d + dotS (aP2 v) (vP1 u + R.off)))) := by
  let u := v ++ [Digit.one]
  let R := physicalEntryTwo f v
  obtain ⟨he2, he4, heL, heP, hcR, hcQ, C, K, bQ, bH, d,
    hK, hQ, hH, hC, _, _, _, href⟩ :=
      LOppAltZeroEntryTwoIncrement.normalized_phase_increments D hS hA hB hAnc hlS f v hv hg
  have hnormal := actual_entry_two_normal_form D hS hA hB f v hv hg
  obtain ⟨_, _, hinc⟩ := common_left_increment D hS hA hB hAnc hlS f v hv hg hp
  refine ⟨he2, he4, heL, heP, hcR, hcQ, C, K, bQ, bH, d, hK, hQ, hH, hC, ?_⟩
  intro z hzH hzR
  let s := z - R.off - vP1 u
  have hn := hnormal.2.2.2 z hzH hzR
  simp only [hp, Bool.false_eq_true, if_false] at hn
  have hstr := LOppAltZeroLeftAnchor.actual_left_string v s hn.1 hn.2.1
  have href' := href z hzH hzR hp
  refine ⟨hn.1, hn.2.1, hstr, href'.2.1, ?_⟩
  intro hr hrA
  have hs := hinc s hn.1 hn.2.1 hr hrA
  constructor
  · intro hcmp
    have hscalar := href'.2.2.1 hcmp
    linarith only [hscalar, hs.2.2.2.2.2.2]
  · intro hscalar
    apply href'.2.2.2
    linarith only [hscalar, hs.2.2.2.2.2.2]

end FLatticePaper.Tiles.LOppAltZeroEntryTwoReflectedLeft
