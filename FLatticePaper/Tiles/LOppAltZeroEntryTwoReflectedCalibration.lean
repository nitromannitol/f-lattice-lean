import FLatticePaper.Tiles.LOppAltZeroEntryTwoReflectedAnchor
import FLatticePaper.Tiles.LOppAltZeroEntryTwoReflectedCycle

/-! # Reflected entry-two calibration readings

The actual even-row corner increment and the common odd first-period
trace are expressed in the physical contact frame.
-/

namespace FLatticePaper.Tiles.LOppAltZeroEntryTwoReflectedCalibration

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly LCorrecProps CorrectedCellsBands CorrectedHeadHeights SiteStrings
open LOppAltZeroEntryTwoContact LOppAltZeroEntryTwoUnshifted
open LOppAltZeroEntryTwoReflectedLeft LOppAltZeroEntryTwoReflectedAnchor
open MixedCompatEdges

set_option maxHeartbeats 400000 in
/-- The two consecutive upper corners of the actual even row differ by
its even-register numerator and the row's physical affine increment. -/
theorem calibration_even_row_increment (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = false) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    let contact := localContact f v + P.off
    let zstar := contact + ((1 : ℤ), (0 : ℤ))
    pieceVal Q zstar - pieceVal Q contact =
      3 * (parentsAt v).odd.num + 2 * (parentsAt v).even.num := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let Q := LOppAltZeroStemHeadFrame.physicalRow f v
  let contact := localContact f v + P.off
  let zstar := contact + ((1 : ℤ), (0 : ℤ))
  let X := vQ1 u
  let Y := vQ2 u
  let e : Site := (1, -1)
  let q := fracEven v
  have hvlen : v.length < w.length := by simp [u, w]
  have hres := (WeakStepAssembly.slice_respects D f v (hg v hvlen).1).2
  obtain ⟨α, β, hnorm, hcorners⟩ := TileTranslationStd.stdCorners_even v (f v).tEven hres
  obtain ⟨β₀, hzero⟩ := (TileHalfTurnInput.slopes_below D hS hA f w.length hg v hvlen).2.1
  have hα : α = 0 := (JointRot.firstTileNormal_unique (f v).tEven α 0 β β₀ hnorm hzero).1
  subst α
  have hX : X = texV1Even q := (LOppAltZeroUnshiftedHead.exit_even_axes v).1
  have hY : Y = texV2 q := (LOppAltZeroUnshiftedHead.exit_even_axes v).2
  change TileTranslation.StdCornerValues (f v).tEven 0 β (texV1Even q) (texV2 q)
    (offsetA q.num q.den true) at hcorners
  rw [← hX, ← hY] at hcorners
  have hD := hcorners.2.2.2.2.2.2.1.2
  have hD1 := hcorners.2.2.2.2.2.2.2.2
  change normed (f v).tEven 0 β (X + Y + e) =
    -JointFamily.h0 Y + (offsetA q.num q.den true).1 - (offsetA q.num q.den true).2 at hD
  change normed (f v).tEven 0 β (X + Y + e - ((1 : ℤ), (0 : ℤ))) =
    -JointFamily.h0 Y - (offsetA q.num q.den true).2 at hD1
  simp only [normed, dotS, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero, offsetA] at hD hD1
  have hraw : (f v).tEven.val (X + Y + e) -
      (f v).tEven.val (X + Y + ((0 : ℤ), (-1 : ℤ))) = q.num := by
    have he : X + Y + e - ((1 : ℤ), (0 : ℤ)) = X + Y + ((0 : ℤ), (-1 : ℤ)) := by
      dsimp [e]; abel
    rw [he] at hD1
    linarith only [hD, hD1]
  have hc := reflected_calibration_coordinates D f v hg hp
  have hcontact := LOppAltZeroEntryTwoReflectedTrace.reflected_contact_coordinates D f v hg hp
  have hQbase : contact - Q.off = X + Y - ((0 : ℤ), (1 : ℤ)) := hcontact.2.1
  have hQcoord : contact - Q.off = X + Y + ((0 : ℤ), (-1 : ℤ)) := by
    rw [hQbase]
    apply Prod.ext <;> simp
    all_goals ring
  have hQstar : zstar - Q.off = X + Y + e := by
    exact hc.2.2.2.2
  have haff : Q.aff = aP2 u := by
    have h := (LOppAltZeroRowOneValues.case_affines D f v).2
    change q0Aff u .q1Plus + CorrectedLQ.affQ w false = aP2 v + aQ2 v at h
    change q0Aff u .q1Plus + CorrectedLQ.affQ w false = aP2 u
    rw [h]
    exact (LOppAltZeroContact.child_transverse_affine v Digit.one (by decide)).symm
  have hdot : dotS Q.aff zstar - dotS Q.aff contact = (aP2 u).1 := by
    rw [haff]
    dsimp [zstar, dotS]
    ring
  have hnum : q.num = 2 * (parentsAt v).odd.num + (parentsAt v).even.num := by
    simp [q, fracEven, Parents.current, Parents.combine]
  have hnum' : (aP2 u).1 = (parentsAt v).odd.num + (parentsAt v).even.num := by
    simp [u, aP2, parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine, offsetA]
  change (f v).tEven.val (zstar - Q.off) + dotS Q.aff zstar -
    ((f v).tEven.val (contact - Q.off) + dotS Q.aff contact) = _
  rw [hQstar, hQcoord]
  linarith only [hraw, hdot, hnum, hnum']

set_option maxHeartbeats 400000 in
/-- The actual anchor and the upper left corner have one odd boundary
intercept, with the given alternate-to-standard string constant. -/
theorem calibration_common_trace (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = false) (d : ℤ)
    (hleft : ∀ y ∈ placedSites (vRevStringAt (vWordOf v false).reverse 0),
      y + altOffsetS v ∈ (f v).aOdd.dom ∧ y ∈ (f v).tOdd.dom ∧
      (f v).aOdd.val (y + altOffsetS v) = (f v).tOdd.val y +
        (if W1Odd v then dotS (aP2 v) y else 0) + d) :
    let u := v ++ [Digit.one]
    let r := vP2 v + ((1 : ℤ), (-1 : ℤ))
    let b := vP2 u + ((1 : ℤ), (0 : ℤ))
    ∃ J : ℤ,
      (f v).aOdd.val r = centeredQuarterTurnCorrection r + J + d ∧
      b ∈ (f v).tOdd.dom ∧
      (f v).tOdd.val b = centeredQuarterTurnCorrection b + J := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let r := vP2 v + ((1 : ℤ), (-1 : ℤ))
  let b := vP2 u + ((1 : ℤ), (0 : ℤ))
  have hvlen : v.length < w.length := by simp [u, w]
  obtain ⟨J, hJ⟩ := LOppAltZeroSecondWordPeriod.odd_side_trace D hS hA f v w.length hg hvlen .vMinus
  have hs := calibration_anchor_odd_support v hv hp
  have hstr := LOppAltZeroLeftAnchor.actual_left_string v r hs.1 hs.2
  have hreg : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hbelow : below f u v = f v := JointRot.below_of_lt f u v (by simp [u])
  have hc := ConnectedAltL.stdCorners_fst' D f (below f u) u v (by rw [hreg]) hbelow (hg v hvlen).1
  rw [hreg] at hc
  change JointRot.StdCorners (below f u v).tOdd (vP1 u) (vP2 u) at hc
  rw [hbelow] at hc
  have hrdom : r ∈ (f v).tOdd.dom := by
    have hdom := (WeakStepAssembly.slice_domains D f v (hg v hvlen).1).1
    rw [hS] at hdom
    change (f v).tOdd.dom = oddTile v at hdom
    rw [hdom]
    exact hs.1
  have hedge : edge (hWordOf v false) (hWordOf (swapW v) true)
      (texV1Odd (fracOdd v)) (texV2 (fracOdd v)) .vMinus b := by
    change ∃ y ∈ F2Word.walk 0 (gH (hWordOf (swapW v) true)),
      texV1Odd (fracOdd v) + texV2 (fracOdd v) + ((1 : ℤ), (-1 : ℤ)) - b =
        mulI y + (texV1Odd (fracOdd v) - ((0 : ℤ), (1 : ℤ)))
    refine ⟨0, CellExtremes.mem_walk_start 0 _, ?_⟩
    rw [LOppAltZeroHeadSupport.head_first_period, LOppAltZeroHeadSupport.head_transverse_period]
    simp only [mulI, Prod.fst_zero, Prod.snd_zero, neg_zero]
    dsimp [b]
    abel
  have hrA : r + texV1Odd (fracOdd v) ∈ oddTile v := by
    simpa only [LOppAltZeroHeadSupport.head_first_period] using hs.2
  have hrtrace := hJ r hrdom (odd_left_edge_of_overlap v r hs.1 hrA)
  have hbtrace := hJ b hc.cY1 hedge
  simp only [edgeHeight, JointFamily.h0] at hrtrace hbtrace
  have hp' : (phase v == 1) = false := hp
  have hshift : altOffsetS v = 0 := by simp [altOffsetS, hp']
  have hleft' := hleft r hstr
  simp only [hshift, add_zero, hp, Bool.false_eq_true, if_false] at hleft'
  exact ⟨J, by linarith only [hrtrace, hleft'.2.2], hc.cY1, by linarith only [hbtrace]⟩

set_option maxHeartbeats 400000 in
/-- The original reflected comparison constant is calibrated at the
actual head and row contact. -/
theorem reflected_same_constant (D : JointData)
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
        centeredQuarterTurnCorrection (vP2 v) =
          K - d + dotS (aP2 v) (vP1 u + R.off) ∧
        (∀ z ∈ (H 1).placed, z ∈ R.placed → pieceVal L z - pieceVal P z = C) := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let H := head D f u true true
  let L := outer f u true true
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let Q := LOppAltZeroStemHeadFrame.physicalRow f v
  let R := physicalEntryTwo f v
  let contact := localContact f v + P.off
  let zstar := contact + ((1 : ℤ), (0 : ℤ))
  let A := vP1 u
  let B := vP2 u
  let Y := vP2 v
  let T := aP2 u
  let S := aP2 v
  let e : Site := (1, -1)
  let e₁ : Site := (1, 0)
  let e₂ : Site := (0, 1)
  let p := (parentsAt v).odd
  let q := (parentsAt v).even
  obtain ⟨he2, he4, heL, heP, hcR, hcQ, C, K, bQ, bH, d,
    hK, hQ, hH, hC, hleft, _, _, href⟩ :=
      LOppAltZeroEntryTwoIncrement.normalized_phase_increments D hS hA hB hAnc hlS f v hv hg
  have hsupport := LOppAltZeroEntryTwoReflectedDeterminant.actual_reflected_translated_support
    D hS hA hB f v hv hp hg
  have hnormal := actual_entry_two_normal_form D hS hA hB f v hv hg
  have hcontact := calibration_actual_contact D hS hA hB hAnc hlS f v hv hg hp
  obtain ⟨J, hanchor, hbdom, hbval⟩ := calibration_common_trace D hS hA f v hv hg hp d hleft
  change K = C + (pieceVal Q contact - pieceVal R contact) + bQ - bH at hK
  change (f v).aOdd.val (Y + e) = centeredQuarterTurnCorrection (Y + e) + J + d at hanchor
  change B + e₁ ∈ (f v).tOdd.dom at hbdom
  change (f v).tOdd.val (B + e₁) = centeredQuarterTurnCorrection (B + e₁) + J at hbval
  have hrow : pieceVal Q zstar - pieceVal Q contact = 3 * p.num + 2 * q.num :=
    calibration_even_row_increment D hS hA f v hg hp
  have hstar : pieceVal (H 1) zstar - pieceVal Q zstar = C + bQ - bH := by
    have h := hC zstar hcontact.2.2.2.1 (Or.inr (Or.inr hcontact.2.2.1))
    have hh := hH zstar hcontact.2.2.1
    have hq := hQ zstar hcontact.2.2.2.1
    change pieceVal L zstar - pieceVal P zstar = C at h
    change pieceVal L zstar = pieceVal (H 1) zstar + bH at hh
    change pieceVal P zstar = pieceVal Q zstar + bQ at hq
    linarith only [h, hh, hq]
  have hpos : contact = R.off + A - e₂ := by
    have h := (LOppAltZeroEntryTwoReflectedTrace.reflected_contact_coordinates D f v hg hp).1
    change contact - R.off = A - e₂ at h
    calc
      contact = (contact - R.off) + R.off := by abel
      _ = R.off + A - e₂ := by rw [h]; abel
  have hHaff : (H 1).aff = T + T := by
    have h₀ := (LOppAltZeroRowOneValues.case_affines D f v).1
    have ht := LOppAltZeroContact.child_transverse_affine v Digit.one (by decide)
    have h₁ := (LOppAltZeroHeadTrace.head_stride D f v Digit.one (by decide) hg).2.1
    change (H 0).aff = aP2 v + aQ2 v at h₀
    change (H 1).aff = (H 0).aff + T at h₁
    rw [h₁, h₀, ← ht]
  have hRaff : R.aff = T + T + S := by
    have h := head_entry_two_affine D f v hg
    change (H 1).aff - R.aff = -S at h
    rw [hHaff] at h
    calc
      R.aff = (T + T) - ((T + T) - R.aff) := by abel
      _ = T + T + S := by rw [h]; abel
  have hanchorVal : pieceVal (H 1) zstar =
      centeredQuarterTurnCorrection (Y + e) + J + d + dotS (T + T) zstar := by
    have hHodo : (H 1).odo = (f v).aOdd :=
      LOppAltZeroHeadTrace.head_odo D f v Digit.one (by decide) 1
    have hHcoord : zstar - (H 1).off = Y + e := hcontact.2.2.2.2.2.1
    change (H 1).odo.val (zstar - (H 1).off) + dotS (H 1).aff zstar = _
    rw [hHodo, hHcoord, hHaff, hanchor]
  have hRval : pieceVal R contact =
      (f v).tOdd.val (A - e₂) + dotS (T + T + S) contact := by
    have hcoord : contact - R.off = A - e₂ := by rw [hpos]; abel
    change (f v).tOdd.val (contact - R.off) + dotS R.aff contact = _
    rw [hRaff, hcoord]
  have hturn := (LOppAltZeroLeftAnchor.exit_one_raw_half_turns D hS hA f v hg).1 (B + e₁) hbdom
  change A + B + e - (B + e₁) ∈ (f v).tOdd.dom ∧
    2 * ((f v).tOdd.val (A + B + e - (B + e₁)) - (f v).tOdd.val (B + e₁)) =
      dotS T (A + B + e) - 2 * dotS T (B + e₁) at hturn
  have hreflect : A + B + e - (B + e₁) = A - e₂ := by
    apply Prod.ext <;> simp [e, e₁, e₂]
    all_goals ring
  rw [hreflect] at hturn
  have hdot : dotS (T + T) zstar - dotS (T + T + S) contact =
      dotS (T + T) e + dotS (T + T + S) e₂ - dotS S (A + R.off) := by
    have hstarpos : zstar = R.off + A + e := hcontact.2.2.2.2.1
    rw [hstarpos, hpos]
    simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    ring
  have hA' : A = ((2 * (p.den + q.den), 2 * (p.num + q.num)) : Site) := by
    apply Prod.ext <;>
      simp [A, u, p, q, vP1, parentsAt_append_singleton, Parents.step,
        Parents.current, Parents.combine, texV1Odd]
  have hB' : B = ((p.num + q.num - (p.den + q.den),
      p.num + q.num + (p.den + q.den)) : Site) := by
    apply Prod.ext <;>
      simp [B, u, p, q, vP2, parentsAt_append_singleton, Parents.step,
        Parents.current, Parents.combine, texV2]
  have hY' : Y = ((p.num - p.den, p.num + p.den) : Site) := rfl
  have hT' : T = ((p.num + q.num, -(p.den + q.den)) : Site) := by
    apply Prod.ext <;>
      simp [T, u, p, q, aP2, parentsAt_append_singleton, Parents.step,
        Parents.current, Parents.combine, offsetA]
  have hS' : S = ((p.num, -p.den) : Site) := rfl
  have hcycle := LOppAltZeroEntryTwoReflectedCycle.contact_correction p.num p.den q.num q.den (0 : Site)
  dsimp only at hcycle
  rw [← hY', ← hA', ← hB', ← hS', ← hT'] at hcycle
  have hzero : centeredQuarterTurnCorrection (0 : Site) = 0 := by
    norm_num [centeredQuarterTurnCorrection, chooseTwo]
  simp only [add_zero, zero_sub, sub_zero, hzero] at hcycle
  change 4 * (centeredQuarterTurnCorrection Y - centeredQuarterTurnCorrection (Y + e) +
    centeredQuarterTurnCorrection (B + e₁) + dotS (T + T) (-e) +
    (3 * p.num + 2 * q.num) + dotS (T + T + S) (-e₂)) +
    2 * dotS T (A - B + e - (e₁ + e₁)) = 0 at hcycle
  have hturn' : 2 * ((f v).tOdd.val (A - e₂) -
      (f v).tOdd.val (B + e₁)) = dotS T (A - B + e - (e₁ + e₁)) := by
    have h := hturn.2
    simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at h ⊢
    nlinarith only [h]
  have hneg₁ : dotS (T + T) (-e) = -dotS (T + T) e := by simp [dotS]; ring
  have hneg₂ : dotS (T + T + S) (-e₂) = -dotS (T + T + S) e₂ := by simp [dotS]; ring
  rw [hneg₁, hneg₂] at hcycle
  have hcal : centeredQuarterTurnCorrection Y = K - d + dotS S (A + R.off) := by
    nlinarith only [hK, hstar, hrow, hanchorVal, hRval, hturn', hbval, hdot, hcycle]
  refine ⟨he2, he4, heL, heP, hcR, hcQ, C, K, bQ, bH, d, hK, hQ, hH, hC, hcal, ?_⟩
  intro z hzH hzR
  let s := z - R.off - A
  have hn := hnormal.2.2.2 z hzH hzR
  simp only [hp, Bool.false_eq_true, if_false, add_zero] at hn
  have hs := hsupport.2.2.2 z hzH hzR
  obtain ⟨d', J', hinc⟩ := common_left_increment D hS hA hB hAnc hlS f v hv hg hp
  have hi := hinc s hn.1 hn.2.1 hs.1 hs.2
  have hf := href z hzH hzR hp
  apply hf.2.2.2
  change (f v).aOdd.val (s + Y) - (f v).aOdd.val s - dotS S s =
    K - d + dotS S (A + R.off)
  have hincVal : (f v).aOdd.val (s + Y) - (f v).aOdd.val s - dotS S s =
      centeredQuarterTurnCorrection Y := hi.2.2.2.2.2.2
  linarith only [hincVal, hcal]

end FLatticePaper.Tiles.LOppAltZeroEntryTwoReflectedCalibration
