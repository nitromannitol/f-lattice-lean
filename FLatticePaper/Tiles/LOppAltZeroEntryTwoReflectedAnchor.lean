import FLatticePaper.Tiles.LOppAltZeroEntryTwoReflectedDeterminant

/-! # The reflected entry-two calibration anchor

The point one step from the register contact lies on the same ordinary
odd first-period trace as the reflected overlap.
-/

namespace FLatticePaper.Tiles.LOppAltZeroEntryTwoReflectedAnchor

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly LCorrecProps CorrectedCellsBands CorrectedHeadHeights SiteStrings
open LOppAltZeroOddBandProjection LOppAltZeroEntryTwoUnshifted LOppAltZeroEntryTwoContact
open LOppAltZeroEntryTwoReflectedLeft

set_option maxHeartbeats 400000 in
/-- The old odd transverse period plus the even unit step and its first
period translate satisfy the ordinary odd band tests. -/
theorem calibration_anchor_bands (n d k l : ℤ)
    (hn : 0 < n) (hnd : n < d) (hk : 0 < k) (hkl : k < l)
    (hdet : n * l - k * d = -1) :
    let N := n + k
    let M := d + l
    let A : Site := (2 * M, 2 * N)
    let B : Site := (N - M, N + M)
    let r : Site := (n - d + 1, n + d - 1)
    Band A B 0 0 r ∧ Band A B 0 0 (r + A) := by
  let N := n + k
  let M := d + l
  let A : Site := (2 * M, 2 * N)
  let B : Site := (N - M, N + M)
  let Y : Site := (n - d, n + d)
  let V : Site := (k - l, k + l)
  let e : Site := (1, -1)
  let r : Site := Y + e
  have hN : 0 < N := by dsimp [N]; omega
  have hNM : N < M := by dsimp [N, M]; omega
  have h1 := mul_nonneg (show 0 ≤ M - N by omega) (show 0 ≤ n + d by omega)
  have h2 := mul_nonneg (show 0 ≤ N by omega) (show 0 ≤ n + d - 2 by omega)
  have h3 := mul_nonneg (show 0 ≤ N by omega) (show 0 ≤ d - n by omega)
  have h4 := mul_nonneg (show 0 ≤ M by omega) (show 0 ≤ n + d - 1 by omega)
  have h5 := mul_nonneg (show 0 ≤ N by omega) (show 0 ≤ d - n + 1 by omega)
  have h6 := mul_nonneg (show 0 ≤ M by omega) (show 0 ≤ k + l by omega)
  have h7 := mul_nonneg (show 0 ≤ N by omega) (show 0 ≤ l - k by omega)
  have h8 := mul_nonneg (show 0 ≤ M by omega) (show 0 ≤ M + N by omega)
  have h9 := mul_nonneg (show 0 ≤ N by omega) (show 0 ≤ M - N by omega)
  have hY1 : 4 * N ≤ CorrectedCellsBands.cross A Y := by
    dsimp [A, Y, CorrectedCellsBands.cross]
    nlinarith only [h1, h2, h3]
  have hY2 : 2 * M - 2 * N ≤ CorrectedCellsBands.cross A Y := by
    dsimp [A, Y, CorrectedCellsBands.cross]
    nlinarith only [h4, h5]
  have hV : 0 ≤ CorrectedCellsBands.cross A V := by
    dsimp [A, V, CorrectedCellsBands.cross]
    nlinarith only [h6, h7]
  have harea : 0 ≤ CorrectedCellsBands.cross A B := by
    dsimp [A, B, CorrectedCellsBands.cross]
    nlinarith only [h8, h9]
  have hpar : oddSite r = false := by
    simp only [oddSite, decide_eq_false_iff_not, r, Y, e, Prod.fst_add, Prod.snd_add]
    omega
  have hcross : CorrectedCellsBands.cross r B = 2 * N - 2 := by
    dsimp [r, Y, e, B, N, M, CorrectedCellsBands.cross]
    nlinarith only [hdet]
  have hlo : 0 ≤ CorrectedCellsBands.cross A (r + probe A false) := by
    by_cases hp : 3 * (2 * N) ≤ 2 * M
    · simp only [probe, Bool.false_eq_true, if_false, A, hp, if_true]
      dsimp [r, e, CorrectedCellsBands.cross] at ⊢
      dsimp [A, Y, CorrectedCellsBands.cross] at hY1
      nlinarith only [hY1]
    · simp only [probe, Bool.false_eq_true, if_false, A, hp]
      dsimp [r, e, CorrectedCellsBands.cross] at ⊢
      dsimp [A, Y, CorrectedCellsBands.cross] at hY2
      nlinarith only [hY2]
  have hhi : CorrectedCellsBands.cross A (r - B - e - probe A false) ≤ 0 := by
    by_cases hp : 3 * (2 * N) ≤ 2 * M
    · simp only [probe, Bool.false_eq_true, if_false, A, hp, if_true]
      dsimp [r, Y, e, B, V, A, N, M, CorrectedCellsBands.cross] at hV ⊢
      dsimp only [N, M] at hNM
      nlinarith only [hV, hNM]
    · simp only [probe, Bool.false_eq_true, if_false, A, hp]
      dsimp [r, Y, e, B, V, A, N, M, CorrectedCellsBands.cross] at hV ⊢
      dsimp only [N] at hN
      nlinarith only [hV, hN]
  have hl : (allowances A B false).1 ≤ CorrectedCellsBands.cross A r := by
    have he : CorrectedCellsBands.cross A (r + probe A false) =
        CorrectedCellsBands.cross A r + CorrectedCellsBands.cross A (probe A false) := by
      simp [CorrectedCellsBands.cross]; ring
    dsimp [allowances]
    linarith only [hlo, he]
  have hu : CorrectedCellsBands.cross A r ≤ (allowances A B false).2.1 := by
    have he : CorrectedCellsBands.cross A (r - B - e - probe A false) =
        CorrectedCellsBands.cross A r - CorrectedCellsBands.cross A (B + e + probe A false) := by
      simp [CorrectedCellsBands.cross]; ring
    dsimp [allowances, e]
    linarith only [hhi, he]
  have hcost := transverse_upper_first_cost A N M false
  have hlcost := transverse_allowance_eq A N M false
  simp only [transverseCost, Bool.false_eq_true, if_false] at hcost hlcost
  simp only [sub_zero] at hcost
  change (allowances A B false).2.2.2 - CorrectedCellsBands.cross A B = 2 * N at hcost
  change (allowances A B false).2.2.1 = 0 at hlcost
  have hband : Band A B 0 0 r := by
    simp only [Band, Nat.cast_zero, zero_mul, add_zero, hpar]
    refine ⟨hl, hu, ?_, ?_⟩ <;> linarith only [hcross, hN, harea, hcost, hlcost]
  have heven : EvenSite A := by dsimp [A, EvenSite]; omega
  have hupper : CorrectedCellsBands.cross r B ≤
      (allowances A B (oddSite r)).2.2.2 - CorrectedCellsBands.cross A B := by
    rw [hpar, hcost, hcross]
    omega
  exact ⟨hband, (LOppAltZeroFirstPeriodBands.band_add_first_iff A B r heven harea hband).2 hupper⟩

set_option maxHeartbeats 400000 in
/-- The reflected calibration anchor and its odd first-period translate
belong to the actual preceding standard odd tile. -/
theorem calibration_anchor_odd_support (v : Word) (hv : ¬ IsBase v)
    (hp : W1Odd v = false) :
    let u := v ++ [Digit.one]
    let r := vP2 v + ((1 : ℤ), (-1 : ℤ))
    r ∈ oddTile v ∧ r + vP1 u ∈ oddTile v := by
  let u := v ++ [Digit.one]
  let p := (parentsAt v).odd
  let q := (parentsAt v).even
  let r := vP2 v + ((1 : ℤ), (-1 : ℤ))
  have hproper : 0 < p.num ∧ p.num < p.den ∧ 0 < q.num ∧ q.num < q.den :=
    SiteScope.proper_of_not_base v hv
  have hdet : p.num * q.den - q.num * p.den = -1 := by
    have h := AltParentSharedSites.phase_at v
    simp [hp, Fraction.det] at h
    dsimp [p, q]
    nlinarith only [h]
  have hb := calibration_anchor_bands p.num p.den q.num q.den
    hproper.1 hproper.2.1 hproper.2.2.1 hproper.2.2.2 hdet
  have hY : vP2 v = ((p.num - p.den, p.num + p.den) : Site) := rfl
  have hA : vP1 u = ((2 * (p.den + q.den), 2 * (p.num + q.num)) : Site) := by
    apply Prod.ext <;>
      simp [u, p, q, vP1, parentsAt_append_singleton, Parents.step,
        Parents.current, Parents.combine, texV1Odd]
  have hB : vP2 u = ((p.num + q.num - (p.den + q.den),
      p.num + q.num + (p.den + q.den)) : Site) := by
    apply Prod.ext <;>
      simp [u, p, q, vP2, parentsAt_append_singleton, Parents.step,
        Parents.current, Parents.combine, texV2]
  have hodd (x : Site) : x ∈ oddTile v ↔ Band (vP1 u) (vP2 u) 0 0 x := by
    rw [CorrectedCellsBands.odd_band]
    change Band (texV1Odd (fracOdd v)) (texV2 (fracOdd v)) 0 0 x ↔ Band (vP1 u) (vP2 u) 0 0 x
    rw [LOppAltZeroHeadSupport.head_first_period, LOppAltZeroHeadSupport.head_transverse_period]
  constructor
  · apply (hodd r).2
    simpa [hY, hA, hB, r, sub_eq_add_neg] using hb.1
  · apply (hodd (r + vP1 u)).2
    simpa [hY, hA, hB, r, sub_eq_add_neg] using hb.2

set_option maxHeartbeats 400000 in
/-- At the reflected calibration anchor the actual alternate odd reading
and its standard trace use the same left-string intercept. -/
theorem calibration_anchor_left_reading (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = false) :
    let u := v ++ [Digit.one]
    let r := vP2 v + ((1 : ℤ), (-1 : ℤ))
    ∃ d J : ℤ,
      r ∈ oddTile v ∧ r + vP1 u ∈ oddTile v ∧
      r ∈ placedSites (vRevStringAt (vWordOf v false).reverse 0) ∧
      r ∈ (f v).aOdd.dom ∧
      (f v).aOdd.val r = centeredQuarterTurnCorrection r + J + d ∧
      ∀ s ∈ oddTile v, s + vP1 u ∈ oddTile v →
        s ∈ placedSites (vRevStringAt (vWordOf v false).reverse 0) ∧
        s ∈ (f v).aOdd.dom ∧
        (f v).aOdd.val s = centeredQuarterTurnCorrection s + J + d := by
  let u := v ++ [Digit.one]
  let r := vP2 v + ((1 : ℤ), (-1 : ℤ))
  have hvlen : v.length < (u ++ [Digit.three]).length := by simp [u]
  have hs := calibration_anchor_odd_support v hv hp
  obtain ⟨d, hd⟩ := AltStdLeft.alt_std_left D hS hA hB hAnc hlS f _ hg v hvlen hv
  obtain ⟨J, hJ⟩ := odd_first_overlap_trace D hS hA f v hg
  have hp' : (phase v == 1) = false := hp
  have hshift : altOffsetS v = 0 := by simp [altOffsetS, hp']
  have hread (s : Site) (hs : s ∈ oddTile v) (hsA : s + vP1 u ∈ oddTile v) :
      s ∈ placedSites (vRevStringAt (vWordOf v false).reverse 0) ∧
      s ∈ (f v).aOdd.dom ∧
      (f v).aOdd.val s = centeredQuarterTurnCorrection s + J + d := by
    have ht := hJ s hs hsA
    have ha := hd s ht.1
    simp only [hshift, add_zero, hp, Bool.false_eq_true, if_false] at ha
    exact ⟨ht.1, ha.1, by linarith only [ha.2.2, ht.2.2]⟩
  have hr := hread r hs.1 hs.2
  exact ⟨d, J, hs.1, hs.2, hr.1, hr.2.1, hr.2.2, hread⟩

set_option maxHeartbeats 400000 in
/-- The calibration anchor is an actual common point of the first head
and the selected standard even row. -/
theorem calibration_actual_contact (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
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
    contact ∈ R.placed ∧ contact ∈ Q.placed ∧ zstar ∈ H.placed ∧ zstar ∈ Q.placed ∧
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
  have hc := reflected_calibration_coordinates D f v hg hp
  obtain ⟨d, J, hr, hrA, hstr, hdom, hval, hread⟩ :=
    calibration_anchor_left_reading D hS hA hB hAnc hlS f v hv hg hp
  have hvlen : v.length < w.length := by simp [u, w]
  have hreg : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hbelow : below f u v = f v := JointRot.below_of_lt f u v (by simp [u])
  have he := ConnectedAltL.stdCorners_snd' D f (below f u) u v (by rw [hreg]) hbelow (hg v hvlen).1
  rw [hreg] at he
  change JointRot.StdCorners (below f u v).tEven (vQ1 u) (vQ2 u) at he
  rw [hbelow] at he
  have hzH : zstar ∈ H.placed := by
    have hodo : H.odo = (f v).aOdd :=
      LOppAltZeroHeadTrace.head_odo D f v Digit.one (by decide) 1
    have hcoord : zstar - H.off = vP2 v + ((1 : ℤ), (-1 : ℤ)) := hc.2.2.2.1
    rw [JointRot.mem_placed]
    rw [hodo, hcoord]
    exact hdom
  have hzQ : zstar ∈ Q.placed := by
    have hcoord : zstar - Q.off = vQ1 u + vQ2 u + ((1 : ℤ), (-1 : ℤ)) := hc.2.2.2.2
    rw [JointRot.mem_placed]
    change zstar - Q.off ∈ (f v).tEven.dom
    rw [hcoord]
    exact he.cD
  exact ⟨hc.1, hc.2.1, hzH, hzQ, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩

end FLatticePaper.Tiles.LOppAltZeroEntryTwoReflectedAnchor
