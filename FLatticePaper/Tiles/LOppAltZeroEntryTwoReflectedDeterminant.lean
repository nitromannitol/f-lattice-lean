import FLatticePaper.Tiles.LOppAltZeroEntryTwoReflectedLeft

/-! # Reflected first-period determinant transfer

The tight transverse interval and the alternate band's longitudinal tests
transfer to the two ordinary first-period bands.
-/

namespace FLatticePaper.Tiles.LOppAltZeroEntryTwoReflectedDeterminant

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly LCorrecProps CorrectedCellsBands CorrectedHeadHeights SiteStrings
open LOppAltZeroOddBandProjection LOppAltZeroEntryTwoUnshifted LOppAltZeroEntryTwoContact

/-- The determinant-one relation projects the alternate horizontal test
onto the doubled odd first axis. -/
theorem horizontal_projection (N M K L : ℤ) (t : Site) (hdet : M * K - N * L = -1) :
    L * CorrectedCellsBands.cross ((2 * M, 2 * N) : Site) t =
      2 * M * CorrectedCellsBands.cross ((L, K) : Site) t - 2 * t.1 := by
  have h := congrArg (fun a : ℤ => 2 * a * t.1) hdet
  simp only [CorrectedCellsBands.cross] at ⊢
  nlinarith only [h]

/-- The lower horizontal test transfers when the site's first coordinate
is nonpositive. -/
theorem projected_lower_of_nonpos (N M K L : ℤ) (t : Site)
    (hM : 0 ≤ M) (hL : 0 < L) (hdet : M * K - N * L = -1)
    (hW : 0 ≤ CorrectedCellsBands.cross ((L, K) : Site) t) (ht : t.1 ≤ 0) :
    0 ≤ CorrectedCellsBands.cross ((2 * M, 2 * N) : Site) t := by
  have hid := horizontal_projection N M K L t hdet
  have hprod := mul_nonneg (show 0 ≤ 2 * M by omega) hW
  by_contra h
  have hneg := mul_neg_of_pos_of_neg hL (show CorrectedCellsBands.cross ((2 * M, 2 * N) : Site) t < 0 by omega)
  nlinarith only [hid, hprod, hneg, ht]

/-- The upper horizontal test transfers when the site's first coordinate
is nonnegative. -/
theorem projected_upper_of_nonneg (N M K L : ℤ) (t : Site)
    (hM : 0 ≤ M) (hL : 0 < L) (hdet : M * K - N * L = -1)
    (hW : CorrectedCellsBands.cross ((L, K) : Site) t ≤ 0) (ht : 0 ≤ t.1) :
    CorrectedCellsBands.cross ((2 * M, 2 * N) : Site) t ≤ 0 := by
  have hid := horizontal_projection N M K L t hdet
  have hprod := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * M by omega) hW
  by_contra h
  have hpos := mul_pos hL (show 0 < CorrectedCellsBands.cross ((2 * M, 2 * N) : Site) t by omega)
  nlinarith only [hid, hprod, hpos, ht]

/-- A point to the right of the origin and above the alternate horizontal
test has positive second coordinate. -/
theorem lower_positive_second (K L x y : ℤ) (hK : 0 < K) (hL : 0 < L)
    (hx : 1 ≤ x) (hW : 0 ≤ L * y - K * x) : 1 ≤ y := by
  by_contra h
  have h1 := mul_nonneg (show 0 ≤ L by omega) (show 0 ≤ -y by omega)
  have h2 := mul_nonneg (show 0 ≤ K by omega) (show 0 ≤ x - 1 by omega)
  nlinarith only [hW, h1, h2, hK]

/-- A point to the left of the origin and below the alternate horizontal
test has negative second coordinate. -/
theorem upper_negative_second (K L x y : ℤ) (hK : 0 < K) (hL : 0 < L)
    (hx : x ≤ -1) (hW : L * y - K * x ≤ 0) : y ≤ -1 := by
  by_contra h
  have h1 := mul_nonneg (show 0 ≤ L by omega) (show 0 ≤ y by omega)
  have h2 := mul_nonneg (show 0 ≤ K by omega) (show 0 ≤ -x - 1 by omega)
  nlinarith only [hW, h1, h2, hK]

/-- The odd-probe lower and upper tests force the first coordinate to
have the sign needed by the projection. -/
theorem odd_probe_signs (N M K L ℓ : ℤ) (a b : Site)
    (hN : 0 < N) (hNM : N < M) (hK : 0 < K) (hL : 0 < L)
    (hcost : N - M < ℓ)
    (haW : 0 ≤ L * a.2 - K * a.1)
    (haB : (N + M) * a.1 + (M - N) * a.2 ≤ N + M - ℓ - 2)
    (hbW : L * b.2 - K * b.1 ≤ 0)
    (hbB : ℓ - (N + M) ≤ (N + M) * b.1 + (M - N) * b.2) :
    a.1 ≤ 0 ∧ 0 ≤ b.1 := by
  constructor
  · by_contra h
    have hx : 1 ≤ a.1 := by omega
    have hy := lower_positive_second K L a.1 a.2 hK hL hx haW
    have h1 := mul_nonneg (show 0 ≤ N + M by omega) (show 0 ≤ a.1 - 1 by omega)
    have h2 := mul_nonneg (show 0 ≤ M - N by omega) (show 0 ≤ a.2 - 1 by omega)
    nlinarith only [h1, h2, haB, hcost]
  · by_contra h
    have hx : b.1 ≤ -1 := by omega
    have hy := upper_negative_second K L b.1 b.2 hK hL hx hbW
    have h1 := mul_nonneg (show 0 ≤ N + M by omega) (show 0 ≤ -b.1 - 1 by omega)
    have h2 := mul_nonneg (show 0 ≤ M - N by omega) (show 0 ≤ -b.2 - 1 by omega)
    nlinarith only [h1, h2, hbB, hcost, hNM]

/-- With the positive even probe, the only sites not covered by the
direct projection have first coordinate `1` or `-1`. -/
theorem even_positive_probe_bounds (N M K L : ℤ) (a b : Site)
    (hN : 0 < N) (hNM : N < M) (hK : 0 < K) (hL : 0 < L)
    (haW : 0 ≤ L * a.2 - K * a.1)
    (haB : (N + M) * a.1 + (M - N) * a.2 ≤ 2 * (N + M) - 2)
    (hbW : L * b.2 - K * b.1 ≤ 0)
    (hbB : -2 * (N + M) ≤ (N + M) * b.1 + (M - N) * b.2) :
    a.1 ≤ 1 ∧ -1 ≤ b.1 ∧
      (a.1 = 1 → 0 ≤ 2 * M * a.2 - 2 * N * a.1) ∧
      (b.1 = -1 → 2 * M * b.2 - 2 * N * b.1 ≤ 0) := by
  have ha : a.1 ≤ 1 := by
    by_contra h
    have hx : 2 ≤ a.1 := by omega
    have hy := lower_positive_second K L a.1 a.2 hK hL (by omega) haW
    have h1 := mul_nonneg (show 0 ≤ N + M by omega) (show 0 ≤ a.1 - 2 by omega)
    have h2 := mul_nonneg (show 0 ≤ M - N by omega) (show 0 ≤ a.2 - 1 by omega)
    nlinarith only [h1, h2, haB, hNM]
  have hb : -1 ≤ b.1 := by
    by_contra h
    have hx : b.1 ≤ -2 := by omega
    have hy := upper_negative_second K L b.1 b.2 hK hL (by omega) hbW
    have h1 := mul_nonneg (show 0 ≤ N + M by omega) (show 0 ≤ -b.1 - 2 by omega)
    have h2 := mul_nonneg (show 0 ≤ M - N by omega) (show 0 ≤ -b.2 - 1 by omega)
    nlinarith only [h1, h2, hbB, hNM]
  refine ⟨ha, hb, ?_, ?_⟩
  · intro hx
    have hy := lower_positive_second K L a.1 a.2 hK hL (by omega) haW
    have h := mul_nonneg (show 0 ≤ M by omega) (show 0 ≤ a.2 - 1 by omega)
    rw [hx]
    nlinarith only [h, hNM]
  · intro hx
    have hy := upper_negative_second K L b.1 b.2 hK hL (by omega) hbW
    have h := mul_nonneg (show 0 ≤ M by omega) (show 0 ≤ -b.2 - 1 by omega)
    rw [hx]
    nlinarith only [h, hNM]

/-- The negative even probe gives strict first-coordinate signs. -/
theorem even_negative_probe_signs (N M K L : ℤ) (a b : Site)
    (hN : 0 < N) (hNM : N < M) (hK : 0 < K) (hL : 0 < L)
    (haW : 0 ≤ L * a.2 - K * a.1)
    (haB : (N + M) * a.1 + (M - N) * a.2 ≤ -2 * M - 2)
    (hbW : L * b.2 - K * b.1 ≤ 0)
    (hbB : 2 * M ≤ (N + M) * b.1 + (M - N) * b.2) :
    a.1 < 0 ∧ 0 < b.1 := by
  constructor
  · by_contra h
    have hx : 0 ≤ a.1 := by omega
    have hy : 0 ≤ a.2 := by
      by_contra hy
      have h1 := mul_nonneg (show 0 ≤ L by omega) (show 0 ≤ -a.2 - 1 by omega)
      have h2 := mul_nonneg (show 0 ≤ K by omega) hx
      nlinarith only [haW, h1, h2, hL]
    have h1 := mul_nonneg (show 0 ≤ N + M by omega) hx
    have h2 := mul_nonneg (show 0 ≤ M - N by omega) hy
    nlinarith only [h1, h2, haB, hNM, hN]
  · by_contra h
    have hx : b.1 ≤ 0 := by omega
    have hy : b.2 ≤ 0 := by
      by_contra hy
      have h1 := mul_nonneg (show 0 ≤ L by omega) (show 0 ≤ b.2 - 1 by omega)
      have h2 := mul_nonneg (show 0 ≤ K by omega) (show 0 ≤ -b.1 by omega)
      nlinarith only [hbW, h1, h2, hL]
    have h1 := mul_nonneg (show 0 ≤ N + M by omega) (show 0 ≤ -b.1 by omega)
    have h2 := mul_nonneg (show 0 ≤ M - N by omega) (show 0 ≤ -b.2 by omega)
    nlinarith only [h1, h2, hbB, hNM, hN]

set_option maxHeartbeats 400000 in
/-- The alternate band's two horizontal tests transfer to the odd first
axis under the shared tight transverse interval. -/
theorem tight_horizontal_transfer (N M K L : ℤ) (r : Site)
    (hN : 0 < N) (hNM : N < M) (hK : 0 < K) (hL : 0 < L)
    (hM : 5 ≤ M) (hL7 : 7 ≤ L) (hdet : M * K - N * L = -1)
    (hAlt : Band ((L, K) : Site) (N - M, N + M) 0 0 r)
    (htight : transverseCost N M (oddSite r) ≤
        CorrectedCellsBands.cross r ((N - M, N + M) : Site) ∧
      CorrectedCellsBands.cross r ((N - M, N + M) : Site) ≤
        2 * N - transverseCost N M (oddSite r) - 2) :
    let A : Site := (2 * M, 2 * N)
    let B : Site := (N - M, N + M)
    (allowances A B (oddSite r)).1 ≤ CorrectedCellsBands.cross A r ∧
      CorrectedCellsBands.cross A r ≤ (allowances A B (oddSite r)).2.1 := by
  let A : Site := (2 * M, 2 * N)
  let W : Site := (L, K)
  let B : Site := (N - M, N + M)
  let o := oddSite r
  let p := probe W o
  let a := r + p
  let b := r - B - ((1, -1) : Site) - p
  change transverseCost N M o ≤ CorrectedCellsBands.cross r B ∧
    CorrectedCellsBands.cross r B ≤ 2 * N - transverseCost N M o - 2 at htight
  have hdet' : L * N - K * M = 1 := by nlinarith only [hdet]
  have hprobe : probe A o = p := by
    dsimp [A, W, p]
    exact longitudinal_probe_eq N M K L o (farey_third_probe N M K L hM hL7 (Or.inl hdet'))
  have hcost : N - M < transverseCost N M o := by
    cases o <;> simp [transverseCost] <;> (try split_ifs) <;> omega
  have haW : 0 ≤ CorrectedCellsBands.cross W a := by
    have h := hAlt.1
    change (allowances W B o).1 ≤ CorrectedCellsBands.cross W r at h
    dsimp [allowances] at h
    change -CorrectedCellsBands.cross W p ≤ CorrectedCellsBands.cross W r at h
    have he : CorrectedCellsBands.cross W a =
        CorrectedCellsBands.cross W r + CorrectedCellsBands.cross W p := by
      simp [a, CorrectedCellsBands.cross]; ring
    rw [he]
    linarith only [h]
  have hbW : CorrectedCellsBands.cross W b ≤ 0 := by
    have h := hAlt.2.1
    simp only [Nat.cast_zero, zero_mul, add_zero] at h
    change CorrectedCellsBands.cross W r ≤ (allowances W B o).2.1 at h
    dsimp [allowances] at h
    change CorrectedCellsBands.cross W r ≤
      CorrectedCellsBands.cross W (B + ((1, -1) : Site) + p) at h
    have he : CorrectedCellsBands.cross W b = CorrectedCellsBands.cross W r -
        CorrectedCellsBands.cross W (B + ((1, -1) : Site) + p) := by
      simp [b, CorrectedCellsBands.cross]; ring
    rw [he]
    linarith only [h]
  have haB : CorrectedCellsBands.cross a B = CorrectedCellsBands.cross r B +
      CorrectedCellsBands.cross p B := by
    simp [a, CorrectedCellsBands.cross]; ring
  have hbB : CorrectedCellsBands.cross b B = CorrectedCellsBands.cross r B -
      CorrectedCellsBands.cross ((1, -1) : Site) B - CorrectedCellsBands.cross p B := by
    simp [b, CorrectedCellsBands.cross]; ring
  change 0 ≤ L * a.2 - K * a.1 at haW
  change L * b.2 - K * b.1 ≤ 0 at hbW
  simp only [B, CorrectedCellsBands.cross] at htight
  have ha : 0 ≤ CorrectedCellsBands.cross A a := by
    cases ho : o
    · by_cases hp3 : 3 * N ≤ M
      · have hp : p = ((1, 1) : Site) := by
          dsimp [p, W]
          simp [probe, ho, (farey_third_probe N M K L hM hL7 (Or.inl hdet')).mp hp3]
        rw [hp] at haB hbB
        simp only [B, CorrectedCellsBands.cross] at haB hbB
        have hal : (N + M) * a.1 + (M - N) * a.2 ≤ 2 * (N + M) - 2 := by
          have ht := htight.2
          simp only [ho, transverseCost, Bool.false_eq_true, if_false] at ht
          nlinarith only [haB, ht]
        have hbl : -2 * (N + M) ≤ (N + M) * b.1 + (M - N) * b.2 := by
          have ht := htight.1
          simp only [ho, transverseCost, Bool.false_eq_true, if_false] at ht
          nlinarith only [hbB, ht]
        have hs := even_positive_probe_bounds N M K L a b hN hNM hK hL haW hal hbW hbl
        by_cases hx : a.1 ≤ 0
        · exact projected_lower_of_nonpos N M K L a (by omega) hL hdet haW hx
        · have hx1 : a.1 = 1 := by omega
          exact hs.2.2.1 hx1
      · have hp : p = ((-2, 0) : Site) := by
          have hnot : ¬ 3 * K ≤ L := fun h => hp3 ((farey_third_probe N M K L hM hL7 (Or.inl hdet')).mpr h)
          dsimp [p, W]
          simp [probe, ho, hnot]
        rw [hp] at haB hbB
        simp only [B, CorrectedCellsBands.cross] at haB hbB
        have hal : (N + M) * a.1 + (M - N) * a.2 ≤ -2 * M - 2 := by
          have ht := htight.2
          simp only [ho, transverseCost, Bool.false_eq_true, if_false] at ht
          nlinarith only [haB, ht]
        have hbl : 2 * M ≤ (N + M) * b.1 + (M - N) * b.2 := by
          have ht := htight.1
          simp only [ho, transverseCost, Bool.false_eq_true, if_false] at ht
          nlinarith only [hbB, ht]
        have hs := even_negative_probe_signs N M K L a b hN hNM hK hL haW hal hbW hbl
        exact projected_lower_of_nonpos N M K L a (by omega) hL hdet haW (by omega)
    · have hp : p = ((0, 1) : Site) := by simp [p, W, probe, ho]
      rw [hp] at haB hbB
      simp only [B, CorrectedCellsBands.cross] at haB hbB
      have hal : (N + M) * a.1 + (M - N) * a.2 ≤ N + M - transverseCost N M o - 2 := by
        have ht := htight.2
        nlinarith only [haB, ht]
      have hbl : transverseCost N M o - (N + M) ≤ (N + M) * b.1 + (M - N) * b.2 := by
        have ht := htight.1
        nlinarith only [hbB, ht]
      have hs := odd_probe_signs N M K L (transverseCost N M o) a b hN hNM hK hL hcost haW hal hbW hbl
      exact projected_lower_of_nonpos N M K L a (by omega) hL hdet haW hs.1
  have hb : CorrectedCellsBands.cross A b ≤ 0 := by
    cases ho : o
    · by_cases hp3 : 3 * N ≤ M
      · have hp : p = ((1, 1) : Site) := by
          dsimp [p, W]
          simp [probe, ho, (farey_third_probe N M K L hM hL7 (Or.inl hdet')).mp hp3]
        rw [hp] at haB hbB
        simp only [B, CorrectedCellsBands.cross] at haB hbB
        have hal : (N + M) * a.1 + (M - N) * a.2 ≤ 2 * (N + M) - 2 := by
          have ht := htight.2
          simp only [ho, transverseCost, Bool.false_eq_true, if_false] at ht
          nlinarith only [haB, ht]
        have hbl : -2 * (N + M) ≤ (N + M) * b.1 + (M - N) * b.2 := by
          have ht := htight.1
          simp only [ho, transverseCost, Bool.false_eq_true, if_false] at ht
          nlinarith only [hbB, ht]
        have hs := even_positive_probe_bounds N M K L a b hN hNM hK hL haW hal hbW hbl
        by_cases hx : 0 ≤ b.1
        · exact projected_upper_of_nonneg N M K L b (by omega) hL hdet hbW hx
        · have hx1 : b.1 = -1 := by omega
          exact hs.2.2.2 hx1
      · have hp : p = ((-2, 0) : Site) := by
          have hnot : ¬ 3 * K ≤ L := fun h => hp3 ((farey_third_probe N M K L hM hL7 (Or.inl hdet')).mpr h)
          dsimp [p, W]
          simp [probe, ho, hnot]
        rw [hp] at haB hbB
        simp only [B, CorrectedCellsBands.cross] at haB hbB
        have hal : (N + M) * a.1 + (M - N) * a.2 ≤ -2 * M - 2 := by
          have ht := htight.2
          simp only [ho, transverseCost, Bool.false_eq_true, if_false] at ht
          nlinarith only [haB, ht]
        have hbl : 2 * M ≤ (N + M) * b.1 + (M - N) * b.2 := by
          have ht := htight.1
          simp only [ho, transverseCost, Bool.false_eq_true, if_false] at ht
          nlinarith only [hbB, ht]
        have hs := even_negative_probe_signs N M K L a b hN hNM hK hL haW hal hbW hbl
        exact projected_upper_of_nonneg N M K L b (by omega) hL hdet hbW (by omega)
    · have hp : p = ((0, 1) : Site) := by simp [p, W, probe, ho]
      rw [hp] at haB hbB
      simp only [B, CorrectedCellsBands.cross] at haB hbB
      have hal : (N + M) * a.1 + (M - N) * a.2 ≤ N + M - transverseCost N M o - 2 := by
        have ht := htight.2
        nlinarith only [haB, ht]
      have hbl : transverseCost N M o - (N + M) ≤ (N + M) * b.1 + (M - N) * b.2 := by
        have ht := htight.1
        nlinarith only [hbB, ht]
      have hs := odd_probe_signs N M K L (transverseCost N M o) a b hN hNM hK hL hcost haW hal hbW hbl
      exact projected_upper_of_nonneg N M K L b (by omega) hL hdet hbW hs.2
  constructor
  · have he : CorrectedCellsBands.cross A a = CorrectedCellsBands.cross A r +
        CorrectedCellsBands.cross A (probe A o) := by
      rw [hprobe]
      simp [a, CorrectedCellsBands.cross]; ring
    dsimp [allowances]
    change -CorrectedCellsBands.cross A (probe A o) ≤ CorrectedCellsBands.cross A r
    linarith only [ha, he]
  · have he : CorrectedCellsBands.cross A b = CorrectedCellsBands.cross A r -
        CorrectedCellsBands.cross A (B + ((1, -1) : Site) + probe A o) := by
      rw [hprobe]
      simp [b, CorrectedCellsBands.cross]; ring
    dsimp [allowances]
    change CorrectedCellsBands.cross A r ≤
      CorrectedCellsBands.cross A (B + ((1, -1) : Site) + probe A o)
    linarith only [hb, he]

set_option maxHeartbeats 400000 in
/-- The tight transverse interval transfers both first-period band
memberships from the alternate horizontal tests. -/
theorem tight_band_transfer (N M K L : ℤ) (r : Site)
    (hN : 0 < N) (hNM : N < M) (hK : 0 < K) (hL : 0 < L)
    (hM : 5 ≤ M) (hL7 : 7 ≤ L) (hdet : M * K - N * L = -1)
    (hAlt : Band ((L, K) : Site) (N - M, N + M) 0 0 r)
    (htight : transverseCost N M (oddSite r) ≤
        CorrectedCellsBands.cross r ((N - M, N + M) : Site) ∧
      CorrectedCellsBands.cross r ((N - M, N + M) : Site) ≤
        2 * N - transverseCost N M (oddSite r) - 2) :
    let A : Site := (2 * M, 2 * N)
    let B : Site := (N - M, N + M)
    Band A B 0 0 r ∧ Band A B 0 0 (r + A) := by
  let A : Site := (2 * M, 2 * N)
  let B : Site := (N - M, N + M)
  have hh := tight_horizontal_transfer N M K L r hN hNM hK hL hM hL7 hdet hAlt htight
  change (allowances A B (oddSite r)).1 ≤ CorrectedCellsBands.cross A r ∧
    CorrectedCellsBands.cross A r ≤ (allowances A B (oddSite r)).2.1 at hh
  have harea : 0 ≤ CorrectedCellsBands.cross A B := by
    have h₁ := mul_nonneg (show 0 ≤ M by omega) (show 0 ≤ M + N by omega)
    have h₂ := mul_nonneg (show 0 ≤ N by omega) (show 0 ≤ M - N by omega)
    dsimp [A, B, CorrectedCellsBands.cross]
    nlinarith only [h₁, h₂]
  have hcost := transverse_upper_first_cost A N M (oddSite r)
  change (allowances A B (oddSite r)).2.2.2 - CorrectedCellsBands.cross A B =
    2 * N - transverseCost N M (oddSite r) at hcost
  have hupper : CorrectedCellsBands.cross r B ≤
      (allowances A B (oddSite r)).2.2.2 - CorrectedCellsBands.cross A B := by
    linarith only [htight.2, hcost]
  have hband : Band A B 0 0 r := by
    simp only [Band, Nat.cast_zero, zero_mul, add_zero]
    refine ⟨hh.1, hh.2, ?_, ?_⟩
    · rw [transverse_allowance_eq]
      exact htight.1
    · linarith only [hupper, harea]
  have heven : EvenSite A := by
    dsimp [A, EvenSite]
    omega
  exact ⟨hband, (LOppAltZeroFirstPeriodBands.band_add_first_iff A B r heven harea hband).2 hupper⟩

set_option maxHeartbeats 400000 in
/-- For every actual reflected entry-two overlap, translating the normalized
odd coordinate by the preceding odd transverse period preserves both
first-period memberships. -/
theorem actual_reflected_translated_support (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hB : PaperAltBdry D) (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hp : W1Odd v = false)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true 1
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let R := physicalEntryTwo f v
    (tEP D f u)[2]? = some (localEntryTwo f v) ∧
      (tEP D f u)[4]? = some (LOppAltZeroRegister.rowOne f u v) ∧
      (aEP D f w)[2]? = some P ∧
      ∀ z ∈ H.placed, z ∈ R.placed →
        let s := z - R.off - vP1 u
        s + vP2 v ∈ oddTile v ∧ s + vP2 v + vP1 u ∈ oddTile v := by
  let u := v ++ [Digit.one]
  let H := head D f u true true 1
  let R := physicalEntryTwo f v
  let p := (parentsAt u).odd
  let q := (parentsAt u).even
  let A := vP1 u
  let B := vP2 u
  let W := vQ1 u
  let Y := vP2 v
  have hsize := exit_register_sizes v hv
  change 0 < p.num ∧ p.num < p.den ∧ 5 ≤ p.den ∧
    3 ≤ q.num ∧ q.num < q.den ∧ 7 ≤ q.den ∧ 2 ≤ q.den - p.den at hsize
  have hu : W1Odd u = true := by
    simpa only [hp, Bool.not_false] using ConnectedAltL.W1Odd_snoc_one v
  have hreg : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hq : q = fracEven v := (WeakStepAssembly.regsAt_parents u).2 v (by rw [hreg])
  have hdet := (LOppAltZeroProjection.even_register_farey_sign v).1
  change (fracEven v).den * p.num - (fracEven v).num * p.den =
    (if W1Odd u then 1 else -1) at hdet
  simp only [hu, if_true] at hdet
  rw [← hq] at hdet
  have hdet' : p.den * q.num - p.num * q.den = -1 := by nlinarith only [hdet]
  have hB' : B = ((p.num - p.den, p.num + p.den) : Site) := rfl
  have hW' : W = ((q.den, q.num) : Site) := rfl
  have hfirst : texV1Odd (fracOdd v) = A :=
    LOppAltZeroHeadSupport.head_first_period v
  have htransverse : texV2 (fracOdd v) = B :=
    LOppAltZeroHeadSupport.head_transverse_period v
  have hodd (x : Site) : x ∈ oddTile v ↔ Band A B 0 0 x := by
    rw [CorrectedCellsBands.odd_band]
    change Band (texV1Odd (fracOdd v)) (texV2 (fracOdd v)) 0 0 x ↔ Band A B 0 0 x
    rw [hfirst, htransverse]
  have hactual := actual_unshifted_band D hS hB f v hv hg
  have hnormal := actual_entry_two_normal_form D hS hA hB f v hv hg
  refine ⟨hactual.1, hactual.2.1, hactual.2.2.1, ?_⟩
  change ∀ z ∈ H.placed, z ∈ R.placed →
    (z - R.off - A) + Y ∈ oddTile v ∧ (z - R.off - A) + Y + A ∈ oddTile v
  intro z hzH hzR
  let s := z - R.off - A
  let r := s + Y
  have hn := hnormal.2.2.2 z hzH hzR
  simp only [hp, Bool.false_eq_true, if_false, add_zero] at hn
  change s ∈ oddTile v ∧ s + A ∈ oddTile v ∧
    z - R.off + entryTwoHeadDisplacement v = r ∧ _ at hn
  have halt := (hactual.2.2.2 z hzH hzR).2
  change Band W B 0 0 (z - R.off + entryTwoHeadDisplacement v) at halt
  rw [hn.2.2.1] at halt
  have hsb := (hodd (s + A)).1 hn.2.1
  have hY := parent_odd_transverse_sign v
  simp only [hp, Bool.false_eq_true, if_false] at hY
  change CorrectedCellsBands.cross Y B = -2 at hY
  have heA : EvenSite A := (LOppAltZeroAffine.period_vectors_even u).1
  have heY : EvenSite Y := (LOppAltZeroAffine.period_vectors_even v).2.1
  have hpar : oddSite (s + A) = oddSite r := by
    change oddSite (s + A) = oddSite (s + Y)
    rw [LOppAltZeroUnshiftedHead.oddSite_add_even s A heA,
      LOppAltZeroUnshiftedHead.oddSite_add_even s Y heY]
  have hint := transverse_interval W p.num p.den r (by simpa only [hB'] using halt)
  have hupper := hsb.2.2.2
  simp only [Nat.cast_zero, zero_mul, add_zero] at hupper
  rw [hpar] at hupper
  have hcost := transverse_upper_first_cost A p.num p.den (oddSite r)
  change (allowances A B (oddSite r)).2.2.2 - CorrectedCellsBands.cross A B =
    2 * p.num - transverseCost p.num p.den (oddSite r) at hcost
  have hcross : CorrectedCellsBands.cross r B = CorrectedCellsBands.cross (s + A) B -
      CorrectedCellsBands.cross A B - 2 := by
    have he : CorrectedCellsBands.cross r B = CorrectedCellsBands.cross (s + A) B -
        CorrectedCellsBands.cross A B + CorrectedCellsBands.cross Y B := by
      simp [r, CorrectedCellsBands.cross]; ring
    rw [hY] at he
    exact he
  have htight : transverseCost p.num p.den (oddSite r) ≤ CorrectedCellsBands.cross r B ∧
      CorrectedCellsBands.cross r B ≤ 2 * p.num - transverseCost p.num p.den (oddSite r) - 2 := by
    constructor
    · simpa only [hB'] using hint.1
    · linarith only [hupper, hcost, hcross]
  have htransfer := tight_band_transfer p.num p.den q.num q.den r hsize.1 hsize.2.1
    (by omega) (by omega) hsize.2.2.1 hsize.2.2.2.2.2.1 hdet'
    (by simpa only [hW', hB'] using halt) (by simpa only [hB'] using htight)
  change Band A B 0 0 r ∧ Band A B 0 0 (r + A) at htransfer
  exact ⟨(hodd r).2 htransfer.1, (hodd (r + A)).2 htransfer.2⟩

end FLatticePaper.Tiles.LOppAltZeroEntryTwoReflectedDeterminant
