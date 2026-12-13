import FLatticePaper.Tiles.LDisjointBase
import FLatticePaper.Tiles.CorrectedLQOppThreeReflection

/-! # Bounds for the pure-two registers

The odd base tile, the original even register, and the alternate odd head are
bounded in the two odd-period coordinates. The empty base word uses its
staircase explicitly; the nonempty base words use the normalized near ladder.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppTwoBaseBounds

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily LCorrecProps LBaseHeads

/-- Coordinate bounds for the standard odd base tile. -/
theorem odd_coordinates (m : ℕ) (z : Site) (hz : z ∈ oddTile (twos m)) :
    let d : ℤ := 2 * m + 3
    0 ≤ z.1 ∧ z.1 ≤ d + 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 2 * d - 2 := by
  dsimp only
  rw [SiteBase.oddTile_rep_two, nstairN, mem_shift, mem_nstairF (by omega)] at hz
  obtain ⟨a, b⟩ := z
  simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, sub_neg_eq_add] at hz ⊢
  rcases hz with h | h | h <;> omega

/-- The standard odd tile has the sharp CorrectedCellsBands.transverse strip and the horizontal band bounds. -/
theorem odd_determinants (m : ℕ) (z : Site) (hz : z ∈ oddTile (twos m)) :
    let d : ℤ := 2 * m + 3
    let A : Site := (d + 1, d - 1)
    let B : Site := (-1, d)
    (-2 : ℤ) * d ≤ CorrectedCellsBands.cross A z ∧ CorrectedCellsBands.cross A z ≤ d ^ 2 + 2 * d - 1 ∧
      CorrectedCellsBands.cross z B ≤ d ^ 2 + 3 * d - 2 := by
  dsimp only
  let d : ℤ := 2 * m + 3
  let A : Site := (d + 1, d - 1)
  let B : Site := (-1, d)
  have hd : 3 ≤ d := by dsimp only [d]; omega
  have hA : texV1Odd (SiteInduction.curO (twos m)) = A := by
    change texV1Odd ((parentsAt (twos m)).current .odd) = A
    rw [SiteBase.curO_rep_two]
    apply Prod.ext <;> simp [A, d, texV1Odd] <;> ring
  have hB : texV2 (SiteInduction.curO (twos m)) = B := by
    change texV2 ((parentsAt (twos m)).current .odd) = B
    rw [SiteBase.curO_rep_two]
    apply Prod.ext
    all_goals simp [B, d, texV2]
    all_goals ring
  have hb := (CorrectedCellsBands.odd_band (twos m) z).mp hz
  rw [hA, hB] at hb
  have hg := AltStrips.band_lam A B z (by simp [A]; omega) (by simp [A]; omega) hb
  have hk : CorrectedCellsBands.cross z B ≤ d ^ 2 + 3 * d - 2 := by
    simp only [CorrectedCellsBands.Band, CorrectedCellsBands.allowances, Nat.cast_zero, zero_mul, add_zero] at hb
    have h := hb.2.2.2
    generalize CorrectedCellsBands.oddSite z = o at h
    cases o <;>
      simp [A, B, CorrectedCellsBands.probe, CorrectedCellsBands.cross, mulI, hd] at h ⊢ <;> nlinarith
  simp only [A, B, CorrectedCellsBands.cross] at hg ⊢
  exact ⟨by nlinarith [hg.1], by nlinarith [hg.2], by simpa only [B, CorrectedCellsBands.cross] using hk⟩

/-- The original even register has a uniform box, including the empty base word. -/
theorem even_coordinates (m : ℕ) (z : Site) (hz : z ∈ evenTile (twos m)) :
    let d : ℤ := 2 * m + 3
    (-1 : ℤ) ≤ z.1 ∧ z.1 ≤ d + 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 3 * d - 2 ∧
      ((z.1 = d ∧ z.2 = d - 3) ∨ -2 ≤ z.2 - z.1 ∨ m = 0) := by
  dsimp only
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [mem_bridge_zero] at hz
    norm_num at hz ⊢
    omega
  · rw [mem_bridge_pos m hm] at hz
    obtain ⟨a, b⟩ := z
    simp only at hz ⊢
    omega

/-- The lower horizontal bound on the original even register. -/
theorem even_horizontal_lower (m : ℕ) (z : Site) (hz : z ∈ evenTile (twos m)) :
    let d : ℤ := 2 * m + 3
    (-2 : ℤ) * d ≤ (d + 1) * z.2 - (d - 1) * z.1 := by
  dsimp only
  let d : ℤ := 2 * m + 3
  have hd : 3 ≤ d := by dsimp only [d]; omega
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [mem_bridge_zero] at hz
    norm_num at hz ⊢
    omega
  · have hc := even_coordinates m z hz
    change -1 ≤ z.1 ∧ z.1 ≤ d + 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 3 * d - 2 ∧
      ((z.1 = d ∧ z.2 = d - 3) ∨ -2 ≤ z.2 - z.1 ∨ m = 0) at hc
    obtain ⟨ha, _, hb, _, hex⟩ := hc
    rcases hex with ⟨ha', hb'⟩ | hs | hzero
    · rw [ha', hb']
      nlinarith [sq_nonneg d]
    · by_cases hsmall : z.1 ≤ 1
      · have hmul := mul_nonneg (show 0 ≤ d + 1 by omega) hb
        nlinarith [mul_nonneg (show 0 ≤ d - 1 by omega) (show 0 ≤ 1 - z.1 by omega)]
      · have hmul := mul_nonneg (show 0 ≤ d + 1 by omega) (show 0 ≤ z.2 - z.1 + 2 by omega)
        nlinarith
    · omega

/-- The original even register has the base CorrectedCellsBands.transverse upper bound. -/
theorem even_transverse_upper (m : ℕ) (z : Site) (hz : z ∈ evenTile (twos m)) :
    let d : ℤ := 2 * m + 3
    d * z.1 + z.2 ≤ d ^ 2 + 4 * d - 2 := by
  dsimp only
  let d : ℤ := 2 * m + 3
  have hd : 3 ≤ d := by dsimp only [d]; omega
  have hc := even_coordinates m z hz
  change -1 ≤ z.1 ∧ z.1 ≤ d + 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 3 * d - 2 ∧ _ at hc
  have hmul := mul_le_mul_of_nonneg_left hc.2.1 (show 0 ≤ d by omega)
  nlinarith

/-- The alternate head has nonnegative CorrectedCellsBands.transverse coordinate and first coordinate at least `-1`. -/
theorem head_bounds (m : ℕ) (z : Site) (hz : z ∈ altOddT (twos m)) :
    let d : ℤ := 2 * m + 3
    (-1 : ℤ) ≤ z.1 ∧ 0 ≤ d * z.1 + z.2 := by
  dsimp only
  let d : ℤ := 2 * m + 3
  have hd : 3 ≤ d := by dsimp only [d]; omega
  rw [mem_head] at hz
  obtain ⟨_, h⟩ := hz
  change AltRotBase.nearP d z.1 (z.2 + 1) at h
  have hm : 0 ≤ (d - 3) * (z.1 + 1) :=
    mul_nonneg (by omega) (by rcases h with h | h | h | h | h | h <;> omega)
  have hp : 0 ≤ d * (d - 3) := mul_nonneg (by omega) (by omega)
  constructor
  · rcases h with h | h | h | h | h | h <;> omega
  · rcases h with h | h | h | h | h | h
    · nlinarith [hm]
    · nlinarith [mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ z.1 by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ z.1 by omega)]
    · nlinarith
    · nlinarith [mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ z.1 by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ z.1 by omega)]

/-- All standard odd-register bounds needed by the six-piece selection. -/
theorem odd_base (m : ℕ) (z : Site) (hz : z ∈ oddTile (twos m)) :
    let d : ℤ := 2 * m + 3
    let A : Site := (d + 1, d - 1)
    let B : Site := (-1, d)
    0 ≤ z.1 ∧ z.1 ≤ d + 1 ∧ -2 * d ≤ CorrectedCellsBands.cross A z ∧
      CorrectedCellsBands.cross A z ≤ d ^ 2 + 2 * d - 1 ∧ CorrectedCellsBands.cross z B ≤ d ^ 2 + 3 * d - 2 := by
  dsimp only
  have hc := odd_coordinates m z hz
  have ht := odd_determinants m z hz
  exact ⟨hc.1, hc.2.1, ht.1, ht.2.1, ht.2.2⟩

/-- All original even-register bounds, with the upper horizontal bound obtained by reflection. -/
theorem even_base (m : ℕ) (z : Site) (hz : z ∈ evenTile (twos m)) :
    let d : ℤ := 2 * m + 3
    let A : Site := (d + 1, d - 1)
    let B : Site := (-1, d)
    (-1 : ℤ) ≤ z.1 ∧ z.1 ≤ d + 1 ∧ -2 * d ≤ CorrectedCellsBands.cross A z ∧
      CorrectedCellsBands.cross A z ≤ 2 * d ^ 2 + 2 * d - 6 ∧ CorrectedCellsBands.cross z B ≤ d ^ 2 + 4 * d - 2 := by
  dsimp only
  let d : ℤ := 2 * m + 3
  let A : Site := (d + 1, d - 1)
  let B : Site := (-1, d)
  have hc := even_coordinates m z hz
  have hl := even_horizontal_lower m z hz
  have hk := even_transverse_upper m z hz
  have hcentre : TileHalfTurnStd.cEven (SiteInduction.curE (twos m)) = ((d - 1, 3 * d - 5) : Site) := by
    change TileHalfTurnStd.cEven ((parentsAt (twos m)).current .even) = _
    rw [SiteBase.curE_rep_two]
    apply Prod.ext <;> simp [d, TileHalfTurnStd.cEven, texV1Even, texV2] <;> ring
  have href := CorrectedLQOppThreeReflection.reflect_even (twos m) z hz
  have ht := even_horizontal_lower m _ href
  rw [hcentre] at ht
  simp only [Prod.fst_sub, Prod.snd_sub] at ht
  change -1 ≤ z.1 ∧ z.1 ≤ d + 1 ∧ -2 * d ≤ CorrectedCellsBands.cross A z ∧
    CorrectedCellsBands.cross A z ≤ 2 * d ^ 2 + 2 * d - 6 ∧ CorrectedCellsBands.cross z B ≤ d ^ 2 + 4 * d - 2
  simp only [A, B, CorrectedCellsBands.cross]
  refine ⟨hc.1, hc.2.1, ?_, ?_, ?_⟩ <;> nlinarith [hl, ht, hk]

end FLatticePaper.Tiles.CorrectedLQOppTwoBaseBounds
