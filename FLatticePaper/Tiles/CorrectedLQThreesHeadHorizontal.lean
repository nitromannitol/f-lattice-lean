import FLatticePaper.Tiles.CorrectedLQThreesHeadBounds

/-! # Horizontal bounds for heads over a base word of threes

The two exits give different offsets of the same shifted ladder. These bounds
control the determinant in the direction of the first period for every short
head, uniformly in the coordinates of the second period.
-/

namespace FLatticePaper.Tiles.CorrectedLQThreesHeadHorizontal

/-- The horizontal determinant bounds for the first exit. -/
theorem exit_one_short (d n j u v a b : ℤ) (hd : 4 ≤ d)
    (hj : 1 ≤ j) (hj' : j ≤ 2 * n - 1) (hv : 1 ≤ v) (hu : 3 * v ≤ u)
    (ha : 2 - d ≤ a) (ha' : a ≤ 2 * d - 1) (hb : 0 ≤ b) (hb' : b ≤ d + 3) :
    let c := (d + 1) * u + (d - 1) * v
    let h := u * (b - 2) - v * (a - 2 * d)
    0 ≤ h + j * c ∧ h + j * c ≤ (2 * n + 1) * c + u + v - 2 * v := by
  dsimp only
  have hu' : 0 ≤ u := by omega
  have hv' : 0 ≤ v := by omega
  have hc : 2 * u ≤ (d + 1) * u + (d - 1) * v := by
    nlinarith [mul_nonneg (show 0 ≤ d - 1 by omega) (show 0 ≤ u + v by omega)]
  have hc' : 0 ≤ (d + 1) * u + (d - 1) * v := by omega
  have hlo : -2 * u ≤ u * (b - 2) - v * (a - 2 * d) := by
    nlinarith [mul_nonneg hu' hb, mul_nonneg hv' (show 0 ≤ 2 * d - a by omega)]
  have hhi : u * (b - 2) - v * (a - 2 * d) ≤ (d + 1) * u + (3 * d - 2) * v := by
    nlinarith [mul_nonneg hu' (show 0 ≤ d + 3 - b by omega),
      mul_nonneg hv' (show 0 ≤ a + d - 2 by omega)]
  have hmargin : 2 * v ≤ (d + 2) * u + (1 - d) * v := by
    nlinarith [mul_nonneg (show 0 ≤ d + 1 by omega) (show 0 ≤ u - v by omega)]
  have hfirst := mul_nonneg (show 0 ≤ j - 1 by omega) hc'
  have hlast := mul_nonneg (show 0 ≤ 2 * n - 1 - j by omega) hc'
  constructor <;> nlinarith

/-- The horizontal determinant bounds for the second exit. -/
theorem exit_two_short (d n j u v a b : ℤ) (hd : 4 ≤ d)
    (hj : 1 ≤ j) (hj' : j ≤ 2 * n - 1) (hv : 1 ≤ v) (hu : 3 * v ≤ u)
    (ha : 2 - d ≤ a) (ha' : a ≤ 2 * d - 1) (hb : 0 ≤ b) (hb' : b ≤ d + 3) :
    let c := (d + 1) * u + (d - 1) * v
    let h := u * (b - 1) - v * (a + 1)
    0 ≤ h + j * c ∧ h + j * c ≤ (2 * n + 1) * c - u - v - 2 * v := by
  dsimp only
  have hu' : 0 ≤ u := by omega
  have hv' : 0 ≤ v := by omega
  have hc : u + 2 * d * v ≤ (d + 1) * u + (d - 1) * v := by
    nlinarith [mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ u - 3 * v by omega),
      mul_nonneg (show 0 ≤ 2 * d - 1 by omega) hv']
  have hc' : 0 ≤ (d + 1) * u + (d - 1) * v := by
    nlinarith [mul_nonneg (show 0 ≤ d by omega) hv']
  have hlo : -u - 2 * d * v ≤ u * (b - 1) - v * (a + 1) := by
    nlinarith [mul_nonneg hu' hb, mul_nonneg hv' (show 0 ≤ 2 * d - 1 - a by omega)]
  have hhi : u * (b - 1) - v * (a + 1) ≤ (d + 2) * u + (d - 3) * v := by
    nlinarith [mul_nonneg hu' (show 0 ≤ d + 3 - b by omega),
      mul_nonneg hv' (show 0 ≤ a + d - 2 by omega)]
  have hmargin : 2 * v ≤ (d - 1) * u + d * v := by
    nlinarith [mul_nonneg (show 0 ≤ d - 1 by omega) hu',
      mul_nonneg (show 0 ≤ d - 2 by omega) hv']
  have hfirst := mul_nonneg (show 0 ≤ j - 1 by omega) hc'
  have hlast := mul_nonneg (show 0 ≤ 2 * n - 1 - j by omega) hc'
  constructor <;> nlinarith

end FLatticePaper.Tiles.CorrectedLQThreesHeadHorizontal
