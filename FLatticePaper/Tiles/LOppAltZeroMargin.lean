import FLatticePaper.Tiles.LOppAltZeroProjection

/-! # Uniform bounds for transverse band projections

The parity-dependent even-tile bands have common bounds on both determinant
coordinates. These bounds retain the small negative transverse allowance. -/

namespace FLatticePaper.Tiles.LOppAltZeroMargin

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction SurgicalWeak CorrectedCellsBands

/-- Both determinant coordinates of an even band satisfy bounds independent
of the site parity and of the two probe choices. -/
theorem even_band_uniform_bounds (k l : ℤ) (hk : 0 < k) (hkl : k < l)
    (z : Site) (hz : Band (l, k) (k - l, k + l) 0 0 z) :
    let a : Site := (l, k)
    let t : Site := (k - l, k + l)
    let c := CorrectedCellsBands.cross a t
    (-2 * l ≤ CorrectedCellsBands.cross a z ∧
      CorrectedCellsBands.cross a z ≤ c ∧
      -max 0 (l - 3 * k) ≤ CorrectedCellsBands.cross z t ∧
      CorrectedCellsBands.cross z t ≤ c + max (2 * k) (l - k)) := by
  obtain ⟨x, y⟩ := z
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hz
  cases ho : CorrectedCellsBands.oddSite ((x, y) : Site) <;>
    simp [allowances, probe, CorrectedCellsBands.cross, mulI, ho, max_def] at h₁ h₂ h₃ h₄ ⊢ <;>
    split_ifs at h₁ h₂ h₃ h₄ ⊢ <;> dsimp at h₁ h₂ h₃ h₄ ⊢
  all_goals exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- The determinant of the even axes dominates the square of the first
coordinate. -/
theorem even_axes_area_lower (k l : ℤ) (hk : 0 < k) (hkl : k < l) :
    l ^ 2 ≤ CorrectedCellsBands.cross ((l, k) : Site) ((k - l, k + l) : Site) := by
  have hp : 0 ≤ k * (2 * l - k) := mul_nonneg (by omega) (by omega)
  simp only [CorrectedCellsBands.cross]
  nlinarith only [hp]

/-- The difference of coordinates is a linear combination of the two
band determinants. -/
theorem even_band_coordinate_identity (k l : ℤ) (z : Site) :
    CorrectedCellsBands.cross ((l, k) : Site) ((k - l, k + l) : Site) * (z.1 - z.2) =
      (l - k) * CorrectedCellsBands.cross z ((k - l, k + l) : Site) -
        2 * l * CorrectedCellsBands.cross ((l, k) : Site) z := by
  simp only [CorrectedCellsBands.cross]
  ring

/-- A nonbase predecessor supplies the denominator bounds used in the
uniform margin. -/
theorem nonbase_denominator_bounds (v : Word) (hv : ¬ IsBase v) :
    let u := v ++ [Digit.one]
    2 ≤ (parentsAt v).odd.den ∧ 3 ≤ (parentsAt v).even.den ∧
      1 ≤ (parentsAt u).odd.num ∧ 5 ≤ (parentsAt u).odd.den ∧
      7 ≤ (fracEven v).den ∧
      2 * (parentsAt u).odd.den - (fracEven v).den = (parentsAt v).even.den := by
  let u := v ++ [Digit.one]
  have hp := SiteScope.proper_of_not_base v hv
  have he := (parentsAt_valid v).even_parity
  change ((parentsAt v).even.num + (parentsAt v).even.den) % 2 = 0 at he
  have hu : parentsAt u = (parentsAt v).step Digit.one := by
    simp [u, parentsAt_append_singleton]
  have hodd : 2 ≤ (parentsAt v).odd.den := by omega
  have heven : 3 ≤ (parentsAt v).even.den := by omega
  refine ⟨hodd, heven, ?_, ?_, ?_, ?_⟩
  · rw [hu]
    simp only [Parents.step, Parents.current, Parents.combine]
    omega
  · rw [hu]
    simp only [Parents.step, Parents.current, Parents.combine]
    omega
  · simp only [fracEven, Parents.current, Parents.combine]
    omega
  · rw [hu]
    simp only [fracEven, Parents.step, Parents.current, Parents.combine]
    ring

/-- A uniform bound on the coordinate difference for every site of an
even determinant band. -/
theorem even_band_coordinate_difference (k l : ℤ) (hk : 0 < k) (hkl : k < l)
    (z : Site) (hz : Band (l, k) (k - l, k + l) 0 0 z) :
    -2 * l - 1 ≤ z.1 - z.2 ∧ z.1 - z.2 ≤ l - k + 6 := by
  let a : Site := (l, k)
  let t : Site := (k - l, k + l)
  let c := CorrectedCellsBands.cross a t
  let h := CorrectedCellsBands.cross a z
  let v := CorrectedCellsBands.cross z t
  have hl : 0 < l := by omega
  have hw := even_band_uniform_bounds k l hk hkl z hz
  change -2 * l ≤ h ∧ h ≤ c ∧ -max 0 (l - 3 * k) ≤ v ∧
    v ≤ c + max (2 * k) (l - k) at hw
  have hc0 : l ^ 2 ≤ c := even_axes_area_lower k l hk hkl
  have hsq : 0 < l * l := mul_pos hl hl
  have hklprod : 0 < l * k := mul_pos hl hk
  have hc : 0 < c := by nlinarith only [hc0, hsq]
  have hid : c * (z.1 - z.2) = (l - k) * v - 2 * l * h :=
    even_band_coordinate_identity k l z
  have hmlo : max 0 (l - 3 * k) ≤ l := max_le (by omega) (by omega)
  have hmhi : max (2 * k) (l - k) ≤ 2 * l := max_le (by omega) (by omega)
  have hvlo : -l ≤ v := by linarith only [hw.2.2.1, hmlo]
  have hvhi : v ≤ c + 2 * l := by linarith only [hw.2.2.2, hmhi]
  have hweight : 0 ≤ l - k := by omega
  have htwo : 0 ≤ 2 * l := by omega
  have hvlo' := mul_le_mul_of_nonneg_left hvlo hweight
  have hvhi' := mul_le_mul_of_nonneg_left hvhi hweight
  have hhlo' := mul_le_mul_of_nonneg_left hw.1 htwo
  have hhhi' := mul_le_mul_of_nonneg_left hw.2.1 htwo
  constructor
  · by_contra hn
    have he : z.1 - z.2 ≤ -2 * l - 2 := by omega
    have he' := mul_le_mul_of_nonneg_left he hc.le
    nlinarith only [he', hvlo', hhhi', hid, hc0, hsq, hklprod]
  · by_contra hn
    have he : l - k + 7 ≤ z.1 - z.2 := by omega
    have he' := mul_le_mul_of_nonneg_left he hc.le
    nlinarith only [he', hvhi', hhlo', hid, hc0, hsq, hklprod]

/-- The uniform margin remains positive after the three stated costs. -/
theorem uniform_margin_positive (n m e vCost xCost areaCost : ℚ)
    (hn : 1 ≤ n) (hm : 5 ≤ m) (hnm : n ≤ m) (he : 3 ≤ e)
    (hv : vCost ≤ 2 * m + 1) (hx : xCost ≤ 4) (ha : areaCost ≤ 2) :
    0 < e * ((m ^ 2 + 2 * m * n - n ^ 2) / m) - vCost - xCost - areaCost := by
  have hmpos : 0 < m := by linarith
  have hp : 0 ≤ n * (m - n) := mul_nonneg (by linarith) (by linarith)
  have hW : m + n ≤ (m ^ 2 + 2 * m * n - n ^ 2) / m := by
    apply (le_div_iff₀ hmpos).2
    nlinarith only [hp]
  have hWnon : 0 ≤ (m ^ 2 + 2 * m * n - n ^ 2) / m := by linarith
  have hprod : 0 ≤ (e - 3) * ((m ^ 2 + 2 * m * n - n ^ 2) / m) :=
    mul_nonneg (by linarith) hWnon
  nlinarith only [hW, hprod, hv, hx, ha, hm, hn]

/-- The Farey determinant gives the exact relation between the two
fraction slopes. -/
theorem farey_ratio_identity (n m k l d : ℚ) (hl : 0 < l)
    (hd : l * n - k * m = d) : m * k / l = n - d / l := by
  field_simp [ne_of_gt hl]
  nlinarith only [hd]

/-- The two band areas satisfy the exact rational Farey identity. -/
theorem farey_area_identity (n m k l : ℚ) (hm : m ≠ 0) (hl : l ≠ 0) :
    m * (l ^ 2 + 2 * l * k - k ^ 2) / l =
      (l / m) * (m ^ 2 + 2 * m * n - n ^ 2) - 2 * (l * n - k * m) +
        (l * n - k * m) * (k / l + n / m) := by
  field_simp [hm, hl]; ring

/-- The upper transverse allowance costs at most the stated quantity after
scaling by the odd-parent denominator. -/
theorem scaled_upper_allowance (n m k l d : ℚ) (hl : 0 < l)
    (hd : l * n - k * m = d) (hdlo : -1 ≤ d) (hdhi : d ≤ 1) :
    (m / l) * max (2 * k) (l - k) ≤ max (2 * n) (m - n) + 2 / l := by
  have hr := farey_ratio_identity n m k l d hl hd
  have dlo : (-1 : ℚ) / l ≤ d / l := div_le_div_of_nonneg_right hdlo hl.le
  have dhi : d / l ≤ (1 : ℚ) / l := div_le_div_of_nonneg_right hdhi hl.le
  have hinv : 0 ≤ (1 : ℚ) / l := div_nonneg (by norm_num) hl.le
  have hleft : (m / l) * (2 * k) = 2 * (n - d / l) := by
    rw [← hr]
    ring
  have hright : (m / l) * (l - k) = m - (n - d / l) := by
    rw [← hr]
    field_simp [ne_of_gt hl]
  rw [show (2 : ℚ) / l = 2 * (1 / l) by ring]
  rw [neg_div] at dlo
  by_cases hk : 2 * k ≤ l - k
  · rw [max_eq_right hk, hright]
    have hmax := le_max_right (2 * n) (m - n)
    linarith only [dhi, hinv, hmax]
  · have hk' : l - k ≤ 2 * k := by linarith
    rw [max_eq_left hk', hleft]
    have hmax := le_max_left (2 * n) (m - n)
    linarith only [dlo, hmax]

/-- The lower transverse allowance has the corresponding three-over-length
cost after the same scaling. -/
theorem scaled_lower_allowance (n m k l d : ℚ) (hl : 0 < l)
    (hd : l * n - k * m = d) (hdhi : d ≤ 1) :
    (m / l) * max 0 (l - 3 * k) ≤ max 0 (m - 3 * n) + 3 / l := by
  have hr := farey_ratio_identity n m k l d hl hd
  have dhi : d / l ≤ (1 : ℚ) / l := div_le_div_of_nonneg_right hdhi hl.le
  have hinv : 0 ≤ (1 : ℚ) / l := div_nonneg (by norm_num) hl.le
  have hright : (m / l) * (l - 3 * k) = m - 3 * (n - d / l) := by
    rw [← hr]
    field_simp [ne_of_gt hl]
  rw [show (3 : ℚ) / l = 3 * (1 / l) by ring]
  by_cases hk : 0 ≤ l - 3 * k
  · rw [max_eq_right hk, hright]
    have hmax := le_max_right (0 : ℚ) (m - 3 * n)
    linarith only [dhi, hmax]
  · have hk' : l - 3 * k ≤ 0 := by linarith
    rw [max_eq_left hk', mul_zero]
    have hmax := le_max_left (0 : ℚ) (m - 3 * n)
    linarith only [hinv, hmax]

/-- The two principal probe costs are bounded uniformly by twice the
odd-parent denominator. -/
theorem principal_allowance_sum (n m : ℚ) (hn : 0 ≤ n) (hnm : n ≤ m) :
    max (2 * n) (m - n) + max 0 (m - 3 * n) ≤ 2 * m := by
  by_cases h : m ≤ 3 * n
  · have h₁ : m - n ≤ 2 * n := by linarith
    have h₂ : m - 3 * n ≤ 0 := by linarith
    rw [max_eq_left h₁, max_eq_left h₂]
    linarith
  · have h₁ : 2 * n ≤ m - n := by linarith
    have h₂ : 0 ≤ m - 3 * n := by linarith
    rw [max_eq_right h₁, max_eq_right h₂]
    linarith

/-- Replacing a scaled even-band area by its odd-parent expression costs
at most two. -/
theorem farey_area_replacement_bounds (n m k l d : ℚ)
    (hm : 0 < m) (hl : 0 < l) (hn : 0 ≤ n) (hnm : n ≤ m)
    (hk : 0 ≤ k) (hkl : k ≤ l) (hd : l * n - k * m = d)
    (hdlo : -1 ≤ d) (hdhi : d ≤ 1) :
    let w := m ^ 2 + 2 * m * n - n ^ 2
    let c := l ^ 2 + 2 * l * k - k ^ 2
    (l / m) * w - 2 ≤ m * c / l ∧ m * c / l ≤ (l / m) * w + 2 := by
  have hklo : 0 ≤ k / l := div_nonneg hk hl.le
  have hkhi : k / l ≤ 1 := (div_le_iff₀ hl).2 (by linarith)
  have hnlo : 0 ≤ n / m := div_nonneg hn hm.le
  have hnhi : n / m ≤ 1 := (div_le_iff₀ hm).2 (by linarith)
  have hsumlo : 0 ≤ k / l + n / m := by linarith
  have hsumhi : k / l + n / m ≤ 2 := by linarith
  have hlower : 0 ≤ (d + 1) * (2 - (k / l + n / m)) :=
    mul_nonneg (by linarith) (by linarith)
  have hupper : 0 ≤ (1 - d) * (2 - (k / l + n / m)) :=
    mul_nonneg (by linarith) (by linarith)
  have hid := farey_area_identity n m k l (ne_of_gt hm) (ne_of_gt hl)
  rw [hd] at hid
  dsimp only
  constructor <;> nlinarith only [hid, hsumlo, hsumhi, hlower, hupper]

end FLatticePaper.Tiles.LOppAltZeroMargin
