import FLatticePaper.Tiles.LOppAltZeroMargin
import FLatticePaper.Tiles.CorrectedLDisjoint

/-! # The uniform bridge separation

The determinant bounds for the two actual band sites are compared through
the common Farey transverse coordinate. -/

namespace FLatticePaper.Tiles.LOppAltZeroBridgeAssembly

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction SurgicalWeak CorrectedCellsBands
open LOppAltZeroMargin LOppAltZeroProjection

/-- The normalized coordinate difference of a band site lies in one fixed
interval when its horizontal length is at least seven. -/
theorem normalized_coordinate_bounds (l x : ℚ) (hl : 7 ≤ l)
    (hlo : -2 * l - 1 ≤ x) (hhi : x ≤ l + 6) :
    -(15 / 7 : ℚ) ≤ x / l ∧ x / l ≤ (13 / 7 : ℚ) := by
  have hlpos : 0 < l := by linarith
  have hinv : (1 : ℚ) / l ≤ 1 / 7 := (div_le_iff₀ hlpos).2 (by linarith)
  have h₀ := div_le_div_of_nonneg_right hlo hlpos.le
  have h₁ := div_le_div_of_nonneg_right hhi hlpos.le
  have e₀ : (-2 * l - 1) / l = -2 - 1 / l := by
    field_simp [ne_of_gt hlpos]
  have e₁ : (l + 6) / l = 1 + 6 / l := by
    field_simp [ne_of_gt hlpos]
  rw [e₀] at h₀
  rw [e₁] at h₁
  rw [show (6 : ℚ) / l = 6 * (1 / l) by ring] at h₁
  constructor <;> linarith only [h₀, h₁, hinv]

/-- Both signed differences of the two normalized coordinate terms cost
at most four. -/
theorem coordinate_cost_bounds (l₀ l₁ x₀ x₁ d : ℚ)
    (hl₀ : 7 ≤ l₀) (hl₁ : 7 ≤ l₁) (hdlo : -1 ≤ d) (hdhi : d ≤ 1)
    (hx₀lo : -2 * l₀ - 1 ≤ x₀) (hx₀hi : x₀ ≤ l₀ + 6)
    (hx₁lo : -2 * l₁ - 1 ≤ x₁) (hx₁hi : x₁ ≤ l₁ + 6) :
    d * (x₀ / l₀ - x₁ / l₁) ≤ 4 ∧ d * (x₁ / l₁ - x₀ / l₀) ≤ 4 := by
  have h₀ := normalized_coordinate_bounds l₀ x₀ hl₀ hx₀lo hx₀hi
  have h₁ := normalized_coordinate_bounds l₁ x₁ hl₁ hx₁lo hx₁hi
  have hd : |d| ≤ 1 := abs_le.mpr ⟨hdlo, hdhi⟩
  have hx : |x₀ / l₀ - x₁ / l₁| ≤ 4 := abs_le.mpr ⟨by linarith [h₀.1, h₁.2], by linarith [h₀.2, h₁.1]⟩
  have hp : |d| * |x₀ / l₀ - x₁ / l₁| ≤ 4 := by
    have h := mul_le_mul_of_nonneg_right hd (abs_nonneg (x₀ / l₀ - x₁ / l₁))
    linarith only [h, hx]
  have habs : |d * (x₀ / l₀ - x₁ / l₁)| ≤ 4 := by rwa [abs_mul]
  have h := abs_le.mp habs
  constructor <;> nlinarith only [h.1, h.2]

/-- The combined upper and lower transverse probe allowances cost at most
`2m+1` when both even denominators are at least seven. -/
theorem probe_cost_bound (n m k₀ l₀ k₁ l₁ d : ℚ)
    (hn : 0 ≤ n) (hnm : n ≤ m) (hl₀ : 7 ≤ l₀) (hl₁ : 7 ≤ l₁)
    (hdlo : -1 ≤ d) (hdhi : d ≤ 1)
    (he₀ : l₀ * n - k₀ * m = d) (he₁ : l₁ * n - k₁ * m = d) :
    (m / l₀) * max (2 * k₀) (l₀ - k₀) + (m / l₁) * max 0 (l₁ - 3 * k₁) ≤ 2 * m + 1 := by
  have hp₀ : 0 < l₀ := by linarith
  have hp₁ : 0 < l₁ := by linarith
  have hi₀ : (1 : ℚ) / l₀ ≤ 1 / 7 := (div_le_iff₀ hp₀).2 (by linarith)
  have hi₁ : (1 : ℚ) / l₁ ≤ 1 / 7 := (div_le_iff₀ hp₁).2 (by linarith)
  have h₀ := scaled_upper_allowance n m k₀ l₀ d hp₀ he₀ hdlo hdhi
  have h₁ := scaled_lower_allowance n m k₁ l₁ d hp₁ he₁ hdhi
  rw [show (2 : ℚ) / l₀ = 2 * (1 / l₀) by ring] at h₀
  rw [show (3 : ℚ) / l₁ = 3 * (1 / l₁) by ring] at h₁
  have hs := principal_allowance_sum n m hn hnm
  linarith only [h₀, h₁, hi₀, hi₁, hs]

/-- Two sites satisfying the uniform band estimates have strictly separated
transverse projections in both phase placements. -/
theorem uniform_two_site_separation
    (n m k₀ l₀ k₁ l₁ d v₀ v₁ x₀ x₁ : ℚ)
    (hn : 1 ≤ n) (hm : 5 ≤ m) (hnm : n ≤ m)
    (hk₀ : 0 ≤ k₀) (hk₀l : k₀ ≤ l₀) (hk₁ : 0 ≤ k₁) (hk₁l : k₁ ≤ l₁)
    (hl₀ : 7 ≤ l₀) (hl₁ : 7 ≤ l₁) (hstep : l₁ = l₀ + 2 * m)
    (he : 3 ≤ 2 * m - l₀) (hdlo : -1 ≤ d) (hdhi : d ≤ 1)
    (he₀ : l₀ * n - k₀ * m = d) (he₁ : l₁ * n - k₁ * m = d)
    (hv₀lo : -max 0 (l₀ - 3 * k₀) ≤ v₀)
    (hv₀hi : v₀ ≤ (l₀ ^ 2 + 2 * l₀ * k₀ - k₀ ^ 2) + max (2 * k₀) (l₀ - k₀))
    (hv₁lo : -max 0 (l₁ - 3 * k₁) ≤ v₁)
    (hv₁hi : v₁ ≤ (l₁ ^ 2 + 2 * l₁ * k₁ - k₁ ^ 2) + max (2 * k₁) (l₁ - k₁))
    (hx₀lo : -2 * l₀ - 1 ≤ x₀) (hx₀hi : x₀ ≤ l₀ + 6)
    (hx₁lo : -2 * l₁ - 1 ≤ x₁) (hx₁hi : x₁ ≤ l₁ + 6) :
    let w := m ^ 2 + 2 * m * n - n ^ 2
    (m / l₀) * v₀ + d * (x₀ / l₀) < 2 * w + ((m / l₁) * v₁ + d * (x₁ / l₁)) ∧
      (m / l₁) * v₁ + d * (x₁ / l₁) < 4 * w + ((m / l₀) * v₀ + d * (x₀ / l₀)) := by
  let w := m ^ 2 + 2 * m * n - n ^ 2
  let c₀ := l₀ ^ 2 + 2 * l₀ * k₀ - k₀ ^ 2
  let c₁ := l₁ ^ 2 + 2 * l₁ * k₁ - k₁ ^ 2
  let u₀ := (m / l₀) * max (2 * k₀) (l₀ - k₀)
  let u₁ := (m / l₁) * max (2 * k₁) (l₁ - k₁)
  let b₀ := (m / l₀) * max 0 (l₀ - 3 * k₀)
  let b₁ := (m / l₁) * max 0 (l₁ - 3 * k₁)
  have hmpos : 0 < m := by linarith
  have hl₀pos : 0 < l₀ := by linarith
  have hl₁pos : 0 < l₁ := by linarith
  have hscale₀ : 0 ≤ m / l₀ := div_nonneg hmpos.le hl₀pos.le
  have hscale₁ : 0 ≤ m / l₁ := div_nonneg hmpos.le hl₁pos.le
  have hp₀hi := mul_le_mul_of_nonneg_left hv₀hi hscale₀
  have hp₀lo := mul_le_mul_of_nonneg_left hv₀lo hscale₀
  have hp₁hi := mul_le_mul_of_nonneg_left hv₁hi hscale₁
  have hp₁lo := mul_le_mul_of_nonneg_left hv₁lo hscale₁
  have ha₀ := (farey_area_replacement_bounds n m k₀ l₀ d hmpos hl₀pos
    (by linarith) hnm hk₀ hk₀l he₀ hdlo hdhi).2
  have ha₁ := (farey_area_replacement_bounds n m k₁ l₁ d hmpos hl₁pos
    (by linarith) hnm hk₁ hk₁l he₁ hdlo hdhi).2
  have hc₀ : u₀ + b₁ ≤ 2 * m + 1 := probe_cost_bound n m k₀ l₀ k₁ l₁ d
    (by linarith) hnm hl₀ hl₁ hdlo hdhi he₀ he₁
  have hc₁ : u₁ + b₀ ≤ 2 * m + 1 := probe_cost_bound n m k₁ l₁ k₀ l₀ d
    (by linarith) hnm hl₁ hl₀ hdlo hdhi he₁ he₀
  have hcoord := coordinate_cost_bounds l₀ l₁ x₀ x₁ d hl₀ hl₁ hdlo hdhi hx₀lo hx₀hi hx₁lo hx₁hi
  have hmargin₀ := uniform_margin_positive n m (2 * m - l₀) (u₀ + b₁) 4 2
    hn hm hnm he hc₀ (le_refl _) (le_refl _)
  have hmargin₁ := uniform_margin_positive n m (2 * m - l₀) (u₁ + b₀) 4 2
    hn hm hnm he hc₁ (le_refl _) (le_refl _)
  have harea₀ : 2 * w - (l₀ / m) * w = (2 * m - l₀) * (w / m) := by
    field_simp [ne_of_gt hmpos]
  have harea₁ : 4 * w - (l₁ / m) * w = (2 * m - l₀) * (w / m) := by
    rw [hstep]
    field_simp [ne_of_gt hmpos]
    ring
  have hr₀ : (m / l₀) * c₀ = m * c₀ / l₀ := by ring
  have hr₁ : (m / l₁) * c₁ = m * c₁ / l₁ := by ring
  change (m / l₀) * v₀ + d * (x₀ / l₀) < 2 * w + ((m / l₁) * v₁ + d * (x₁ / l₁)) ∧
    (m / l₁) * v₁ + d * (x₁ / l₁) < 4 * w + ((m / l₀) * v₀ + d * (x₀ / l₀))
  change (m / l₀) * v₀ ≤ (m / l₀) * (c₀ + max (2 * k₀) (l₀ - k₀)) at hp₀hi
  change (m / l₁) * v₁ ≤ (m / l₁) * (c₁ + max (2 * k₁) (l₁ - k₁)) at hp₁hi
  rw [mul_add, hr₀] at hp₀hi
  rw [mul_add, hr₁] at hp₁hi
  have hlo₀ : -b₀ ≤ (m / l₀) * v₀ := by simpa only [mul_neg] using hp₀lo
  have hlo₁ : -b₁ ≤ (m / l₁) * v₁ := by simpa only [mul_neg] using hp₁lo
  change m * c₀ / l₀ ≤ (l₀ / m) * w + 2 at ha₀
  change m * c₁ / l₁ ≤ (l₁ / m) * w + 2 at ha₁
  change 0 < (2 * m - l₀) * (w / m) - (u₀ + b₁) - 4 - 2 at hmargin₀
  change 0 < (2 * m - l₀) * (w / m) - (u₁ + b₀) - 4 - 2 at hmargin₁
  constructor
  · nlinarith only [hp₀hi, hlo₁, ha₀, hcoord.1, hmargin₀, harea₀]
  · nlinarith only [hp₁hi, hlo₀, ha₁, hcoord.2, hmargin₁, harea₁]

/-- The uniform band and coordinate estimates for an actual even-tile
site, expressed over the rationals. -/
theorem even_site_rational_bounds (w : Word) (z : Site) (hz : z ∈ evenTile w) :
    let k : ℚ := (fracEven w).num
    let l : ℚ := (fracEven w).den
    let v : ℚ := CorrectedCellsBands.cross z (texV2 (fracEven w))
    let x : ℚ := (z.1 : ℚ) - (z.2 : ℚ);
    (-max 0 (l - 3 * k) ≤ v) ∧
      v ≤ (l ^ 2 + 2 * l * k - k ^ 2) + max (2 * k) (l - k) ∧
      (-2 * l - 1 ≤ x) ∧ x ≤ l + 6 := by
  have hfrac : 0 < (fracEven w).num ∧ (fracEven w).num < (fracEven w).den :=
    SiteHullEven.curE_pos_lt w
  have hb : Band ((fracEven w).den, (fracEven w).num)
      ((fracEven w).num - (fracEven w).den, (fracEven w).num + (fracEven w).den) 0 0 z := by
    exact (CorrectedCellsBands.even_band w z).1 hz
  have h := even_band_uniform_bounds (fracEven w).num (fracEven w).den hfrac.1 hfrac.2 z hb
  have hx := even_band_coordinate_difference (fracEven w).num (fracEven w).den hfrac.1 hfrac.2 z hb
  have hvlo := h.2.2.1
  have hvhi := h.2.2.2
  have heq : CorrectedCellsBands.cross ((fracEven w).den, (fracEven w).num)
      ((fracEven w).num - (fracEven w).den, (fracEven w).num + (fracEven w).den) =
        (fracEven w).den ^ 2 + 2 * (fracEven w).den * (fracEven w).num - (fracEven w).num ^ 2 := by
    simp only [CorrectedCellsBands.cross]
    ring
  rw [heq] at hvhi
  constructor
  · exact_mod_cast hvlo
  · constructor
    · exact_mod_cast hvhi
    · constructor
      · exact_mod_cast hx.1
      · have he : z.1 - z.2 ≤ (fracEven w).den + 6 := by omega
        exact_mod_cast he

/-- The actual predecessor and current even-tile sites satisfy both
transverse separation inequalities. -/
theorem actual_site_separation (v : Word) (hv : ¬ IsBase v)
    (b q : Site) (hb : b ∈ evenTile v) (hq : q ∈ evenTile (v ++ [Digit.one])) :
    let u := v ++ [Digit.one]
    CorrectedCellsBands.cross b (vP2 u) <
        CorrectedCellsBands.cross (vP1 u + q) (vP2 u) ∧
      CorrectedCellsBands.cross q (vP2 u) <
        CorrectedCellsBands.cross (vP1 u + vP1 u + b) (vP2 u) := by
  let u := v ++ [Digit.one]
  let p := (parentsAt u).odd
  let f₀ := fracEven v
  let f₁ := fracEven u
  let d : ℤ := if W1Odd u then 1 else -1
  let n : ℚ := p.num
  let m : ℚ := p.den
  let k₀ : ℚ := f₀.num
  let l₀ : ℚ := f₀.den
  let k₁ : ℚ := f₁.num
  let l₁ : ℚ := f₁.den
  let dr : ℚ := d
  let v₀ : ℚ := CorrectedCellsBands.cross b (texV2 f₀)
  let v₁ : ℚ := CorrectedCellsBands.cross q (texV2 f₁)
  let x₀ : ℚ := (b.1 : ℚ) - (b.2 : ℚ)
  let x₁ : ℚ := (q.1 : ℚ) - (q.2 : ℚ)
  have hu : ¬ IsBase u := CorrectedLDisjoint.not_base_snoc v Digit.one hv
  have hp := SiteScope.proper_of_not_base u hu
  have hden := nonbase_denominator_bounds v hv
  have hreg : (regsAt u).2 = some v := by
    simpa [u] using congrArg Prod.snd (ConnectedAltL.regs_snoc_one v)
  have heven : (parentsAt u).even = f₀ :=
    (WeakStepAssembly.regsAt_parents u).2 v hreg
  have hstepZ : f₁.den = f₀.den + 2 * p.den := by
    dsimp only [f₁, fracEven, Parents.current, Parents.combine]
    rw [heven]
    dsimp only [p]
    ring
  have hsign := even_register_farey_sign v
  have he₀Z : f₀.den * p.num - f₀.num * p.den = d := hsign.1
  have he₁Z : f₁.den * p.num - f₁.num * p.den = d := hsign.2
  have hn : 1 ≤ n := by dsimp [n, p]; exact_mod_cast hden.2.2.1
  have hm : 5 ≤ m := by dsimp [m, p]; exact_mod_cast hden.2.2.2.1
  have hnm : n ≤ m := by dsimp [n, m, p]; exact_mod_cast (le_of_lt hp.2.1)
  have hf₀ := SiteHullEven.curE_pos_lt v
  change 0 < f₀.num ∧ f₀.num < f₀.den at hf₀
  have hf₁ := SiteHullEven.curE_pos_lt u
  change 0 < f₁.num ∧ f₁.num < f₁.den at hf₁
  have hk₀ : 0 ≤ k₀ := by dsimp [k₀]; exact_mod_cast (le_of_lt hf₀.1)
  have hk₀l : k₀ ≤ l₀ := by dsimp [k₀, l₀]; exact_mod_cast (le_of_lt hf₀.2)
  have hk₁ : 0 ≤ k₁ := by dsimp [k₁]; exact_mod_cast (le_of_lt hf₁.1)
  have hk₁l : k₁ ≤ l₁ := by dsimp [k₁, l₁]; exact_mod_cast (le_of_lt hf₁.2)
  have hl₀ : 7 ≤ l₀ := by dsimp [l₀, f₀]; exact_mod_cast hden.2.2.2.2.1
  have hl₁Z : 7 ≤ f₁.den := by
    have h₀ : 7 ≤ f₀.den := hden.2.2.2.2.1
    have hmZ : 5 ≤ p.den := hden.2.2.2.1
    omega
  have hl₁ : 7 ≤ l₁ := by dsimp [l₁]; exact_mod_cast hl₁Z
  have hstep : l₁ = l₀ + 2 * m := by dsimp [l₁, l₀, m]; exact_mod_cast hstepZ
  have he : 3 ≤ 2 * m - l₀ := by
    have h : 3 ≤ 2 * p.den - f₀.den := by
      rw [hden.2.2.2.2.2]
      exact hden.2.1
    dsimp [m, l₀]
    exact_mod_cast h
  have hdlo : -1 ≤ dr := by
    dsimp [dr, d]
    cases W1Odd u <;> simp
  have hdhi : dr ≤ 1 := by
    dsimp [dr, d]
    cases W1Odd u <;> simp
  have he₀ : l₀ * n - k₀ * m = dr := by dsimp [l₀, n, k₀, m, dr]; exact_mod_cast he₀Z
  have he₁ : l₁ * n - k₁ * m = dr := by dsimp [l₁, n, k₁, m, dr]; exact_mod_cast he₁Z
  have hb' := even_site_rational_bounds v b hb
  have hq' := even_site_rational_bounds u q hq
  change -max 0 (l₀ - 3 * k₀) ≤ v₀ ∧
      v₀ ≤ (l₀ ^ 2 + 2 * l₀ * k₀ - k₀ ^ 2) + max (2 * k₀) (l₀ - k₀) ∧
      -2 * l₀ - 1 ≤ x₀ ∧ x₀ ≤ l₀ + 6 at hb'
  change -max 0 (l₁ - 3 * k₁) ≤ v₁ ∧
      v₁ ≤ (l₁ ^ 2 + 2 * l₁ * k₁ - k₁ ^ 2) + max (2 * k₁) (l₁ - k₁) ∧
      -2 * l₁ - 1 ≤ x₁ ∧ x₁ ≤ l₁ + 6 at hq'
  have hcmp := uniform_two_site_separation n m k₀ l₀ k₁ l₁ dr v₀ v₁ x₀ x₁
    hn hm hnm hk₀ hk₀l hk₁ hk₁l hl₀ hl₁ hstep he hdlo hdhi he₀ he₁
    hb'.1 hb'.2.1 hq'.1 hq'.2.1 hb'.2.2.1 hb'.2.2.2 hq'.2.2.1 hq'.2.2.2
  have hBz := farey_projection p.num p.den f₀.num f₀.den b
  have hQz := farey_projection p.num p.den f₁.num f₁.den q
  rw [he₀Z] at hBz
  rw [he₁Z] at hQz
  have hBr : l₀ * (CorrectedCellsBands.cross b (vP2 u) : ℚ) = m * v₀ + dr * x₀ := by
    dsimp [l₀, m, v₀, dr, x₀, f₀, p, vP2, texV2] at ⊢
    exact_mod_cast hBz
  have hQr : l₁ * (CorrectedCellsBands.cross q (vP2 u) : ℚ) = m * v₁ + dr * x₁ := by
    dsimp [l₁, m, v₁, dr, x₁, f₁, p, vP2, texV2] at ⊢
    exact_mod_cast hQz
  have hl₀pos : 0 < l₀ := by linarith
  have hl₁pos : 0 < l₁ := by linarith
  have hB : (CorrectedCellsBands.cross b (vP2 u) : ℚ) =
      (m / l₀) * v₀ + dr * (x₀ / l₀) := by
    field_simp [ne_of_gt hl₀pos]
    nlinarith only [hBr]
  have hQ : (CorrectedCellsBands.cross q (vP2 u) : ℚ) =
      (m / l₁) * v₁ + dr * (x₁ / l₁) := by
    field_simp [ne_of_gt hl₁pos]
    nlinarith only [hQr]
  have hF : (CorrectedCellsBands.cross (vP1 u) (vP2 u) : ℚ) =
      2 * (m ^ 2 + 2 * m * n - n ^ 2) := by
    simp only [vP1, vP2, texV1Odd, texV2, CorrectedCellsBands.cross,
      Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    dsimp [m, n, p]
    ring
  have hF₀ : (CorrectedCellsBands.cross (vP1 u + q) (vP2 u) : ℚ) =
      (CorrectedCellsBands.cross (vP1 u) (vP2 u) : ℚ) +
        (CorrectedCellsBands.cross q (vP2 u) : ℚ) := by
    simp only [CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add,
      Int.cast_sub, Int.cast_add, Int.cast_mul]
    ring
  have hF₁ : (CorrectedCellsBands.cross (vP1 u + vP1 u + b) (vP2 u) : ℚ) =
      2 * (CorrectedCellsBands.cross (vP1 u) (vP2 u) : ℚ) +
        (CorrectedCellsBands.cross b (vP2 u) : ℚ) := by
    simp only [CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add,
      Int.cast_sub, Int.cast_add, Int.cast_mul]
    ring
  constructor
  · have h : (CorrectedCellsBands.cross b (vP2 u) : ℚ) <
        (CorrectedCellsBands.cross (vP1 u + q) (vP2 u) : ℚ) := by
      rw [hF₀, hF, hB, hQ]
      exact hcmp.1
    exact_mod_cast h
  · have h : (CorrectedCellsBands.cross q (vP2 u) : ℚ) <
        (CorrectedCellsBands.cross (vP1 u + vP1 u + b) (vP2 u) : ℚ) := by
      rw [hF₁, hF, hQ, hB]
      nlinarith only [hcmp.2]
    exact_mod_cast h

/-- The inherited bridge and the alternate opposite even tile are disjoint
at every nonbase exit by one. -/
theorem bridge_opposite_disjoint (v : Word) (hv : ¬ IsBase v) :
    let u := v ++ [Digit.one]
    ∀ z : Site,
      z - (CorrectedHeadColumn.evenOff u true true + TileHalfTurnL.eBridgePos u true) ∈ evenTile v →
      z - CorrectedLQ.offQ (u ++ [Digit.three]) false ∈ evenTile u → False := by
  apply LOppAltZeroBridge.disjoint_of_transverse_inequalities v
  dsimp only
  cases W1Odd (v ++ [Digit.one])
  · simp only [Bool.false_eq_true, if_false]
    intro b hb q hq
    exact (actual_site_separation v hv b q hb hq).1
  · simp only [if_true]
    intro b hb q hq
    exact (actual_site_separation v hv b q hb hq).2

end FLatticePaper.Tiles.LOppAltZeroBridgeAssembly
