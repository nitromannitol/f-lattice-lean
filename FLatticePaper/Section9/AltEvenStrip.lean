import FLatticePaper.Tiles.CorrectedAlternateRecursion
import FLatticePaper.Tiles.CorrectedAlternateFirstExits
import FLatticePaper.Tiles.MixedOrientedCoverage
import FLatticePaper.Tiles.AltItem4Tools
import FLatticePaper.Section9.Words

/-! # The strip description of the even alternate tile

For a non-base word the even alternate tile is the strip `K` of the corrected-cell description together with its translate by the
gap. Both pieces are described by the four tests of one row of `allowances`, and the gap and the strip sides have even coordinate
sum, so the same row serves both. This gives the range of the coordinate `s = cross a z` along the common side `a = v_{p,1} + v_{q,1}`:
it lies between `-σ` and `T - (D + N) + σ - 2`, where `σ` is the probe term. -/

namespace FLatticePaper.Section9.AltEvenStrip

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily LCorrecProps CorrectedCellsBands StandardClause

/-- The even alternate tile of a non-base word is the strip `K` and its translate by the gap. -/
theorem altEven_mem_iff (w : Word) (hw : ¬ Standard.IsBase w) (z : Site) :
    z ∈ SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w ↔
      Band (vP1 w + vQ1 w) (vP2 w + vQ2 w) 0 0 z ∨
      Band (vP1 w + vQ1 w) (vP2 w + vQ2 w) 0 0
        (z - (vP2 w + (parentsAt w).odd.det (parentsAt w).even • vQ1 w)) := by
  have h := CorrectedAlternateRecursion.all_words CorrectedAlternateFirstExits.first
    MixedOrientedCoverage.mixed w hw true
  have := h z
  simpa [CorrectedAlternatePolygons.MixedAt, altEvenT] using this

theorem texV1Even_fracEven (w : Word) : texV1Even (fracEven w) = vP1 w + vQ1 w := by
  ext <;> simp [texV1Even, vP1, vQ1, texV1Odd, fracEven, Parents.current, Parents.combine]

theorem texV2_fracEven (w : Word) : texV2 (fracEven w) = (2 : ℤ) • vP2 w + vQ2 w := by
  ext <;> simp [texV2, vP2, vQ2, fracEven, Parents.current, Parents.combine] <;> ring

theorem oddSite_add_even (z ℓ : Site) (h : (ℓ.1 + ℓ.2) % 2 = 0) : oddSite (z + ℓ) = oddSite z := by
  unfold oddSite
  have : ((z + ℓ).1 + (z + ℓ).2) % 2 = (z.1 + z.2) % 2 := by
    simp only [Prod.fst_add, Prod.snd_add]; omega
  rw [this]

theorem oddSite_sub_even (z ℓ : Site) (h : (ℓ.1 + ℓ.2) % 2 = 0) : oddSite (z - ℓ) = oddSite z := by
  unfold oddSite
  have : ((z - ℓ).1 + (z - ℓ).2) % 2 = (z.1 + z.2) % 2 := by
    simp only [Prod.fst_sub, Prod.snd_sub]; omega
  rw [this]

/-- `Band` at lengthening `0` is the four tests of one `allowances` row. -/
theorem band_iff_row (a b z : Site) : Band a b 0 0 z ↔
    (allowances a b (oddSite z)).1 ≤ cross a z ∧ cross a z ≤ (allowances a b (oddSite z)).2.1 ∧
    (allowances a b (oddSite z)).2.2.1 ≤ cross z b ∧ cross z b ≤ (allowances a b (oddSite z)).2.2.2 := by
  simp [Band]

/-- The coordinates of the parent vectors of a non-base word, with the facts on the parent fractions. -/
private theorem atoms (w : Word) (hw : ¬ Standard.IsBase w) :
    ∃ np dp nq dq ε : ℤ, 0 < np ∧ np < dp ∧ 0 < nq ∧ nq < dq ∧ (np + dp) % 2 = 1 ∧ (nq + dq) % 2 = 0 ∧
      (ε = 1 ∨ ε = -1) ∧ np * dq - nq * dp = ε ∧ (parentsAt w).odd.det (parentsAt w).even = ε ∧
      vP1 w = (2 * dp, 2 * np) ∧ vQ1 w = (dq, nq) ∧ vP2 w = (np - dp, np + dp) ∧
      vQ2 w = (nq - dq, nq + dq) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := AltPieces.parents_facts hw
  refine ⟨(parentsAt w).odd.num, (parentsAt w).odd.den, (parentsAt w).even.num, (parentsAt w).even.den,
    (if phase w = 1 then 1 else -1), h1, h2, h3, h4, h5, h6, ?_, h7, h7, rfl, rfl, rfl, rfl⟩
  split_ifs <;> simp

/-- The row of `allowances` used by the strip: the upper allowance of the first test. -/
private theorem allowances_upper (a b : Site) (o : Bool) :
    (allowances a b o).2.1 = cross a b - (a.1 + a.2) + cross a (probe a o) := by
  simp only [allowances, cross, Prod.fst_add, Prod.snd_add]
  ring

private theorem allowances_lower (a b : Site) (o : Bool) :
    (allowances a b o).1 = -cross a (probe a o) := rfl

/-- The abstract form of the s-range. -/
private theorem s_range_aux (a b g z : Site) (T κ : ℤ) (hg : cross a g + 2 = κ) (hκ : 2 ≤ κ)
    (hb : cross a b + κ = T) (hpar : (g.1 + g.2) % 2 = 0)
    (h : Band a b 0 0 z ∨ Band a b 0 0 (z - g)) :
    -cross a (probe a (oddSite z)) ≤ cross a z ∧
      cross a z ≤ T - (a.1 + a.2) + cross a (probe a (oddSite z)) - 2 := by
  have hcz : cross a (z - g) = cross a z - cross a g := by simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
  rcases h with h | h
  · rw [band_iff_row, allowances_lower, allowances_upper] at h
    constructor <;> linarith [h.1, h.2.1]
  · rw [band_iff_row, oddSite_sub_even z g hpar, allowances_lower, allowances_upper] at h
    rw [hcz] at h
    constructor <;> linarith [h.1, h.2.1]

/-- The probe term: `0 < σ ≤ D + N` and `2σ - (D + N) - 2 < T`, for both parities. -/
theorem probe_bounds (w : Word) (hw : ¬ Standard.IsBase w) (o : Bool) :
    0 < cross (vP1 w + vQ1 w) (probe (vP1 w + vQ1 w) o) ∧
    cross (vP1 w + vQ1 w) (probe (vP1 w + vQ1 w) o) ≤ (vP1 w + vQ1 w).1 + (vP1 w + vQ1 w).2 ∧
    2 * cross (vP1 w + vQ1 w) (probe (vP1 w + vQ1 w) o) - ((vP1 w + vQ1 w).1 + (vP1 w + vQ1 w).2) - 2 <
      cross (vP1 w + vQ1 w) (texV2 (fracEven w)) := by
  obtain ⟨np, dp, nq, dq, ε, h1, h2, h3, h4, -, -, -, -, -, e1, e2, e3, e4⟩ := atoms w hw
  rw [texV2_fracEven, e1, e2, e3, e4]
  have hN : 0 < 2 * np + nq := by omega
  have hD : 2 * np + nq < 2 * dp + dq := by omega
  cases o <;> simp only [probe, cross, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul] <;> split_ifs <;>
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_pos hN (sub_pos.2 hD), mul_pos hN hN, hN, hD]

/-- **Lemma S.** The s-range of the even alternate tile. -/
theorem altEven_s_range (w : Word) (hw : ¬ Standard.IsBase w) (z : Site)
    (hz : z ∈ SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w) :
    -cross (vP1 w + vQ1 w) (probe (vP1 w + vQ1 w) (oddSite z)) ≤ cross (vP1 w + vQ1 w) z ∧
    cross (vP1 w + vQ1 w) z ≤ cross (vP1 w + vQ1 w) (texV2 (fracEven w)) - ((vP1 w + vQ1 w).1 + (vP1 w + vQ1 w).2) +
      cross (vP1 w + vQ1 w) (probe (vP1 w + vQ1 w) (oddSite z)) - 2 := by
  rw [altEven_mem_iff w hw] at hz
  obtain ⟨np, dp, nq, dq, ε, h1, h2, h3, h4, hp, hq, hε, hdet, hdet', e1, e2, e3, e4⟩ := atoms w hw
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine s_range_aux _ _ (vP2 w + (parentsAt w).odd.det (parentsAt w).even • vQ1 w) z
    (cross (vP1 w + vQ1 w) (texV2 (fracEven w))) (cross (vP1 w + vQ1 w) (vP2 w)) ?_ ?_ ?_ ?_ hz
  · rw [hdet', e1, e2, e3]
    simp only [cross, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul]
    linear_combination (-2 * ε) * hdet + (-2) * hε2
  · rw [e1, e2, e3]
    simp only [cross, Prod.mk_add_mk]
    nlinarith [mul_pos h1 h3, mul_pos (sub_pos.2 h2) h3, mul_pos h1 (sub_pos.2 h4),
      mul_pos (sub_pos.2 h2) (sub_pos.2 h4), mul_pos h1 h1, mul_pos (sub_pos.2 h2) h1,
      mul_pos (sub_pos.2 h2) (sub_pos.2 h2)]
  · rw [texV2_fracEven, e1, e2, e3, e4]
    simp only [cross, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul]
    ring
  · rw [hdet', e3, e2]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul]
    rcases hε with rfl | rfl <;> omega

end FLatticePaper.Section9.AltEvenStrip
