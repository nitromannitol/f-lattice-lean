import FLatticePaper.Section9.AltEvenStrip
import FLatticePaper.Tiles.CommonExtensionFamily

/-! # Far translates of the even alternate tile

Only the translates of the even alternate tile of a non-base word by `0`, `±v₁` and by `p.1 v₁ ± v₂` meet it. The translates with
`|p.2| ≥ 2` are excluded by the range of `s = cross a z` (width less than twice the step `T`), and the translates `p.1 v₁` with
`|p.1| ≥ 2` by the range of `r = cross z b` (width less than twice the step `m`). -/

namespace FLatticePaper.Section9.AltEvenStrip

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily LCorrecProps CorrectedCellsBands StandardClause
open FLatticePaper.Tiles.CommonExtFamily (vP)

/-- The coordinates of the parent vectors of a non-base word, with the facts on the parent fractions. -/
private theorem farAtoms (w : Word) (hw : ¬ Standard.IsBase w) :
    ∃ np dp nq dq ε : ℤ, 0 < np ∧ np < dp ∧ 0 < nq ∧ nq < dq ∧ (np + dp) % 2 = 1 ∧ (nq + dq) % 2 = 0 ∧
      (ε = 1 ∨ ε = -1) ∧ np * dq - nq * dp = ε ∧ (parentsAt w).odd.det (parentsAt w).even = ε ∧
      vP1 w = (2 * dp, 2 * np) ∧ vQ1 w = (dq, nq) ∧ vP2 w = (np - dp, np + dp) ∧
      vQ2 w = (nq - dq, nq + dq) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := AltPieces.parents_facts hw
  refine ⟨(parentsAt w).odd.num, (parentsAt w).odd.den, (parentsAt w).even.num, (parentsAt w).even.den,
    (if phase w = 1 then 1 else -1), h1, h2, h3, h4, h5, h6, ?_, h7, h7, rfl, rfl, rfl, rfl⟩
  split_ifs <;> simp

/-- Abstract form of the exclusion by the `s`-range. -/
private theorem far_s_contra (lo hi T s s' q : ℤ) (hT : 0 < T) (hw : hi - lo < 2 * T)
    (hy : lo ≤ s ∧ s ≤ hi) (hy' : lo ≤ s' ∧ s' ≤ hi) (hd : s' = s + q * T) (hq : 2 ≤ q ∨ q ≤ -2) : False := by
  rcases hq with hq | hq
  · nlinarith [mul_nonneg (sub_nonneg.2 hq) hT.le]
  · nlinarith [mul_nonneg (sub_nonneg.2 hq) hT.le]

/-- Abstract form of the exclusion by the `r`-range. -/
private theorem far_r_contra (rl rh ρ m L ry ry' k : ℤ) (hm : 0 < m)
    (hy : (rl ≤ ry ∧ ry ≤ rh) ∨ (rl + ρ ≤ ry ∧ ry ≤ rh + ρ))
    (hy' : (rl ≤ ry' ∧ ry' ≤ rh) ∨ (rl + ρ ≤ ry' ∧ ry' ≤ rh + ρ))
    (hd : ry' = ry + k * m) (hw : rh - rl ≤ m + L) (h1 : L + ρ < m) (h2 : L - ρ < m)
    (hk : 2 ≤ k ∨ k ≤ -2) : False := by
  have hk1 : 2 * m ≤ k * m ∨ k * m ≤ -2 * m := by
    rcases hk with hk | hk
    · left; nlinarith
    · right; nlinarith
  rcases hy with hy | hy <;> rcases hy' with hy' | hy' <;> rcases hk1 with hk1 | hk1 <;> linarith

/-- The `r`-range of the even alternate tile: one row of `allowances`, for the strip and for its translate by the gap. -/
private theorem r_range_aux (a b g z : Site) (hpar : (g.1 + g.2) % 2 = 0)
    (h : Band a b 0 0 z ∨ Band a b 0 0 (z - g)) :
    ((allowances a b (oddSite z)).2.2.1 ≤ cross z b ∧ cross z b ≤ (allowances a b (oddSite z)).2.2.2) ∨
    ((allowances a b (oddSite z)).2.2.1 + cross g b ≤ cross z b ∧
      cross z b ≤ (allowances a b (oddSite z)).2.2.2 + cross g b) := by
  have hcz : cross (z - g) b = cross z b - cross g b := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
  rcases h with h | h
  · rw [band_iff_row] at h
    exact Or.inl ⟨h.2.2.1, h.2.2.2⟩
  · rw [band_iff_row, oddSite_sub_even z g hpar, hcz] at h
    right
    constructor <;> linarith [h.2.2.1, h.2.2.2]

/-- The width of one row of `r`-allowances and the gap, against the step `m`. -/
private theorem r_width (w : Word) (hw : ¬ Standard.IsBase w) :
    ∃ L : ℤ, 0 < cross (vP1 w + vQ1 w) (vP2 w + vQ2 w) ∧
      (∀ o : Bool, (allowances (vP1 w + vQ1 w) (vP2 w + vQ2 w) o).2.2.2 -
        (allowances (vP1 w + vQ1 w) (vP2 w + vQ2 w) o).2.2.1 ≤ cross (vP1 w + vQ1 w) (vP2 w + vQ2 w) + L) ∧
      L + cross (vP2 w + (parentsAt w).odd.det (parentsAt w).even • vQ1 w) (vP2 w + vQ2 w) <
        cross (vP1 w + vQ1 w) (vP2 w + vQ2 w) ∧
      L - cross (vP2 w + (parentsAt w).odd.det (parentsAt w).even • vQ1 w) (vP2 w + vQ2 w) <
        cross (vP1 w + vQ1 w) (vP2 w + vQ2 w) := by
  obtain ⟨np, dp, nq, dq, ε, h1, h2, h3, h4, hp, hq, hε, hdet, hdet', e1, e2, e3, e4⟩ := farAtoms w hw
  rw [hdet', e1, e2, e3, e4]
  refine ⟨3 * (dp + dq + np + nq), ?_, ?_, ?_, ?_⟩
  · simp only [cross, Prod.mk_add_mk]
    nlinarith [mul_pos h1 h3, mul_pos (sub_pos.2 h2) h3, mul_pos h1 (sub_pos.2 h4),
      mul_pos (sub_pos.2 h2) (sub_pos.2 h4), mul_pos h1 h1, mul_pos (sub_pos.2 h2) h1,
      mul_pos (sub_pos.2 h2) (sub_pos.2 h2)]
  · intro o
    cases o <;> simp only [allowances, probe, cross, mulI, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.fst_add,
      Prod.snd_add, Bool.not_true, Bool.not_false, if_true] <;>
      (try split_ifs) <;> nlinarith [h1, h2, h3, h4]
  · simp only [cross, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul]
    rcases hε with rfl | rfl <;>
    nlinarith [mul_pos h1 h3, mul_pos (sub_pos.2 h2) h3, mul_pos h1 (sub_pos.2 h4),
      mul_pos (sub_pos.2 h2) (sub_pos.2 h4), mul_pos h1 h1, mul_pos (sub_pos.2 h2) h1,
      mul_pos (sub_pos.2 h2) (sub_pos.2 h2)]
  · simp only [cross, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul]
    rcases hε with rfl | rfl <;>
    nlinarith [mul_pos h1 h3, mul_pos (sub_pos.2 h2) h3, mul_pos h1 (sub_pos.2 h4),
      mul_pos (sub_pos.2 h2) (sub_pos.2 h4), mul_pos h1 h1, mul_pos (sub_pos.2 h2) h1,
      mul_pos (sub_pos.2 h2) (sub_pos.2 h2)]

/-- The step along the second side is positive. -/
private theorem step_pos (w : Word) (hw : ¬ Standard.IsBase w) :
    0 < cross (vP1 w + vQ1 w) (texV2 (fracEven w)) := by
  obtain ⟨np, dp, nq, dq, ε, h1, h2, h3, h4, -, -, -, -, -, e1, e2, e3, e4⟩ := farAtoms w hw
  rw [texV2_fracEven, e1, e2, e3, e4]
  have hN : 0 < 2 * np + nq := by omega
  have hD : 2 * np + nq < 2 * dp + dq := by omega
  simp only [cross, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul]
  nlinarith [mul_pos hN (sub_pos.2 hD), mul_pos hN hN, hN, hD]

/-- The lattice vectors have even coordinate sum. -/
private theorem lattice_parity (w : Word) (hw : ¬ Standard.IsBase w) (p : ℤ × ℤ) :
    ((vP (vP1 w + vQ1 w) (texV2 (fracEven w)) p).1 + (vP (vP1 w + vQ1 w) (texV2 (fracEven w)) p).2) % 2 = 0 := by
  obtain ⟨np, dp, nq, dq, ε, h1, h2, h3, h4, hp, hq, -, -, -, e1, e2, e3, e4⟩ := farAtoms w hw
  rw [texV2_fracEven, e1, e2, e3, e4]
  simp only [vP, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul]
  obtain ⟨c, hc⟩ : ∃ c, nq + dq = 2 * c := ⟨(nq + dq) / 2, by omega⟩
  apply Int.emod_eq_zero_of_dvd
  exact ⟨p.1 * (dp + np + c) + p.2 * (2 * np + nq), by linear_combination p.1 * hc⟩

/-- The gap has even coordinate sum. -/
private theorem gap_parity (w : Word) (hw : ¬ Standard.IsBase w) :
    ((vP2 w + (parentsAt w).odd.det (parentsAt w).even • vQ1 w).1 +
      (vP2 w + (parentsAt w).odd.det (parentsAt w).even • vQ1 w).2) % 2 = 0 := by
  obtain ⟨np, dp, nq, dq, ε, h1, h2, h3, h4, hp, hq, hε, -, hdet', e1, e2, e3, e4⟩ := farAtoms w hw
  rw [hdet', e3, e2]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul]
  rcases hε with rfl | rfl <;> omega

/-- Only the translates by `0`, `±v1` and by `p.1 v1 ± v2` meet the even alternate tile of a non-base word. -/
theorem altEven_far (w : Word) (hw : ¬ Standard.IsBase w) :
    ∀ y ∈ (↑(SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w) : Set (ℤ × ℤ)),
      ∀ p : ℤ × ℤ,
      y + vP (texV1Even (fracEven w)) (texV2 (fracEven w)) p ∈
        (↑(SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w) : Set (ℤ × ℤ)) →
      (p.2 = 0 ∧ (p.1 = 0 ∨ p.1 = 1 ∨ p.1 = -1)) ∨ p.2 = 1 ∨ p.2 = -1 := by
  intro y hy p hyp
  rw [Finset.mem_coe] at hy hyp
  rw [texV1Even_fracEven] at hyp
  by_contra hcon
  have hoy : oddSite (y + vP (vP1 w + vQ1 w) (texV2 (fracEven w)) p) = oddSite y :=
    oddSite_add_even _ _ (lattice_parity w hw p)
  by_cases h2 : 2 ≤ p.2 ∨ p.2 ≤ -2
  · obtain ⟨hs1, hs2⟩ := altEven_s_range w hw y hy
    obtain ⟨ht1, ht2⟩ := altEven_s_range w hw _ hyp
    rw [hoy] at ht1 ht2
    have hb := probe_bounds w hw (oddSite y)
    refine far_s_contra _ _ _ _ _ p.2 (step_pos w hw) ?_ ⟨hs1, hs2⟩ ⟨ht1, ht2⟩ ?_ h2
    · linarith [hb.2.2]
    · simp only [vP, cross, Prod.fst_add, Prod.snd_add]
      ring
  · have h0 : p.2 = 0 := by omega
    have hk : 2 ≤ p.1 ∨ p.1 ≤ -2 := by omega
    obtain ⟨L, hm, hwid, hL1, hL2⟩ := r_width w hw
    have hy1 := r_range_aux _ _ _ _ (gap_parity w hw) ((altEven_mem_iff w hw y).1 hy)
    have hy2 := r_range_aux _ _ _ _ (gap_parity w hw) ((altEven_mem_iff w hw _).1 hyp)
    rw [hoy] at hy2
    refine far_r_contra _ _ _ _ L _ _ p.1 hm hy1 hy2 ?_ (hwid _) hL1 hL2 hk
    simp only [vP, cross, Prod.fst_add, Prod.snd_add, h0]
    ring

end FLatticePaper.Section9.AltEvenStrip
