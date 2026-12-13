import FLatticePaper.Tiles.CorrectedLQOppStd2BaseFrame
import FLatticePaper.Tiles.CorrectedLQOppThreeBaseBounds
import FLatticePaper.Tiles.CorrectedLQThreesHeadBounds

/-! # Base bounds after a two following threes

The odd register and alternate head come from the nonempty word of threes.
The original even register is the staircase at the preceding word of threes.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppStd2ThreeBounds

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily LCorrecProps

/-- The lower CorrectedCellsBands.transverse bound of the odd base tile from the parity probes. -/
theorem odd_transverse_lower (m : ℕ) (hm : 1 ≤ m) (z : Site)
    (hz : z ∈ oddTile (List.replicate m Digit.three)) :
    let d : ℤ := 2 * m + 2
    3 - d ≤ CorrectedCellsBands.cross z ((1 - d, d + 1) : Site) := by
  dsimp only
  let d : ℤ := 2 * m + 2
  have hd : 4 ≤ d := by dsimp only [d]; omega
  have hA : texV1Odd (SiteInduction.curO (List.replicate m Digit.three)) = ((2 * d, 2) : Site) := by
    change texV1Odd ((parentsAt (List.replicate m Digit.three)).current .odd) = _
    rw [SiteBase.curO_rep_three]
    apply Prod.ext <;> simp [d, texV1Odd]
  have hB : texV2 (SiteInduction.curO (List.replicate m Digit.three)) = ((1 - d, d + 1) : Site) := by
    change texV2 ((parentsAt (List.replicate m Digit.three)).current .odd) = _
    rw [SiteBase.curO_rep_three]
    apply Prod.ext
    · rfl
    · change 1 + d = d + 1
      exact add_comm _ _
  have hb := (CorrectedCellsBands.odd_band (List.replicate m Digit.three) z).mp hz
  rw [hA, hB] at hb
  simp only [CorrectedCellsBands.Band, CorrectedCellsBands.allowances, Nat.cast_zero, zero_mul, add_zero] at hb
  change 3 - d ≤ CorrectedCellsBands.cross z ((1 - d, d + 1) : Site)
  have h := hb.2.2.1
  simp only [CorrectedCellsBands.transverse] at h
  rw [show -(1 - d) = d - 1 by omega] at h
  have hsector : ¬ 3 * (d - 1) ≤ d + 1 := by omega
  cases ho : CorrectedCellsBands.oddSite z
  · have hz' : 0 ≤ CorrectedCellsBands.cross z ((1 - d, d + 1) : Site) := by
      simpa [CorrectedCellsBands.probe, ho, mulI, CorrectedCellsBands.cross] using h
    omega
  · simp [CorrectedCellsBands.probe, ho, hsector, mulI, CorrectedCellsBands.cross] at h
    simp only [CorrectedCellsBands.cross]
    omega

/-- Coordinates of the original even register, written at index `m + 1`. -/
theorem even_base_coordinates (m : ℕ) (z : Site)
    (hz : z ∈ evenTile (List.replicate m Digit.three)) :
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    3 - d ≤ z.1 ∧ z.1 ≤ d - 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ d := by
  dsimp only
  rw [SiteBase.evenTile_rep_three, mem_stairF (by omega)] at hz
  obtain ⟨a, b⟩ := z
  simp only at hz ⊢
  rcases hz with h | h | h <;> push_cast at * <;> omega

/-- The original even register has lower CorrectedCellsBands.transverse and upper horizontal bounds. -/
theorem even_base_determinants (m : ℕ) (z : Site)
    (hz : z ∈ evenTile (List.replicate m Digit.three)) :
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    (3 - d) * (d + 1) ≤ CorrectedCellsBands.cross z ((1 - d, d + 1) : Site) ∧
      CorrectedCellsBands.cross ((2 * d, 2) : Site) z ≤ 2 * d ^ 2 + 2 * d - 6 ∧
      CorrectedCellsBands.cross z ((1 - d, d + 1) : Site) ≤ 2 * d ^ 2 - d - 1 := by
  dsimp only
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  have hd : 4 ≤ d := by dsimp only [d]; omega
  have hc := even_base_coordinates m z hz
  change 3 - d ≤ z.1 ∧ z.1 ≤ d - 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ d at hc
  obtain ⟨ha, ha', hb, hb'⟩ := hc
  have h₁ := mul_le_mul_of_nonneg_left ha (show 0 ≤ d + 1 by omega)
  have h₂ := mul_nonneg (show 0 ≤ d - 1 by omega) hb
  have h₃ := mul_le_mul_of_nonneg_left hb' (show 0 ≤ 2 * d by omega)
  have h₄ := mul_le_mul_of_nonneg_left ha' (show 0 ≤ d + 1 by omega)
  have h₅ := mul_le_mul_of_nonneg_left hb' (show 0 ≤ d - 1 by omega)
  simp only [CorrectedCellsBands.cross]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- The alternate head obeys uniform upper CorrectedCellsBands.transverse and horizontal bounds. -/
theorem head_determinants (d a b : ℤ) (hd : 4 ≤ d)
    (hz : (a, b) ∈ shift (PaperAltBase.ladderAltF d) (1, 1)) :
    a ≤ 2 * d - 1 ∧
      (d - 1) * (a + b) + 2 * a ≤ 2 * d ^ 2 + 5 * d - 5 ∧
      2 * d * b - 2 * a ≤ 2 * d ^ 2 + 8 * d - 4 := by
  have hc := CorrectedLQThreesHeadBounds.ladder_bounds d a b hd hz
  obtain ⟨ha, ha', _, hb', _, _, _, _⟩ := hc
  have ht : (d - 1) * (a + b) + 2 * a ≤ 2 * d ^ 2 + 5 * d - 5 := by
    by_cases htop : (a, b) = (d + 1, d + 3)
    · simp only [Prod.mk.injEq] at htop
      obtain ⟨rfl, rfl⟩ := htop
      nlinarith
    · exact CorrectedLQThreesHeadBounds.ladder_cross_upper d a b hd hz htop
  have hmul := mul_le_mul_of_nonneg_left hb' (show 0 ≤ 2 * d by omega)
  exact ⟨ha', ht, by nlinarith⟩

end FLatticePaper.Tiles.CorrectedLQOppStd2ThreeBounds
