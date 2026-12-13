import FLatticePaper.Tiles.LDisjointBase

/-! # Bounds for the alternate head over a base word of threes

The shifted ladder has a single exceptional top vertex. The coordinate and
strip bounds below retain that vertex explicitly for use in head containments.
-/

namespace FLatticePaper.Tiles.CorrectedLQThreesHeadBounds

open FLatticePaper.Farey FLatticePaper.Tiles
open Standard LCorrecProps LDisjointBase

/-- Coordinate bounds and the exceptional vertices of a shifted alternate ladder. -/
theorem ladder_bounds (d a b : ℤ) (hd : 4 ≤ d)
    (hz : (a, b) ∈ shift (PaperAltBase.ladderAltF d) (1, 1)) :
    2 - d ≤ a ∧ a ≤ 2 * d - 1 ∧ 0 ≤ b ∧ b ≤ d + 3 ∧
      0 ≤ a + b ∧ (d + 2 ≤ b → 1 ≤ a) ∧
      ((a, b) ≠ (d + 1, d + 3) → a + b ≤ 2 * d + 3) ∧
      ((a, b) ≠ (0, 0) → 1 ≤ a + b) := by
  rw [mem_shift] at hz
  simp only [PaperAltBase.ladderAltF, PaperAltBase.boxF, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub] at hz
  obtain ⟨_, h, hn⟩ := hz
  simp only [ne_eq, Prod.mk.injEq]
  rcases h with (h | h) | h | h <;> omega

/-- The coordinate bounds for the alternate odd tile of a nonempty word of threes. -/
theorem head_bounds (m : ℕ) (hm : 1 ≤ m) (a b : ℤ)
    (hz : (a, b) ∈ altOddT (threes m)) :
    2 - (2 * (m : ℤ) + 2) ≤ a ∧ a ≤ 2 * (2 * (m : ℤ) + 2) - 1 ∧
      0 ≤ b ∧ b ≤ (2 * (m : ℤ) + 2) + 3 ∧ 0 ≤ a + b ∧
      ((2 * (m : ℤ) + 2) + 2 ≤ b → 1 ≤ a) ∧
      ((a, b) ≠ ((2 * (m : ℤ) + 2) + 1, (2 * (m : ℤ) + 2) + 3) →
        a + b ≤ 2 * (2 * (m : ℤ) + 2) + 3) ∧
      ((a, b) ≠ (0, 0) → 1 ≤ a + b) := by
  rw [head_shape_threes m hm] at hz
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  exact ladder_bounds _ _ _ (by omega) hz

/-- Lower bound for the determinant against the second side of the base head. -/
theorem ladder_cross_lower (d a b : ℤ) (hd : 4 ≤ d)
    (hz : (a, b) ∈ shift (PaperAltBase.ladderAltF d) (1, 1)) :
    3 - d ≤ (d - 1) * (a + b) + 2 * a := by
  obtain ⟨ha, _, _, _, _, _, _, hs⟩ := ladder_bounds d a b hd hz
  by_cases hzero : (a, b) = (0, 0)
  · simp only [Prod.mk.injEq] at hzero
    obtain ⟨rfl, rfl⟩ := hzero
    simp only [add_zero, mul_zero]
    omega
  · have hs' := hs hzero
    have hmul : d - 1 ≤ (d - 1) * (a + b) := by
      nlinarith [mul_nonneg (show 0 ≤ d - 1 by omega) (show 0 ≤ a + b - 1 by omega)]
    omega

/-- Upper determinant bound away from the exceptional top vertex. -/
theorem ladder_cross_upper (d a b : ℤ) (hd : 4 ≤ d)
    (hz : (a, b) ∈ shift (PaperAltBase.ladderAltF d) (1, 1))
    (htop : (a, b) ≠ (d + 1, d + 3)) :
    (d - 1) * (a + b) + 2 * a ≤ 2 * d ^ 2 + 5 * d - 5 := by
  obtain ⟨_, ha, _, _, _, _, hs, _⟩ := ladder_bounds d a b hd hz
  have hmul := mul_le_mul_of_nonneg_left (hs htop) (show 0 ≤ d - 1 by omega)
  nlinarith

/-- The even-parity upper determinant bound improves by one strip. -/
theorem ladder_cross_upper_even (d a b : ℤ) (hd : 4 ≤ d)
    (hz : (a, b) ∈ shift (PaperAltBase.ladderAltF d) (1, 1))
    (htop : (a, b) ≠ (d + 1, d + 3)) (he : (a + b) % 2 = 0) :
    (d - 1) * (a + b) + 2 * a ≤ 2 * d ^ 2 + 4 * d - 4 := by
  obtain ⟨_, ha, _, _, _, _, hs, _⟩ := ladder_bounds d a b hd hz
  have hs' : a + b ≤ 2 * d + 2 := by have := hs htop; omega
  have hmul := mul_le_mul_of_nonneg_left hs' (show 0 ≤ d - 1 by omega)
  nlinarith

end FLatticePaper.Tiles.CorrectedLQThreesHeadBounds
