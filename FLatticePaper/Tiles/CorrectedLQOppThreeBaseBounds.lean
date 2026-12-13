import FLatticePaper.Tiles.SiteBase
import FLatticePaper.Tiles.CorrectedCellsBands

/-! # Bounds for the pure-three registers

The standard odd and even base tiles have simple coordinate and determinant
bounds. These bounds apply before the first exit, including the bridge when
there are no trailing threes.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppThreeBaseBounds

open FLatticePaper.Farey FLatticePaper.Tiles Standard

/-- Coordinates in the standard ladder, including its exceptional top vertex. -/
theorem ladder_coordinates (d a b : ℤ) (hd : 4 ≤ d) (hz : (a, b) ∈ ladderF d) :
    2 - d ≤ a ∧ a ≤ 2 * d ∧ 0 ≤ b ∧ b ≤ d + 2 ∧
      (b = 0 → a ≤ d - 1) ∧ (b = d + 2 → 3 ≤ a) ∧
      ((a, b) ≠ (d + 2, d + 2) → a + b ≤ 2 * d + 3) := by
  rw [mem_ladderF (by omega)] at hz
  simp only at hz
  obtain ⟨h, hn⟩ := hz
  simp only [ne_eq, Prod.mk.injEq]
  rcases h with h | h | h | h <;> omega

/-- Coordinates in the standard staircase of parameter `d + 1`. -/
theorem stair_coordinates (d a b : ℤ) (hd : 4 ≤ d) (hz : (a, b) ∈ stairF (d + 1)) :
    1 - d ≤ a ∧ a ≤ d + 1 ∧ 0 ≤ b ∧ b ≤ d + 2 := by
  rw [mem_stairF (by omega)] at hz
  simp only at hz
  rcases hz with h | h | h <;> omega

/-- Determinant bounds for the standard odd ladder. -/
theorem ladder_determinants (d a b : ℤ) (hd : 4 ≤ d) (hz : (a, b) ∈ ladderF d) :
    -2 * (d + 1) ≤ 2 * d * b - 2 * a ∧
      2 * d * b - 2 * a ≤ 2 * d ^ 2 + 4 * d - 2 ∧
      (d + 1) * a + (d - 1) * b ≤ 2 * d ^ 2 + 5 * d - 3 := by
  obtain ⟨ha, ha', hb, hb', hzero, htoprow, hsum⟩ := ladder_coordinates d a b hd hz
  have hdl : 0 ≤ 2 * d := by omega
  have hgl : -2 * (d + 1) ≤ 2 * d * b - 2 * a := by
    by_cases h : b = 0
    · have := hzero h
      rw [h]
      nlinarith
    · have hb1 : 1 ≤ b := by omega
      have hm := mul_le_mul_of_nonneg_left hb1 hdl
      nlinarith
  have hgu : 2 * d * b - 2 * a ≤ 2 * d ^ 2 + 4 * d - 2 := by
    by_cases h : b ≤ d + 1
    · have hm := mul_le_mul_of_nonneg_left h hdl
      nlinarith
    · have ht : b = d + 2 := by omega
      have ha3 := htoprow ht
      have hm := mul_le_mul_of_nonneg_left hb' hdl
      nlinarith
  have hk : (d + 1) * a + (d - 1) * b ≤ 2 * d ^ 2 + 5 * d - 3 := by
    by_cases htop : (a, b) = (d + 2, d + 2)
    · simp only [Prod.mk.injEq] at htop
      obtain ⟨rfl, rfl⟩ := htop
      nlinarith
    · have hs := hsum htop
      have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ d - 1 by omega)
      nlinarith
  exact ⟨hgl, hgu, hk⟩

/-- Determinant bounds for the original even register. -/
theorem stair_determinants (d a b : ℤ) (hd : 4 ≤ d) (hz : (a, b) ∈ stairF (d + 1)) :
    -2 * (d + 1) ≤ 2 * d * b - 2 * a ∧
      2 * d * b - 2 * a ≤ 2 * d ^ 2 + 6 * d - 2 ∧
      (d + 1) * a + (d - 1) * b ≤ 2 * d ^ 2 + 3 * d - 1 := by
  obtain ⟨ha, ha', hb, hb'⟩ := stair_coordinates d a b hd hz
  have h₁ := mul_nonneg (show 0 ≤ 2 * d by omega) hb
  have h₂ := mul_le_mul_of_nonneg_left hb' (show 0 ≤ 2 * d by omega)
  have h₃ := mul_le_mul_of_nonneg_left ha' (show 0 ≤ d + 1 by omega)
  have h₄ := mul_le_mul_of_nonneg_left hb' (show 0 ≤ d - 1 by omega)
  constructor
  · nlinarith
  constructor <;> nlinarith

/-- Base odd-register bounds in the period directions. -/
theorem odd_base (m : ℕ) (hm : 1 ≤ m) (z : Site)
    (hz : z ∈ oddTile (List.replicate m Digit.three)) :
    let d : ℤ := 2 * m + 2
    let A : Site := (2 * d, 2)
    let B : Site := (1 - d, d + 1)
    2 - d ≤ z.1 ∧ z.1 ≤ 2 * d ∧
      -2 * (d + 1) ≤ CorrectedCellsBands.cross A z ∧ CorrectedCellsBands.cross A z ≤ 2 * d ^ 2 + 4 * d - 2 ∧
      CorrectedCellsBands.cross z B ≤ 2 * d ^ 2 + 5 * d - 3 := by
  dsimp only
  let d : ℤ := 2 * m + 2
  have hd : 4 ≤ d := by dsimp only [d]; omega
  rw [SiteBase.oddTile_rep_three m hm] at hz
  obtain ⟨a, b⟩ := z
  have hc := ladder_coordinates d a b hd hz
  have ht := ladder_determinants d a b hd hz
  simp only [CorrectedCellsBands.cross] at ⊢
  exact ⟨hc.1, hc.2.1, ht.1, ht.2.1, by nlinarith [ht.2.2]⟩

/-- Base even-register bounds in the period directions. -/
theorem even_base (m : ℕ) (hm : 1 ≤ m) (z : Site)
    (hz : z ∈ evenTile (List.replicate m Digit.three)) :
    let d : ℤ := 2 * m + 2
    let A : Site := (2 * d, 2)
    let B : Site := (1 - d, d + 1)
    1 - d ≤ z.1 ∧ z.1 ≤ d + 1 ∧
      -2 * (d + 1) ≤ CorrectedCellsBands.cross A z ∧ CorrectedCellsBands.cross A z ≤ 2 * d ^ 2 + 6 * d - 2 ∧
      CorrectedCellsBands.cross z B ≤ 2 * d ^ 2 + 3 * d - 1 := by
  dsimp only
  let d : ℤ := 2 * m + 2
  have hd : 4 ≤ d := by dsimp only [d]; omega
  rw [SiteBase.evenTile_rep_three m] at hz
  have hd' : 2 * (m : ℤ) + 3 = d + 1 := by dsimp only [d]; ring
  rw [hd'] at hz
  obtain ⟨a, b⟩ := z
  have hc := stair_coordinates d a b hd hz
  have ht := stair_determinants d a b hd hz
  simp only [CorrectedCellsBands.cross] at ⊢
  exact ⟨hc.1, hc.2.1, ht.1, ht.2.1, by nlinarith [ht.2.2]⟩

end FLatticePaper.Tiles.CorrectedLQOppThreeBaseBounds
