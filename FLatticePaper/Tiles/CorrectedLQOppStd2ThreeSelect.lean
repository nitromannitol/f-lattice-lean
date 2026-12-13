import FLatticePaper.Tiles.CorrectedLQOppStd2ThreeSeparation

/-! # The two selected copies after a two following threes

The four scalar exclusion tests select the unshifted even register or the odd
register translated by the second even-parent period.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppStd2ThreeSelect

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open CorrectedLQOppStd2ThreeRegisters

/-- Periods of the fixed odd register and the current even register. -/
def A (d : ℤ) : Site := (2 * d, 2)
def B (d : ℤ) : Site := (1 - d, d + 1)
def U (d : ℤ) (k : ℕ) : Site := ((d - 1, 1) : Site) + (k : ℤ) • A d
def V (d : ℤ) (k : ℕ) : Site := ((2 - d, d) : Site) + (2 * (k : ℤ)) • B d

/-- The separation tests select one of the two positive subcopies. -/
theorem select (m k : ℕ) (x : Site)
    (hQfar : let d : ℤ := 2 * (m + 1 : ℕ) + 2
      CorrectedCellsBands.cross x (B d) < (3 - d) * (d + 1) + (2 * d ^ 2 + 4 * d - 2) ∨
        CorrectedCellsBands.cross (A d) x < -2 * d + 2 * (2 * d ^ 2 + 4 * d - 2))
    (hU : let d : ℤ := 2 * (m + 1 : ℕ) + 2
      CorrectedCellsBands.cross x (B d) < (3 - d) + (d ^ 2 + d - 2) + (k : ℤ) * (2 * d ^ 2 + 4 * d - 2) ∨
        (x - U d k).1 < 2 - d ∨ (x - U d k).2 < 0)
    (hUB : let d : ℤ := 2 * (m + 1 : ℕ) + 2
      CorrectedCellsBands.cross x (B d) < (3 - d) + (d ^ 2 + d - 2) + (k : ℤ) * (2 * d ^ 2 + 4 * d - 2) ∨
        (x - (U d k + B d)).1 < 2 - d ∨ (x - (U d k + B d)).2 < 0)
    (hVB : let d : ℤ := 2 * (m + 1 : ℕ) + 2
      CorrectedCellsBands.cross (A d) x < (2 * d ^ 2 + 2 * d - 4) + (2 * (k : ℤ) + 1) *
        (2 * d ^ 2 + 4 * d - 2) - 2 * (d + 1))
    (hx : x ∈ evenTile (word m k)) :
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    x ∈ register m k ∨ x - V d k ∈ oddTile (List.replicate (m + 1) Digit.three) := by
  dsimp only at *
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  change x ∈ register m k ∨ x - V d k ∈ oddTile (List.replicate (m + 1) Digit.three)
  have hP : ∀ z ∈ oddTile (List.replicate (m + 1) Digit.three),
      2 - d ≤ z.1 ∧ 0 ≤ z.2 ∧ -2 * (d + 1) ≤ CorrectedCellsBands.cross (A d) z ∧ 3 - d ≤ CorrectedCellsBands.cross z (B d) := by
    intro z hz
    have h := CorrectedLQOppThreeBaseBounds.odd_base (m + 1) (by omega) z hz
    have ht := CorrectedLQOppStd2ThreeBounds.odd_transverse_lower (m + 1) (by omega) z hz
    change 2 - d ≤ z.1 ∧ z.1 ≤ 2 * d ∧ -2 * (d + 1) ≤ CorrectedCellsBands.cross (A d) z ∧ _ at h
    have hb : 0 ≤ z.2 := by
      rw [SiteBase.oddTile_rep_three (m + 1) (by omega)] at hz
      obtain ⟨a, b⟩ := z
      exact (CorrectedLQOppThreeBaseBounds.ladder_coordinates d a b (by dsimp only [d]; omega) hz).2.2.1
    exact ⟨h.1, hb, h.2.2.1, ht⟩
  have hQ : ∀ z ∈ register m k,
      (3 - d) * (d + 1) ≤ CorrectedCellsBands.cross z (B d) ∧ -2 * d ≤ CorrectedCellsBands.cross (A d) z := by
    intro z hz
    exact ⟨lower_bound m k z hz, horizontal_lower m k z hz⟩
  have hF : CorrectedCellsBands.cross (A d) (B d) = 2 * d ^ 2 + 4 * d - 2 := by
    simp only [A, B, CorrectedCellsBands.cross]; ring
  have hKU : CorrectedCellsBands.cross (U d k) (B d) = (d ^ 2 + d - 2) +
      (k : ℤ) * (2 * d ^ 2 + 4 * d - 2) := by
    simp only [U, A, B, CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hGV : CorrectedCellsBands.cross (A d) (V d k + B d) = (2 * d ^ 2 + 2 * d - 4) +
      (2 * (k : ℤ) + 1) * (2 * d ^ 2 + 4 * d - 2) := by
    simp only [V, A, B, CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hchild : evenTile (word m k) = CorrectedLQOppStd2ThreeStrips.child
      (oddTile (List.replicate (m + 1) Digit.three)) (register m k) (A d) (B d) (U d k) (V d k) := by
    change register m (k + 1) = _
    simpa only [A, B, U, V] using register_succ m k
  rw [hchild] at hx
  apply CorrectedLQOppStd2ThreeTarget.select _ _ (A d) (B d) (U d k) (V d k) x
    (2 * (d + 1)) (3 - d) ((3 - d) * (d + 1)) (-2 * d) (2 - d) hP hQ
  · rwa [hF]
  · rw [hKU, ← add_assoc (3 - d)]
    exact hU
  · rw [hKU, ← add_assoc (3 - d)]
    exact hUB
  · rwa [hGV]
  · exact hx

end FLatticePaper.Tiles.CorrectedLQOppStd2ThreeSelect
