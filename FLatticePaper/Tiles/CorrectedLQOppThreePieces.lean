import FLatticePaper.Tiles.CorrectedLQOppThreeSelect
import FLatticePaper.Tiles.LDisjointBase

/-! # Positive stems, bridges and heads against the opposite even tile

Each translated piece can meet the even tile only in its first even-register
copy. The bridge statement includes zero trailing threes.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppThreePieces

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open LCorrecProps
open CorrectedLQOppThreeRegisters CorrectedLQOppThreeSelect

/-- A positive stem meets the opposite tile only in the selected copy. -/
theorem stem (m k t : ℕ) (hm : 1 ≤ m) (z : Site)
    (hz : z ∈ oddTile (List.replicate m Digit.three)) :
    let d : ℤ := 2 * m + 2
    let x := z + ((t : ℤ) + 1) • A d - B d
    x ∈ evenTile (word m k) → x - A d ∈ register m k := by
  dsimp only
  let d : ℤ := 2 * m + 2
  let x := z + ((t : ℤ) + 1) • A d - B d
  change x ∈ evenTile (word m k) → x - A d ∈ register m k
  intro hx
  have hd : 4 ≤ d := by dsimp only [d]; omega
  have h := CorrectedLQOppThreeBaseBounds.odd_base m hm z hz
  change 2 - d ≤ z.1 ∧ z.1 ≤ 2 * d ∧ _ ∧
    CorrectedCellsBands.cross (A d) z ≤ 2 * d ^ 2 + 4 * d - 2 ∧ _ at h
  have hg : 2 * d * z.2 - 2 * z.1 ≤ 2 * d ^ 2 + 4 * d - 2 := by
    simpa only [A, CorrectedCellsBands.cross] using h.2.2.2.1
  have hs := CorrectedLQOppThreeSeparation.stem d (k : ℤ) (t : ℤ) z.1 z.2 hd
    (by exact_mod_cast Nat.zero_le k) (by exact_mod_cast Nat.zero_le t) h.1 hg
  dsimp only at hs
  apply CorrectedLQOppThreeSelect.foot m k hm x ?_ ?_ ?_ ?_ hx
  · simpa [x, A, B, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using hs.2.1
  · simpa [x, A, B, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using hs.2.2.1
  · simpa [x, A, B, CorrectedCellsBands.cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using hs.2.2.2.1
  · simpa [x, A, B, CorrectedCellsBands.cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using hs.2.2.2.2

/-- The positive bridge meets the opposite tile only in the selected copy. -/
theorem bridge (m k : ℕ) (hm : 1 ≤ m) (z : Site)
    (hz : z ∈ evenTile (List.replicate m Digit.three)) :
    let d : ℤ := 2 * m + 2
    let x := z + ((k : ℤ) + 2) • A d - B d
    x ∈ evenTile (word m k) → x - A d ∈ register m k := by
  dsimp only
  let d : ℤ := 2 * m + 2
  let x := z + ((k : ℤ) + 2) • A d - B d
  change x ∈ evenTile (word m k) → x - A d ∈ register m k
  intro hx
  have hd : 4 ≤ d := by dsimp only [d]; omega
  have h := CorrectedLQOppThreeBaseBounds.even_base m hm z hz
  change 1 - d ≤ z.1 ∧ z.1 ≤ d + 1 ∧ _ ∧
    CorrectedCellsBands.cross (A d) z ≤ 2 * d ^ 2 + 6 * d - 2 ∧ _ at h
  have hg : 2 * d * z.2 - 2 * z.1 ≤ 2 * d ^ 2 + 6 * d - 2 := by
    simpa only [A, CorrectedCellsBands.cross] using h.2.2.2.1
  have hs := CorrectedLQOppThreeSeparation.bridge d (k : ℤ) z.1 z.2 hd
    (by exact_mod_cast Nat.zero_le k) h.1 hg
  dsimp only at hs
  apply CorrectedLQOppThreeSelect.foot m k hm x ?_ ?_ ?_ ?_ hx
  · simpa [x, A, B, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using hs.1
  · simpa [x, A, B, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using hs.2.1
  · simpa [x, A, B, CorrectedCellsBands.cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using hs.2.2.1
  · simpa [x, A, B, CorrectedCellsBands.cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using hs.2.2.2

/-- A positive short head meets the opposite tile only in the selected copy. -/
theorem head (m k : ℕ) (j : ℤ) (hm : 1 ≤ m) (hj : 1 ≤ j) (hj' : j ≤ 2 * (k : ℤ) + 1)
    (z : Site) (hz : z ∈ altOddT (List.replicate m Digit.three)) :
    let d : ℤ := 2 * m + 2
    let x := z + U d k + A d + (j - 1) • B d
    x ∈ evenTile (word m k) → x - A d ∈ register m k := by
  dsimp only
  let d : ℤ := 2 * m + 2
  let x := z + U d k + A d + (j - 1) • B d
  change x ∈ evenTile (word m k) → x - A d ∈ register m k
  intro hx
  have hd : 4 ≤ d := by dsimp only [d]; omega
  have hz' : z ∈ shift (PaperAltBase.ladderAltF d) (1, 1) := by
    rw [← LDisjointBase.head_shape_threes m hm]
    exact hz
  obtain ⟨a, b⟩ := z
  have hc := CorrectedLQThreesHeadBounds.ladder_bounds d a b hd hz'
  have ht := CorrectedLQThreesHeadBounds.ladder_cross_lower d a b hd hz'
  have ht' : 3 - d ≤ (d + 1) * a + (d - 1) * b := by nlinarith [ht]
  have hs := CorrectedLQOppThreeSeparation.head d (k : ℤ) j a b hd
    (by exact_mod_cast Nat.zero_le k) hj hj' hc.1 ht'
  dsimp only at hs
  apply CorrectedLQOppThreeSelect.head m k hm x ?_ ?_ ?_ ?_ hx
  · simp only [x, U, A, B, CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    nlinarith [hs.1]
  · simp only [x, U, A, B, CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    nlinarith [hs.2.1]
  · simp only [x, U, V, A, B, Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
    nlinarith [hs.2.2.1]
  · simp only [x, U, V, A, B, Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
    nlinarith [hs.2.2.2]

end FLatticePaper.Tiles.CorrectedLQOppThreePieces
