import FLatticePaper.Tiles.CorrectedLQOppStd2ThreeSelect

/-! # Positive pieces against the opposite even tile after an exit two

Each positive stem, bridge or short head meets the opposite even tile only in
the unshifted even register or the odd register translated by `V`.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppStd2ThreePieces

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open LCorrecProps
open CorrectedLQOppStd2ThreeRegisters CorrectedLQOppStd2ThreeSelect

/-- A positive short head meets only the selected two subcopies. -/
theorem head (m k : ℕ) (hk : 1 ≤ k) (j : ℤ) (hj : 1 ≤ j) (hj' : j ≤ 2 * (k : ℤ) + 1)
    (z : Site) (hz : z ∈ altOddT (List.replicate (m + 1) Digit.three)) :
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    let x := z + ((1, -1) : Site) - A d + (j - 1) • B d
    x ∈ evenTile (word m k) →
      x ∈ register m k ∨ x - V d k ∈ oddTile (List.replicate (m + 1) Digit.three) := by
  dsimp only
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  let x := z + ((1, -1) : Site) - A d + (j - 1) • B d
  change x ∈ evenTile (word m k) → x ∈ register m k ∨
    x - V d k ∈ oddTile (List.replicate (m + 1) Digit.three)
  intro hx
  have hd : 4 ≤ d := by dsimp only [d]; omega
  have hz' : z ∈ shift (PaperAltBase.ladderAltF d) (1, 1) := by
    rw [← LDisjointBase.head_shape_threes (m + 1) (by omega)]
    exact hz
  obtain ⟨a, b⟩ := z
  have ht := CorrectedLQOppStd2ThreeBounds.head_determinants d a b hd hz'
  have hs := CorrectedLQOppStd2ThreeSeparation.head d (k : ℤ) j a b hd
    (by exact_mod_cast hk) hj hj' ht.1 ht.2.1 ht.2.2
  dsimp only at hs
  apply CorrectedLQOppStd2ThreeSelect.select m k x ?_ ?_ ?_ ?_ hx
  · left
    simp only [x, A, B, CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    nlinarith [hs.2.1]
  · right; left
    simp only [x, U, A, B, Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
    nlinarith [hs.2.2.2.1]
  · right; left
    simp only [x, U, A, B, Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
    nlinarith [hs.2.2.2.2.1]
  · simp only [x, A, B, CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    nlinarith [hs.2.2.2.2.2]

/-- A positive stem at its dictionary offset meets only the selected two subcopies. -/
theorem actual_stem (m k t : ℕ) (z : Site)
    (hz : z ∈ oddTile (List.replicate (m + 1) Digit.three)) :
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    let x := z + U d k - ((t : ℤ) + 1) • A d - B d
    x ∈ evenTile (word m k) →
      x ∈ register m k ∨ x - V d k ∈ oddTile (List.replicate (m + 1) Digit.three) := by
  dsimp only
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  let x := z + U d k - ((t : ℤ) + 1) • A d - B d
  change x ∈ evenTile (word m k) → x ∈ register m k ∨
    x - V d k ∈ oddTile (List.replicate (m + 1) Digit.three)
  intro hx
  have hd : 4 ≤ d := by dsimp only [d]; omega
  have h := CorrectedLQOppThreeBaseBounds.odd_base (m + 1) (by omega) z hz
  change 2 - d ≤ z.1 ∧ z.1 ≤ 2 * d ∧ _ ∧
    CorrectedCellsBands.cross (A d) z ≤ 2 * d ^ 2 + 4 * d - 2 ∧ _ at h
  have hg : 2 * d * z.2 - 2 * z.1 ≤ 2 * d ^ 2 + 4 * d - 2 := by
    simpa only [A, CorrectedCellsBands.cross] using h.2.2.2.1
  have hb : z.2 ≤ d + 2 := by
    rw [SiteBase.oddTile_rep_three (m + 1) (by omega)] at hz
    obtain ⟨a, b⟩ := z
    exact (CorrectedLQOppThreeBaseBounds.ladder_coordinates d a b hd hz).2.2.2.1
  have hs := CorrectedLQOppStd2ThreeSeparation.actual_stem d (k : ℤ) (t : ℤ) z.1 z.2 hd
    (by exact_mod_cast Nat.zero_le k) (by exact_mod_cast Nat.zero_le t) hb hg
  dsimp only at hs
  apply CorrectedLQOppStd2ThreeSelect.select m k x ?_ ?_ ?_ ?_ hx
  · right
    simp only [x, U, A, B, CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    nlinarith [hs.1]
  · right; right
    simp only [x, U, A, B, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
    nlinarith [hs.2.1]
  · right; right
    simp only [x, U, A, B, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
    nlinarith [hs.2.2.1]
  · simp only [x, U, A, B, CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    nlinarith [hs.2.2.2]

/-- A positive bridge at its dictionary offset meets only the selected two subcopies. -/
theorem actual_bridge (m k : ℕ) (z : Site)
    (hz : z ∈ evenTile (List.replicate m Digit.three)) :
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    let x := z - A d - B d
    x ∈ evenTile (word m k) →
      x ∈ register m k ∨ x - V d k ∈ oddTile (List.replicate (m + 1) Digit.three) := by
  dsimp only
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  let x := z - A d - B d
  change x ∈ evenTile (word m k) → x ∈ register m k ∨
    x - V d k ∈ oddTile (List.replicate (m + 1) Digit.three)
  intro hx
  have hd : 4 ≤ d := by dsimp only [d]; omega
  have h := CorrectedLQOppStd2ThreeBounds.even_base_determinants m z hz
  change _ ∧ CorrectedCellsBands.cross (A d) z ≤ 2 * d ^ 2 + 2 * d - 6 ∧
    CorrectedCellsBands.cross z (B d) ≤ 2 * d ^ 2 - d - 1 at h
  have hg : 2 * d * z.2 - 2 * z.1 ≤ 2 * d ^ 2 + 2 * d - 6 := by
    simpa only [A, CorrectedCellsBands.cross] using h.2.1
  have ht : (d + 1) * z.1 + (d - 1) * z.2 ≤ 2 * d ^ 2 - d - 1 := by
    have hp := h.2.2
    simp only [B, CorrectedCellsBands.cross] at hp
    nlinarith [hp]
  have hs := CorrectedLQOppStd2ThreeSeparation.actual_bridge d (k : ℤ) z.1 z.2 hd
    (by exact_mod_cast Nat.zero_le k) ht hg
  dsimp only at hs
  apply CorrectedLQOppStd2ThreeSelect.select m k x ?_ ?_ ?_ ?_ hx
  · left
    simp only [x, A, B, CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub]
    nlinarith [hs.2.1]
  · left
    simp only [x, A, B, CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub]
    nlinarith [hs.2.2.1]
  · left
    simp only [x, A, B, CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub]
    nlinarith [hs.2.2.1]
  · simp only [x, A, B, CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub]
    nlinarith [hs.2.2.2]

end FLatticePaper.Tiles.CorrectedLQOppStd2ThreePieces
