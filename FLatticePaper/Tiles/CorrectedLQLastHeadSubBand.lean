import FLatticePaper.Tiles.CorrectedCellsBands
import FLatticePaper.Tiles.LPairBase

/-! Scalar bounds and half-turn symmetry for the base head in a two-prefix family. -/

namespace FLatticePaper.Tiles.CorrectedLQLastHeadSubBand

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily LCorrecProps CorrectedCellsBands

/-- The explicit base head is invariant under its half-turn. -/
theorem head_half_turn (m : ℕ) (z : Site) (hz : z ∈ altOddT (List.replicate m Digit.two)) :
    ((2 * (m : ℤ) + 3, 6 * (m : ℤ) + 5) : Site) - z ∈ altOddT (List.replicate m Digit.two) := by
  rw [LBaseHeads.mem_head] at hz ⊢
  obtain ⟨x,y⟩ := z
  dsimp only [Prod.fst_sub, Prod.snd_sub, AltRotBase.boxP, AltRotBase.nearP] at hz ⊢
  have hm : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  obtain ⟨box, h⟩ := hz
  constructor
  · omega
  · rcases h with h | h | h | h | h | h
    all_goals omega

/-- Bounds for the negative last head after translating to the adjacent tile. -/
theorem head_bounds (m : ℕ) (z : Site) (hz : z ∈ altOddT (List.replicate m Digit.two)) :
    let d : ℤ := (m : ℤ) + 2
    let x := z - ((2 * d, 2 * d - 4) : Site)
    let t : ℤ := (2 * d - 1) * x.1 + x.2
    0 ≤ x.2 - x.1 ∧ x.2 - x.1 ≤ 4 * d + 2 ∧
    0 ≤ 2 * d * x.2 - (2 * d - 2) * x.1 ∧
      2 * d * x.2 - (2 * d - 2) * x.1 ≤ 8 * d^2 - 2 ∧
    x.1 ≤ 0 ∧ t ≤ 2 * d - 2 ∧ (x.1 ≤ -3 → t ≤ 0) := by
  dsimp only
  have hs := LBaseHeads.head_strip m z hz
  have hl := LPairBase.lam_alt_twos m z hz
  have ht := LDisjointBase.head_s_twos m z hz
  rw [LDisjointBase.bO_twos] at ht
  have hm := (LBaseHeads.mem_head m z).1 hz
  have hn : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  obtain ⟨a,b⟩ := z
  simp only [Prod.fst_sub, Prod.snd_sub, cross] at hs hl ht ⊢
  have hb : a ≤ 2 * (m : ℤ) + 4 ∧ b ≤ 6 * (m : ℤ) + 5 := by
    obtain ⟨_, h⟩ := hm
    dsimp only [AltRotBase.nearP] at h
    rcases h with h | h | h | h | h | h <;> omega
  constructor
  · omega
  constructor
  · omega
  constructor
  · nlinarith [hl.1]
  constructor
  · nlinarith [hl.2]
  constructor
  · omega
  constructor
  · nlinarith [ht.2]
  · intro ha
    nlinarith [mul_nonneg (show 0 ≤ 2 * (m : ℤ) + 3 by omega) (show 0 ≤ -(a - (2 * ((m : ℤ) + 2))) - 3 by omega)]

end FLatticePaper.Tiles.CorrectedLQLastHeadSubBand
