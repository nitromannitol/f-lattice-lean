import FLatticePaper.Tiles.TripleValues

/-! # The overlap of the stem `S0` and the bridge `B` of the odd L-correction of `3^P` (plus sign, base `k = 0`)

The stem `S0` is the even base tile of `3^(P-1)`, at offset `0` with affine factor `0`, so it carries the values
`paperStairValue (2P+1)` on `stairF (2P+1)`. The bridge `B` is the zero tile at offset `(-2P, 2P+1)` with affine factor
`(1, -(2P+1))`. Their overlap is exactly the two sites `(1-2P, 2P+1)` and `(1-2P, 2P+2)`, and on it the agreement constant is
`κ_B = 2P² + 3P` (the value of `PiecesAgree` for this pair). -/

namespace FLatticePaper.Tiles.OddBaseSB

open FLatticePaper.Tiles.TripleValues FLatticePaper.Tiles.Standard FLatticePaper.Construction FLatticePaper.Tiles

/-- The overlap of `stairF (2P+1)` with the bridge translate of the zero tile is two sites. -/
theorem sb_overlap_iff (P x1 x2 : ℤ) (hP : 1 ≤ P) :
    ((x1, x2) ∈ (stairF (2 * P + 1) : Finset (ℤ × ℤ)) ∧
        (x1 - -(2 * P), x2 - (2 * P + 1)) ∈ (zeroTile : Finset (ℤ × ℤ))) ↔
      ((x1 = 1 - 2 * P ∧ x2 = 2 * P + 1) ∨ (x1 = 1 - 2 * P ∧ x2 = 2 * P + 2)) := by
  simp only [stairF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  rw [zeroTile_iff]
  constructor
  · rintro ⟨h1, h2⟩
    omega
  · rintro h
    omega

/-- On the overlap, the stair value is the bridge value plus the affine term plus `2P² + 3P`. -/
theorem sb_agree (P x1 x2 : ℤ) (hP : 1 ≤ P)
    (h : (x1, x2) ∈ (stairF (2 * P + 1) : Finset (ℤ × ℤ)) ∧
      (x1 - -(2 * P), x2 - (2 * P + 1)) ∈ (zeroTile : Finset (ℤ × ℤ))) :
    paperStairValue (2 * P + 1) (x1, x2) =
      FLatticePaper.Tiles.zeroOdometer (x1 - -(2 * P), x2 - (2 * P + 1)) +
        (x1 - (2 * P + 1) * x2) + (2 * P ^ 2 + 3 * P) := by
  rcases (sb_overlap_iff P x1 x2 hP).1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hq : (2 * P + 1) * (2 * P + 1 + 1) / 2 = (2 * P + 1) * (P + 1) := half_eq _ _ (by ring)
    rw [pSV_eq, hq]
    simp only [FLatticePaper.Tiles.zeroOdometer, Prod.mk.injEq, min_def]
    split_ifs <;> first | omega | ring
  · have hq : (2 * P + 2) * (2 * P + 2 + 1) / 2 = (P + 1) * (2 * P + 3) := half_eq _ _ (by ring)
    rw [pSV_eq, hq]
    simp only [FLatticePaper.Tiles.zeroOdometer, Prod.mk.injEq, min_def]
    split_ifs <;> first | omega | ring

end FLatticePaper.Tiles.OddBaseSB
