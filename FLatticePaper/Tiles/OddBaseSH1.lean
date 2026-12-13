import FLatticePaper.Tiles.TripleValues

/-! # The overlap of the stem `S0` and the second head `H1` of the odd L-correction of `3^P` (plus sign, base `k = 0`)

The stem is `stairF (2P+1)` with `paperStairValue (2P+1)` at offset `0`. The second head `H1` is the alternate even tile
`paperStairAltTile (2P+1)` at offset `(4P+1, 3)` with affine factor `(0, -1)`, carrying `paperStairAltValue (2P+1)` at the
translated point. Their common point is `(2P+1, 2)` only, and there the stair value is the head value plus the affine term
plus `1`. -/

namespace FLatticePaper.Tiles.OddBaseSH1

open FLatticePaper.Tiles.TripleValues FLatticePaper.Tiles.Standard FLatticePaper.Construction FLatticePaper.Tiles

/-- The only common point of the stair tile and the translated alternate tile is `(2P+1, 2)`. -/
theorem sh1_overlap (P x1 x2 : ℤ)
    (hx : (x1, x2) ∈ (stairF (2 * P + 1) : Finset (ℤ × ℤ)))
    (hy : (x1 - (4 * P + 1), x2 - 3) ∈ paperStairAltTile (2 * P + 1)) :
    x1 = 2 * P + 1 ∧ x2 = 2 := by
  simp only [stairF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
  try dsimp only at hx
  simp only [paperStairAltTile, paperStairAltA, paperStairAltB, paperStairAltC, paperStairAltD,
    Set.mem_union, Set.mem_setOf_eq] at hy
  omega

/-- The value identity at the common point. -/
theorem sh1_agree (P : ℤ) (hP : 1 ≤ P) :
    paperStairValue (2 * P + 1) (2 * P + 1, 2) + 0 =
      paperStairAltValue (2 * P + 1) ((2 * P + 1) - (4 * P + 1), 2 - 3) + (0 * (2 * P + 1) + -1 * 2) + 1 := by
  rw [pSV_eq]
  unfold paperStairAltValue
  simp only [Set.indicator_apply, Set.mem_union, paperStairAltA, paperStairAltB, Set.mem_setOf_eq]
  norm_num [min_def, max_def]
  split_ifs <;> omega

end FLatticePaper.Tiles.OddBaseSH1
