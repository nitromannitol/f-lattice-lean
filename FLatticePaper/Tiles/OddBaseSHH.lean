import FLatticePaper.Tiles.TripleValues

/-! # The overlaps of the heads of the odd L-correction of `3^P` (plus sign, base `k = 0`)

The stem `S0` is `stairF (2P+1)` with `paperStairValue (2P+1)` at offset `0`. The first head `H0` is the alternate tile
`paperStairAltTile (2P+1)` at offset `(2P, 2)`, its exceptional set being the translate of `paperStairAltA (2P+1)`; the second
head `H1` is the same tile at offset `(4P+1, 3)`. Both heads carry the affine factor `(0,-1)`. The constants of the pairs are
`κ_{H0} = κ_{H1} = 1`, so on the overlaps the identities are:

* `S0`-`H0`: `paperStairValue (2P+1) x = paperStairAltValue (2P+1) (x - (2P,2)) - x₂ + 1` off the exceptional set;
* `H0`-`H1`: `paperStairAltValue (2P+1) (x - (2P,2)) = paperStairAltValue (2P+1) (x - (4P+1,3))`.

Both identities are linear in the coordinates after the quadratic term is shifted by a constant. -/

namespace FLatticePaper.Tiles.OddBaseSHH

open FLatticePaper.Tiles.TripleValues FLatticePaper.Tiles.Standard FLatticePaper.Construction FLatticePaper.Tiles

/-- The identity of `S0` and `H0` at a point of their common region outside the exceptional set. -/
theorem sh0_agree (P x1 x2 : ℤ)
    (hx : (x1, x2) ∈ (stairF (2 * P + 1) : Finset (ℤ × ℤ)))
    (hy : (x1 - 2 * P, x2 - 2) ∈ paperStairAltTile (2 * P + 1))
    (hn : (x1 - 2 * P, x2 - 2) ∉ paperStairAltA (2 * P + 1)) :
    paperStairValue (2 * P + 1) (x1, x2) + 0 =
      paperStairAltValue (2 * P + 1) (x1 - 2 * P, x2 - 2) + (0 * x1 + -1 * x2) + 1 := by
  simp only [stairF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
  try dsimp only at hx
  simp only [paperStairAltTile, paperStairAltA, paperStairAltB, paperStairAltC, paperStairAltD,
    Set.mem_union, Set.mem_setOf_eq, or_assoc] at hy
  simp only [paperStairAltA, Set.mem_union, Set.mem_setOf_eq] at hn
  have hq : (x2 - 2) * (x2 - 2 + 1) / 2 = x2 * (x2 + 1) / 2 - 2 * x2 + 1 := by
    have e : (x2 - 2) * (x2 - 2 + 1) = x2 * (x2 + 1) - 2 * (2 * x2 - 1) := by ring
    rw [e]
    generalize x2 * (x2 + 1) = R
    omega
  rw [pSV_eq]
  unfold paperStairAltValue
  dsimp only
  simp only [Set.indicator_apply, Set.mem_union, paperStairAltA, paperStairAltB, Set.mem_setOf_eq]
  rw [hq]
  generalize x2 * (x2 + 1) / 2 = Q
  rcases hy with h | h | h | h | h | h <;> split_ifs <;> omega

/-- `H0` and `H1` agree at a common point of their regions (the constants of the two heads are equal). -/
theorem sh01_agree (P x1 x2 : ℤ)
    (hy0 : (x1 - 2 * P, x2 - 2) ∈ paperStairAltTile (2 * P + 1))
    (hy1 : (x1 - (4 * P + 1), x2 - 3) ∈ paperStairAltTile (2 * P + 1)) :
    paperStairAltValue (2 * P + 1) (x1 - 2 * P, x2 - 2) =
      paperStairAltValue (2 * P + 1) (x1 - (4 * P + 1), x2 - 3) := by
  simp only [paperStairAltTile, paperStairAltA, paperStairAltB, paperStairAltC, paperStairAltD,
    Set.mem_union, Set.mem_setOf_eq, or_assoc] at hy0 hy1
  have hq : (x2 - 2) * (x2 - 2 + 1) / 2 = (x2 - 3) * (x2 - 3 + 1) / 2 + (x2 - 2) := by
    have e : (x2 - 2) * (x2 - 2 + 1) = (x2 - 3) * (x2 - 3 + 1) + 2 * (x2 - 2) := by ring
    rw [e]
    generalize (x2 - 3) * (x2 - 3 + 1) = R
    omega
  unfold paperStairAltValue
  dsimp only
  simp only [Set.indicator_apply, Set.mem_union, paperStairAltA, paperStairAltB, Set.mem_setOf_eq]
  rw [hq]
  generalize (x2 - 3) * (x2 - 3 + 1) / 2 = Q
  rcases hy0 with h0 | h0 | h0 | h0 | h0 | h0 <;> rcases hy1 with h1 | h1 | h1 | h1 | h1 | h1 <;>
    split_ifs <;> omega

end FLatticePaper.Tiles.OddBaseSHH
