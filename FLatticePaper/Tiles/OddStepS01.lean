import FLatticePaper.Tiles.TripleValues

/-! # The stem-stem overlap of the odd L-correction of `3^P` at a step (plus sign)

The stem `S1` of the next level is the old stem `S0` translated by `t = (-2P, 2P+2)`, with affine factor `(1, -(2P+1))`, so
its value at `x` is `paperStairValue (2P+1) (x - t) + x₁ - (2P+1) x₂`. The two stems overlap only on the line `x₂ = 2P+2`, and
on the overlap `paperStairValue (2P+1) x = paperStairValue (2P+1) (x - t) + x₁ - (2P+1) x₂ + (2P² + 3P)`: the agreement
constant of the pair is `2P² + 3P`. -/

namespace FLatticePaper.Tiles.OddStepS01

open FLatticePaper.Tiles.TripleValues FLatticePaper.Tiles.Standard FLatticePaper.Construction FLatticePaper.Tiles

/-- The identity of the two stems on their common region. -/
theorem s01_agree (P x1 x2 : ℤ) (hP : 1 ≤ P)
    (hx : (x1, x2) ∈ (stairF (2 * P + 1) : Finset (ℤ × ℤ)))
    (hy : (x1 + 2 * P, x2 - (2 * P + 2)) ∈ (stairF (2 * P + 1) : Finset (ℤ × ℤ))) :
    paperStairValue (2 * P + 1) (x1, x2) =
      paperStairValue (2 * P + 1) (x1 + 2 * P, x2 - (2 * P + 2)) + (x1 - (2 * P + 1) * x2) + (2 * P ^ 2 + 3 * P) := by
  simp only [stairF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx hy
  try dsimp only at hx hy
  have hx2 : x2 = 2 * P + 2 := by omega
  have hx1 : 1 - 2 * P ≤ x1 := by omega
  have hx1' : x1 ≤ 1 := by omega
  subst hx2
  rw [pSV_eq, pSV_eq]
  have hq : (2 * P + 2) * (2 * P + 2 + 1) / 2 = 2 * P ^ 2 + 5 * P + 3 := half_eq _ _ (by ring)
  have hz : (2 * P + 2 - (2 * P + 2)) = 0 := by ring
  rw [hq, hz]
  simp only [min_def, zero_mul, Int.zero_ediv, neg_zero, zero_add]
  split_ifs <;> first | omega | linarith

end FLatticePaper.Tiles.OddStepS01
