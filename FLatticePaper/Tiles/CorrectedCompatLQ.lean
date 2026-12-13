import Batteries.Data.List.Lemmas
import FLatticePaper.Tiles.CorrectedCompatAssembly
import FLatticePaper.Tiles.CorrectedLQ

/-! # The Q pairs of the corrected decompositions

The Q pairs in the compatibility assembly are the products of the L indices
and the indices of the two full even copies. -/

namespace FLatticePaper.Tiles.CorrectedCompatLQ

open FLatticePaper.Farey JointFamily
open CorrectedCompatAssembly (LQCompatInput lQOdd lQAltEven)
open TileCompatInputs (oddLIdx altEvenLIdx)

private theorem lQOdd_eq (w : Word) :
    lQOdd w = (oddLIdx w).product (if W1Odd w then [3, 4] else [2, 5]) := by
  cases h : W1Odd w <;> simp [h, lQOdd, oddLIdx, List.product]

/-- Use the compatibility of every L entry with the two even copies in the corrected assembly. -/
theorem lQCompatInput_of (D : JointData) (hQ : CorrectedLQ.CorrectedLQInput D) : LQCompatInput D := by
  intro _ _ _ f w hg hw
  obtain ⟨hOdd, hEven⟩ := hQ f w hg hw
  constructor
  · rintro ⟨i, j⟩ hij
    rw [lQOdd_eq, List.pair_mem_product] at hij
    exact hOdd i hij.1 j hij.2
  · rintro ⟨i, j⟩ hij
    change (i, j) ∈ altEvenLIdx.product [1, 2] at hij
    rw [List.pair_mem_product] at hij
    exact hEven i hij.1 j hij.2

end FLatticePaper.Tiles.CorrectedCompatLQ
