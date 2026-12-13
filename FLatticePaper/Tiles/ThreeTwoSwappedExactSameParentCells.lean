import FLatticePaper.Tiles.ThreeTwoSwappedAdjacentDisjointCells
import FLatticePaper.Tiles.ThreeTwoSwappedSecondFourthSharedCells
import FLatticePaper.Tiles.ThreeTwoSwappedExtremeDisjointCells
import FLatticePaper.Tiles.ThreeTwoSwappedMiddleSharedCells
import FLatticePaper.Tiles.ThreeTwoSwappedFirstThirdSharedCells

/-! Exact cell intersections of the six distinct Q-copy pairs at the swapped second odd exit. -/
namespace FLatticePaper.Tiles.ThreeTwoSwappedExactSameParentCells

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue BoundaryTransport ThreeTwoEven
open ThreeTwoSwappedFirstThirdSharedCells

/-- The actual indexed even-parent cell copy at the swapped odd exit. -/
def cells (k : ℕ) (i : Fin 4) : CellTile := targetCells k i

/-- The exact Q[0]/Q[2] row in inverse-rotated coordinates. -/
def row02 (k : ℕ) (z : Site) : Prop :=
  let p := rotCInv (z - turnOffset k)
  p.2 = 2 * den k + 2 ∧ 2 - den k ≤ p.1 ∧ p.1 ≤ 2

/-- The exact Q[1]/Q[2] region in inverse-rotated coordinates. -/
def row12 (k : ℕ) (z : Site) : Prop :=
  let p := rotCInv (z - turnOffset k)
  (p.2 = den k + 2 ∧ 0 ≤ p.1 ∧ p.1 ≤ den k - 2) ∨
  (den k + 3 ≤ p.2 ∧ p.2 ≤ 2 * den k ∧
    den k + 3 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 2 * den k + 3) ∨
  (p.2 = 2 * den k + 1 ∧ 5 - den k ≤ p.1 ∧ p.1 ≤ 3)

/-- The exact Q[1]/Q[3] row in inverse-rotated coordinates. -/
def row13 (k : ℕ) (z : Site) : Prop :=
  let p := rotCInv (z - turnOffset k)
  p.2 = den k + 1 ∧ 1 ≤ p.1 ∧ p.1 ≤ den k + 1

/-- All unordered distinct actual Q pairs, with exact shared cells or disjointness. -/
theorem all_pairs (k : ℕ) :
    Disjoint (cells k 0) (cells k 1) ∧
    (∀ z, z ∈ cells k 0 ∧ z ∈ cells k 2 ↔ row02 k z) ∧
    Disjoint (cells k 0) (cells k 3) ∧
    (∀ z, z ∈ cells k 1 ∧ z ∈ cells k 2 ↔ row12 k z) ∧
    (∀ z, z ∈ cells k 1 ∧ z ∈ cells k 3 ↔ row13 k z) ∧
    Disjoint (cells k 2) (cells k 3) :=
  ⟨ThreeTwoSwappedAdjacentDisjointCells.first_second_disjoint k,
    ThreeTwoSwappedSecondFourthSharedCells.swapped_second_fourth_shared_cell_iff k,
    ThreeTwoSwappedExtremeDisjointCells.extreme_disjoint k,
    ThreeTwoSwappedMiddleSharedCells.swapped_middle_shared_cell_iff k,
    ThreeTwoSwappedFirstThirdSharedCells.swapped_first_third_shared_cell_iff k,
    ThreeTwoSwappedAdjacentDisjointCells.third_fourth_disjoint k⟩

end FLatticePaper.Tiles.ThreeTwoSwappedExactSameParentCells
