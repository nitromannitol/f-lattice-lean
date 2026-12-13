import FLatticePaper.Tiles.ThreeTwoSwappedMiddleSharedCells
import FLatticePaper.Tiles.ThreeTwoSwappedSecondFourthSharedCells

/-! Shared cells of the second swapped odd exit in the target coordinate system. -/
namespace FLatticePaper.Tiles.ThreeTwoSwappedSharedCellCoordinates

open FLatticePaper FLatticePaper.Construction FLatticePaper.Tiles
open BoundaryTransport ThreeTwoEven ThreeTwoSwappedFirstThirdSharedCells

theorem zero_two_iff (k : ℕ) (x y : ℤ) :
    (((x, y) : Site) ∈ targetCells k 0 ∧ ((x, y) : Site) ∈ targetCells k 2) ↔
      x = den k - 1 ∧ 2 * den k - 3 ≤ y ∧ y ≤ 3 * den k - 3 := by
  rw [ThreeTwoSwappedSecondFourthSharedCells.swapped_second_fourth_shared_cell_iff]
  simp only [turn_offset, Prod.mk_sub_mk, rotCInv]
  omega

theorem one_two_iff (k : ℕ) (x y : ℤ) :
    (((x, y) : Site) ∈ targetCells k 1 ∧ ((x, y) : Site) ∈ targetCells k 2) ↔
    let d := den k
    (x = 2 * d - 1 ∧ 3 * d - 5 ≤ y ∧ y ≤ 4 * d - 7) ∨
    (d + 1 ≤ x ∧ x ≤ 2 * d - 2 ∧ d - 3 ≤ y - x ∧ y - x ≤ 2 * d - 3) ∨
    (x = d ∧ 2 * d ≤ y ∧ y ≤ 3 * d - 2) := by
  rw [ThreeTwoSwappedMiddleSharedCells.swapped_middle_shared_cell_iff]
  simp only [turn_offset, Prod.mk_sub_mk, rotCInv]
  omega

theorem one_three_iff (k : ℕ) (x y : ℤ) :
    (((x, y) : Site) ∈ targetCells k 1 ∧ ((x, y) : Site) ∈ targetCells k 3) ↔
      x = 2 * den k ∧ 3 * den k - 4 ≤ y ∧ y ≤ 4 * den k - 4 := by
  rw [swapped_first_third_shared_cell_iff]
  simp only [turn_offset, Prod.mk_sub_mk, rotCInv]
  omega

end FLatticePaper.Tiles.ThreeTwoSwappedSharedCellCoordinates
