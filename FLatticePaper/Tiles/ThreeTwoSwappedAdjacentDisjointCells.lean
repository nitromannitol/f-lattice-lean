import FLatticePaper.Tiles.ThreeTwoSwappedFirstThirdSharedCells
import FLatticePaper.Tiles.ThreeTwoEvenThirdFourthDisjointCells

/-! Disjoint adjacent same-parent cell pairs at the second swapped odd exit. -/
namespace FLatticePaper.Tiles.ThreeTwoSwappedAdjacentDisjointCells

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue BoundaryTransport ThreeTwoEven
open ThreeTwoSwappedFirstThirdSharedCells

/-- The ordinary P[2]/P[3] disjoint pair rotates to swapped odd Q[0]/Q[1]. -/
theorem first_second_disjoint (k : ℕ) : Disjoint (targetCells k 0) (targetCells k 1) := by
  have h2 := rotated_copy k (2 : Fin 4)
  have h3 := rotated_copy k (3 : Fin 4)
  change shift (rotCells (shift (cellTileOf (oddTile (oddRun k)))
    ((evenP (exitWord k)).getD 2 0))) (turnOffset k) = targetCells k 1 at h2
  change shift (rotCells (shift (cellTileOf (oddTile (oddRun k)))
    ((evenP (exitWord k)).getD 3 0))) (turnOffset k) = targetCells k 0 at h3
  rw [← h3, ← h2]
  apply Finset.disjoint_left.mpr
  intro z hz0 hz1
  rw [Standard.mem_shift, mem_rotCells] at hz0 hz1
  exact Finset.disjoint_left.mp (ThreeTwoEvenThirdFourthDisjointCells.third_fourth_disjoint k) hz1 hz0

/-- The ordinary P[0]/P[1] disjoint pair rotates to swapped odd Q[2]/Q[3]. -/
theorem third_fourth_disjoint (k : ℕ) : Disjoint (targetCells k 2) (targetCells k 3) := by
  have h0 := rotated_copy k (0 : Fin 4)
  have h1 := rotated_copy k (1 : Fin 4)
  change shift (rotCells (shift (cellTileOf (oddTile (oddRun k)))
    ((evenP (exitWord k)).getD 0 0))) (turnOffset k) = targetCells k 3 at h0
  change shift (rotCells (shift (cellTileOf (oddTile (oddRun k)))
    ((evenP (exitWord k)).getD 1 0))) (turnOffset k) = targetCells k 2 at h1
  rw [← h1, ← h0]
  apply Finset.disjoint_left.mpr
  intro z hz2 hz3
  rw [Standard.mem_shift, mem_rotCells] at hz2 hz3
  exact Finset.disjoint_left.mp (ThreeTwoEvenFirstSecondDisjointCells.first_second_disjoint k) hz3 hz2

end FLatticePaper.Tiles.ThreeTwoSwappedAdjacentDisjointCells
