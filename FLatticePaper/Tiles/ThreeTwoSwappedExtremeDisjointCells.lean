import FLatticePaper.Tiles.ThreeTwoSwappedFirstThirdSharedCells
import FLatticePaper.Tiles.ThreeTwoEvenFirstFourthDisjointCells

/-! The extreme same-parent cell pair at the second swapped odd exit. -/
namespace FLatticePaper.Tiles.ThreeTwoSwappedExtremeDisjointCells

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue BoundaryTransport ThreeTwoEven
open ThreeTwoSwappedFirstThirdSharedCells

/-- Rotating the actual ordinary P[0]/P[3] pair separates swapped odd Q[0]/Q[3]. -/
theorem extreme_disjoint (k : ℕ) : Disjoint (targetCells k 0) (targetCells k 3) := by
  have h0 := rotated_copy k (0 : Fin 4)
  have h3 := rotated_copy k (3 : Fin 4)
  change shift (rotCells (shift (cellTileOf (oddTile (oddRun k)))
    ((evenP (exitWord k)).getD 0 0))) (turnOffset k) = targetCells k 3 at h0
  change shift (rotCells (shift (cellTileOf (oddTile (oddRun k)))
    ((evenP (exitWord k)).getD 3 0))) (turnOffset k) = targetCells k 0 at h3
  rw [← h3, ← h0]
  apply Finset.disjoint_left.mpr
  intro z hz0 hz3
  rw [Standard.mem_shift, mem_rotCells] at hz0 hz3
  exact Finset.disjoint_left.mp (ThreeTwoEvenFirstFourthDisjointCells.first_fourth_disjoint k) hz3 hz0

end FLatticePaper.Tiles.ThreeTwoSwappedExtremeDisjointCells
