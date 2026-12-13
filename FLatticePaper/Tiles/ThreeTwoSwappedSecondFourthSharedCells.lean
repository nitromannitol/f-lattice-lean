import FLatticePaper.Tiles.ThreeTwoSwappedFirstThirdSharedCells
import FLatticePaper.Tiles.ThreeTwoEvenSecondFourthSharedCells

/-! The actual swapped odd-child Q[0]/Q[2] common cells at the second exit. -/
namespace FLatticePaper.Tiles.ThreeTwoSwappedSecondFourthSharedCells

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue BoundaryTransport ThreeTwoEven
open ThreeTwoSwappedFirstThirdSharedCells

/-- The target Q[0]/Q[2] shared row in inverse-rotated source coordinates. -/
theorem swapped_second_fourth_shared_cell_iff (k : ℕ) (z : Site) :
    (z ∈ targetCells k 0 ∧ z ∈ targetCells k 2) ↔
    let p := rotCInv (z - turnOffset k)
    p.2 = 2 * den k + 2 ∧ 2 - den k ≤ p.1 ∧ p.1 ≤ 2 := by
  have h1 := rotated_copy k (1 : Fin 4)
  have h3 := rotated_copy k (3 : Fin 4)
  change shift (rotCells (shift (cellTileOf (oddTile (oddRun k)))
    ((evenP (exitWord k)).getD 1 0))) (turnOffset k) = targetCells k 2 at h1
  change shift (rotCells (shift (cellTileOf (oddTile (oddRun k)))
    ((evenP (exitWord k)).getD 3 0))) (turnOffset k) = targetCells k 0 at h3
  rw [← h3, ← h1, Standard.mem_shift, Standard.mem_shift, mem_rotCells, mem_rotCells, and_comm]
  exact ThreeTwoEvenSecondFourthSharedCells.second_fourth_shared_cell_iff k _

/-- The old second/fourth witness rotates to this actual target common cell. -/
theorem swapped_second_fourth_witness (k : ℕ) :
    ((den k - 1, 2 * den k - 2) : Site) ∈ targetCells k 0 ∧
    ((den k - 1, 2 * den k - 2) : Site) ∈ targetCells k 2 := by
  have h1 := rotated_copy k (1 : Fin 4)
  have h3 := rotated_copy k (3 : Fin 4)
  change shift (rotCells (shift (cellTileOf (oddTile (oddRun k)))
    ((evenP (exitWord k)).getD 1 0))) (turnOffset k) = targetCells k 2 at h1
  change shift (rotCells (shift (cellTileOf (oddTile (oddRun k)))
    ((evenP (exitWord k)).getD 3 0))) (turnOffset k) = targetCells k 0 at h3
  have hp : ((den k - 1, 2 * den k - 2) : Site) =
      rotC (3 - den k, 2 * den k + 2) + turnOffset k := by
    rw [turn_offset]
    simp only [rotC, Prod.mk_add_mk, Prod.mk.injEq]
    omega
  rw [hp, ← h3, ← h1, Standard.mem_shift, Standard.mem_shift,
    add_sub_cancel_right, mem_rotCells, mem_rotCells, rotCInv_rotC, and_comm]
  exact SameParentSecondExit.second_fourth k

end FLatticePaper.Tiles.ThreeTwoSwappedSecondFourthSharedCells
