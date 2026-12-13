import FLatticePaper.Tiles.ThreeTwoSwappedFirstThirdSharedCells
import FLatticePaper.Tiles.ThreeTwoEvenMiddleSharedCells

/-! The actual swapped odd-child Q[1]/Q[2] common cells at the second exit. -/
namespace FLatticePaper.Tiles.ThreeTwoSwappedMiddleSharedCells

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue BoundaryTransport ThreeTwoEven
open ThreeTwoSwappedFirstThirdSharedCells

/-- The target Q[1]/Q[2] intersection in inverse-rotated source coordinates. -/
theorem swapped_middle_shared_cell_iff (k : ℕ) (z : Site) :
    (z ∈ targetCells k 1 ∧ z ∈ targetCells k 2) ↔
    let p := rotCInv (z - turnOffset k)
    (p.2 = den k + 2 ∧ 0 ≤ p.1 ∧ p.1 ≤ den k - 2) ∨
    (den k + 3 ≤ p.2 ∧ p.2 ≤ 2 * den k ∧
      den k + 3 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 2 * den k + 3) ∨
    (p.2 = 2 * den k + 1 ∧ 5 - den k ≤ p.1 ∧ p.1 ≤ 3) := by
  have h1 := rotated_copy k (1 : Fin 4)
  have h2 := rotated_copy k (2 : Fin 4)
  change shift (rotCells (shift (cellTileOf (oddTile (oddRun k)))
    ((evenP (exitWord k)).getD 1 0))) (turnOffset k) = targetCells k 2 at h1
  change shift (rotCells (shift (cellTileOf (oddTile (oddRun k)))
    ((evenP (exitWord k)).getD 2 0))) (turnOffset k) = targetCells k 1 at h2
  rw [← h2, ← h1, Standard.mem_shift, Standard.mem_shift, mem_rotCells, mem_rotCells, and_comm]
  exact ThreeTwoEvenMiddleSharedCells.middle_shared_cell_iff k _

/-- The old middle witness rotates to this actual target common cell. -/
theorem swapped_middle_witness (k : ℕ) :
    ((2 * den k - 1, 3 * den k - 4) : Site) ∈ targetCells k 1 ∧
    ((2 * den k - 1, 3 * den k - 4) : Site) ∈ targetCells k 2 := by
  have h1 := rotated_copy k (1 : Fin 4)
  have h2 := rotated_copy k (2 : Fin 4)
  change shift (rotCells (shift (cellTileOf (oddTile (oddRun k)))
    ((evenP (exitWord k)).getD 1 0))) (turnOffset k) = targetCells k 2 at h1
  change shift (rotCells (shift (cellTileOf (oddTile (oddRun k)))
    ((evenP (exitWord k)).getD 2 0))) (turnOffset k) = targetCells k 1 at h2
  have hp : ((2 * den k - 1, 3 * den k - 4) : Site) =
      rotC (1, den k + 2) + turnOffset k := by
    rw [turn_offset]
    ext <;> simp [rotC, Prod.mk_add_mk] <;> ring
  rw [hp, ← h2, ← h1, Standard.mem_shift, Standard.mem_shift,
    add_sub_cancel_right, mem_rotCells, mem_rotCells, rotCInv_rotC, and_comm]
  exact SameParentSecondExit.middle k

end FLatticePaper.Tiles.ThreeTwoSwappedMiddleSharedCells
