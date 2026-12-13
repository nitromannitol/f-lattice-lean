import FLatticePaper.Tiles.ThreeTwoEvenFirstThirdSharedCells
import FLatticePaper.Tiles.TwoThreeOrderedPhysicalJ1

/-! The actual swapped odd-child Q[1]/Q[3] common cells at the second exit. -/
namespace FLatticePaper.Tiles.ThreeTwoSwappedFirstThirdSharedCells

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SurgicalWeak ChildGlue BoundaryTransport ThreeTwoEven

/-- Actual repeated even-parent cells in the swapped odd child. -/
def targetCells (k : ℕ) (i : Fin 4) : CellTile :=
  shift (cellTileOf (evenTile (swapW (oddRun k))))
    ((oddQ (TwoThreeOrderedPhysicalJ1.twoExit k)).getD i.val 0)

/-- The child translation accompanying the standard quarter turn. -/
def turnOffset (k : ℕ) : Site := -tF ((parentsAt (exitWord k)).current .even)

/-- The translation is evaluated on the actual second-exit registers. -/
theorem turn_offset (k : ℕ) :
    turnOffset k = (3 * den k + 2, 3 * den k - 5) :=
  (TwoThreeOrderedPhysicalJ1.target_placements k).2.2

/-- Rotation sends each actual P index to its phase-zero Q index. -/
theorem rotated_copy (k : ℕ) (i : Fin 4) :
    shift (rotCells (shift (cellTileOf (oddTile (oddRun k)))
      ((evenP (exitWord k)).getD i.val 0))) (turnOffset k) =
      targetCells k (RotationOffsets.evenPToOddQ false i) := by
  have hp : (parentsAt (exitWord k)).odd = fracOdd (oddRun k) :=
    (WeakStepAssembly.regsAt_parents (exitWord k)).1 (oddRun k) (by rw [registers_exit])
  have ha := RotationOffsets.evenP_to_oddQ (exitWord k) i
  rw [TwoThreeOrderedPhysicalJ1.swapped_exit, ThreeTwoEven.phase_exit, hp] at ha
  change (oddQ (TwoThreeOrderedPhysicalJ1.twoExit k)).getD (RotationOffsets.evenPToOddQ false i) 0 =
    mulI ((evenP (exitWord k)).getD i.val 0) + tF (fracOdd (oddRun k)) -
      tF ((parentsAt (exitWord k)).current .even) at ha
  have hplaced : shift (rot (shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD i.val 0)))
        (turnOffset k) = shift (evenTile (swapW (oddRun k)))
        ((oddQ (TwoThreeOrderedPhysicalJ1.twoExit k)).getD (RotationOffsets.evenPToOddQ false i) 0) := by
    rw [turnOffset, rot_shift, (rot_standard_tiles (oddRun k)).1, shift_shift, shift_shift, ha]
    congr 1
    rw [show (parentsAt (oddRun k)).current .odd = fracOdd (oddRun k) from rfl]
    abel
  have cellTurn {X Y : Tile} (hXY : shift (rot X) (turnOffset k) = Y) :
      shift (rotCells (cellTileOf X)) (turnOffset k) = cellTileOf Y := by
    rw [← hXY, SeamSymm.cellTileOf_shift, SeamSymm.cellTileOf_rot]
    rfl
  have hc := cellTurn hplaced
  rw [SeamSymm.cellTileOf_shift, SeamSymm.cellTileOf_shift] at hc
  change shift (rotCells (shift (cellTileOf (oddTile (oddRun k)))
    ((evenP (exitWord k)).getD i.val 0))) (turnOffset k) =
    shift (cellTileOf (evenTile (swapW (oddRun k))))
      ((oddQ (TwoThreeOrderedPhysicalJ1.twoExit k)).getD (RotationOffsets.evenPToOddQ false i) 0) at hc
  exact hc

/-- The actual target Q[1]/Q[3] intersection in inverse-rotated coordinates. -/
theorem swapped_first_third_shared_cell_iff (k : ℕ) (z : Site) :
    (z ∈ targetCells k 1 ∧ z ∈ targetCells k 3) ↔
    let p := rotCInv (z - turnOffset k)
    p.2 = den k + 1 ∧ 1 ≤ p.1 ∧ p.1 ≤ den k + 1 := by
  have h0 := rotated_copy k (0 : Fin 4)
  have h2 := rotated_copy k (2 : Fin 4)
  change shift (rotCells (shift (cellTileOf (oddTile (oddRun k)))
    ((evenP (exitWord k)).getD 0 0))) (turnOffset k) = targetCells k 3 at h0
  change shift (rotCells (shift (cellTileOf (oddTile (oddRun k)))
    ((evenP (exitWord k)).getD 2 0))) (turnOffset k) = targetCells k 1 at h2
  rw [← h2, ← h0, Standard.mem_shift, Standard.mem_shift, mem_rotCells, mem_rotCells, and_comm]
  exact ThreeTwoEvenFirstThirdSharedCells.first_third_shared_cell_iff k _

/-- The original source witness rotates to this literal target common cell. -/
theorem swapped_first_third_witness (k : ℕ) :
    ((2 * den k, 3 * den k - 3) : Site) ∈ targetCells k 1 ∧
    ((2 * den k, 3 * den k - 3) : Site) ∈ targetCells k 3 := by
  have h0 := rotated_copy k (0 : Fin 4)
  have h2 := rotated_copy k (2 : Fin 4)
  change shift (rotCells (shift (cellTileOf (oddTile (oddRun k)))
    ((evenP (exitWord k)).getD 0 0))) (turnOffset k) = targetCells k 3 at h0
  change shift (rotCells (shift (cellTileOf (oddTile (oddRun k)))
    ((evenP (exitWord k)).getD 2 0))) (turnOffset k) = targetCells k 1 at h2
  have hp : ((2 * den k, 3 * den k - 3) : Site) =
      rotC (2, den k + 1) + turnOffset k := by
    rw [turn_offset]
    ext <;> simp [rotC, Prod.mk_add_mk] <;> ring
  rw [hp, ← h2, ← h0, Standard.mem_shift, Standard.mem_shift,
    add_sub_cancel_right, mem_rotCells, mem_rotCells, rotCInv_rotC, and_comm]
  exact SameParentSecondExit.first_third k

end FLatticePaper.Tiles.ThreeTwoSwappedFirstThirdSharedCells
