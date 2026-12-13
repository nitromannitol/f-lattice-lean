import FLatticePaper.Tiles.ThreeOneEvenMiddleSharedCells
import FLatticePaper.Tiles.TwoOneOrderedPhysicalJ1

/-! The actual swapped odd-child Q[0]/Q[3] common cells at the first exit. -/
namespace FLatticePaper.Tiles.ThreeOneSwappedMiddleSharedCells

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SurgicalWeak ChildGlue BoundaryTransport ThreeOneHorizontal

/-- Actual repeated even-parent cells in the swapped odd child. -/
def targetCells (k : ℕ) (i : Fin 4) : CellTile :=
  shift (cellTileOf (evenTile (swapW (run k))))
    ((oddQ (TwoOneOrderedPhysicalJ1.twoExit k)).getD i.val 0)

/-- The child translation accompanying the standard quarter turn. -/
def turnOffset (k : ℕ) : Site := -tF ((parentsAt (exitWord k)).current .even)

/-- The translation is evaluated on the actual first-exit registers. -/
theorem turn_offset (k : ℕ) :
    turnOffset k = (3 * denominator k + 4, 3 * denominator k - 3) := by
  have hp : (parentsAt (exitWord k)).odd = ⟨1, denominator k⟩ := by
    dsimp [exitWord, run, denominator]
    rw [parentsAt_append_singleton]
    exact BaseTileProps.cur_odd_three (k + 1)
  have hq : (parentsAt (exitWord k)).even = ⟨1, denominator k + 1⟩ := by
    dsimp [exitWord, run, denominator]
    rw [parentsAt_append_singleton]
    change (parentsAt (List.replicate (k + 1) Digit.three)).current .even = _
    rw [BaseTileProps.cur_even_three]
    congr 1
  ext <;> simp [turnOffset, Parents.current, Parents.combine, hp, hq, tF, tV] <;> ring

/-- Rotation sends each actual P index to the phase-one Q index. -/
theorem rotated_copy (k : ℕ) (i : Fin 4) :
    shift (rotCells (shift (cellTileOf (oddTile (run k)))
      ((evenP (exitWord k)).getD i.val 0))) (turnOffset k) =
      targetCells k (RotationOffsets.evenPToOddQ true i) := by
  have hs : phase (exitWord k) = 1 := by simp [exitWord, run, phase, List.count_replicate]
  have hp : (parentsAt (exitWord k)).odd = fracOdd (run k) :=
    (WeakStepAssembly.regsAt_parents (exitWord k)).1 (run k) (by rw [registers_exit])
  have ha := RotationOffsets.evenP_to_oddQ (exitWord k) i
  rw [TwoOneOrderedPhysicalJ1.swapped_exit, hs, hp] at ha
  change (oddQ (TwoOneOrderedPhysicalJ1.twoExit k)).getD (RotationOffsets.evenPToOddQ true i) 0 =
    mulI ((evenP (exitWord k)).getD i.val 0) + tF (fracOdd (run k)) -
      tF ((parentsAt (exitWord k)).current .even) at ha
  have hplaced : shift (rot (shift (oddTile (run k)) ((evenP (exitWord k)).getD i.val 0)))
        (turnOffset k) = shift (evenTile (swapW (run k)))
        ((oddQ (TwoOneOrderedPhysicalJ1.twoExit k)).getD (RotationOffsets.evenPToOddQ true i) 0) := by
    rw [turnOffset, rot_shift, (rot_standard_tiles (run k)).1, shift_shift, shift_shift, ha]
    congr 1
    rw [show (parentsAt (run k)).current .odd = fracOdd (run k) from rfl]
    abel
  have cellTurn {X Y : Tile} (hXY : shift (rot X) (turnOffset k) = Y) :
      shift (rotCells (cellTileOf X)) (turnOffset k) = cellTileOf Y := by
    rw [← hXY, SeamSymm.cellTileOf_shift, SeamSymm.cellTileOf_rot]
    rfl
  have hc := cellTurn hplaced
  rw [SeamSymm.cellTileOf_shift, SeamSymm.cellTileOf_shift] at hc
  change shift (rotCells (shift (cellTileOf (oddTile (run k)))
    ((evenP (exitWord k)).getD i.val 0))) (turnOffset k) =
    shift (cellTileOf (evenTile (swapW (run k))))
      ((oddQ (TwoOneOrderedPhysicalJ1.twoExit k)).getD (RotationOffsets.evenPToOddQ true i) 0) at hc
  exact hc

/-- The target common cells, stated in the inverse-rotated source coordinates. -/
theorem swapped_middle_shared_cell_iff (k : ℕ) (z : Site) :
    (z ∈ targetCells k 0 ∧ z ∈ targetCells k 3) ↔
    let p := rotCInv (z - turnOffset k)
    (p.2 = denominator k + 3 ∧ 1 ≤ p.1 ∧ p.1 ≤ denominator k - 1) ∨
    (denominator k + 4 ≤ p.2 ∧ p.2 ≤ 2 * denominator k + 1 ∧
      denominator k + 5 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 2 * denominator k + 3) ∨
    (p.2 = 2 * denominator k + 2 ∧ 4 - denominator k ≤ p.1 ∧ p.1 ≤ 2) := by
  have h1 := rotated_copy k (1 : Fin 4)
  have h2 := rotated_copy k (2 : Fin 4)
  change shift (rotCells (shift (cellTileOf (oddTile (run k)))
    ((evenP (exitWord k)).getD 1 0))) (turnOffset k) = targetCells k 0 at h1
  change shift (rotCells (shift (cellTileOf (oddTile (run k)))
    ((evenP (exitWord k)).getD 2 0))) (turnOffset k) = targetCells k 3 at h2
  rw [← h1, ← h2, Standard.mem_shift, Standard.mem_shift, mem_rotCells, mem_rotCells]
  exact ThreeOneEvenMiddleSharedCells.middle_shared_cell_iff k _

/-- The original shared cell turns into this literal common target cell. -/
theorem swapped_middle_witness (k : ℕ) :
    ((2 * denominator k, 3 * denominator k - 1) : Site) ∈ targetCells k 0 ∧
    ((2 * denominator k, 3 * denominator k - 1) : Site) ∈ targetCells k 3 := by
  have h1 := rotated_copy k (1 : Fin 4)
  have h2 := rotated_copy k (2 : Fin 4)
  change shift (rotCells (shift (cellTileOf (oddTile (run k)))
    ((evenP (exitWord k)).getD 1 0))) (turnOffset k) = targetCells k 0 at h1
  change shift (rotCells (shift (cellTileOf (oddTile (run k)))
    ((evenP (exitWord k)).getD 2 0))) (turnOffset k) = targetCells k 3 at h2
  have hp : ((2 * denominator k, 3 * denominator k - 1) : Site) =
      rotC (2, denominator k + 3) + turnOffset k := by
    rw [turn_offset]
    ext <;> simp [rotC, Prod.mk_add_mk] <;> ring
  rw [hp, ← h1, ← h2, Standard.mem_shift, Standard.mem_shift,
    add_sub_cancel_right, mem_rotCells, mem_rotCells, rotCInv_rotC]
  exact SameParentFirstExit.even_child_middle_cell k

end FLatticePaper.Tiles.ThreeOneSwappedMiddleSharedCells
