import FLatticePaper.Tiles.TwoOneEvenSameParentPhysicalDispatch
import FLatticePaper.Tiles.ThreeOneOddFirstFourthCommonGeometry

/-! Shared sites and cell origins of the first swapped-even P1/P2 copies. -/
namespace FLatticePaper.Tiles.TwoOneEvenMiddleCommonGeometry

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SurgicalWeak ChildGlue BoundaryTransport ThreeOneHorizontal
open TwoOneEvenSameParentPhysicalDispatch

def targetSites (k : ℕ) (i : Fin 4) : Tile :=
  shift (oddTile (swapW (run k))) ((evenP (TwoOneOrderedPhysicalJ1.twoExit k)).getD i.val 0)

/-- The actual site copy follows the same placement as the checked cell rotation. -/
theorem rotated_site_copy (k : ℕ) (i : Fin 4) :
    shift (rot (shift (evenTile (run k)) ((oddQ (exitWord k)).getD i.val 0))) (turnOffset k) =
      targetSites k (flip i) := by
  have hs : phase (exitWord k) = 1 := by simp [exitWord, run, phase, List.count_replicate]
  have hp : (parentsAt (exitWord k)).even = fracEven (run k) :=
    (WeakStepAssembly.regsAt_parents (exitWord k)).2 (run k) (by rw [registers_exit])
  have ha := RotationOffsets.oddQ_to_evenP (exitWord k) i
  rw [TwoOneOrderedPhysicalJ1.swapped_exit, hs, hp] at ha
  change (evenP (TwoOneOrderedPhysicalJ1.twoExit k)).getD (flip i) 0 = _ at ha
  change shift (rot (shift (evenTile (run k)) ((oddQ (exitWord k)).getD i.val 0)))
    (-tF ((parentsAt (exitWord k)).current .odd)) =
    shift (oddTile (swapW (run k))) ((evenP (TwoOneOrderedPhysicalJ1.twoExit k)).getD (flip i).val 0)
  rw [rot_shift, (rot_standard_tiles (run k)).2, shift_shift, shift_shift, ha]
  congr 1
  rw [show (parentsAt (run k)).current .even = fracEven (run k) from rfl]
  abel

/-- Shared physical sites in the actual P1/P2 placements. -/
theorem shared_site_iff (k : ℕ) (z : Site) :
    (z ∈ targetSites k 1 ∧ z ∈ targetSites k 2) ↔
    denominator k - 1 ≤ z.1 ∧ z.1 ≤ denominator k + 1 ∧
      3 * denominator k - 1 ≤ z.2 ∧ z.2 ≤ 3 * denominator k + 1 := by
  have h3 := rotated_site_copy k (3 : Fin 4)
  have h0 := rotated_site_copy k (0 : Fin 4)
  change shift (rot (shift (evenTile (run k)) ((oddQ (exitWord k)).getD 3 0))) (turnOffset k) = targetSites k 1 at h3
  change shift (rot (shift (evenTile (run k)) ((oddQ (exitWord k)).getD 0 0))) (turnOffset k) = targetSites k 2 at h0
  rw [← h3, ← h0, Standard.mem_shift, Standard.mem_shift, Standard.mem_rot, Standard.mem_rot]
  rw [and_comm, ThreeOneOddFirstFourthCommonGeometry.shared_site_iff]
  rcases z with ⟨x, y⟩
  simp only [turn_offset, Prod.mk_sub_mk]
  omega

/-- Shared lower-left cell origins use the affine cell rotation. -/
theorem shared_cell_iff (k : ℕ) (z : Site) :
    (z ∈ targetCells k 1 ∧ z ∈ targetCells k 2) ↔
    denominator k - 1 ≤ z.1 ∧ z.1 ≤ denominator k ∧
      3 * denominator k - 1 ≤ z.2 ∧ z.2 ≤ 3 * denominator k := by
  have h3 := rotated_copy k (3 : Fin 4)
  have h0 := rotated_copy k (0 : Fin 4)
  change shift (rotCells (shift (cellTileOf (evenTile (run k))) ((oddQ (exitWord k)).getD 3 0))) (turnOffset k) = targetCells k 1 at h3
  change shift (rotCells (shift (cellTileOf (evenTile (run k))) ((oddQ (exitWord k)).getD 0 0))) (turnOffset k) = targetCells k 2 at h0
  rw [← h3, ← h0, Standard.mem_shift, Standard.mem_shift, mem_rotCells, mem_rotCells]
  rw [and_comm, ThreeOneOddFirstFourthCommonGeometry.shared_cell_iff]
  rcases z with ⟨x, y⟩
  simp only [turn_offset, Prod.mk_sub_mk, rotCInv]
  omega

end FLatticePaper.Tiles.TwoOneEvenMiddleCommonGeometry
