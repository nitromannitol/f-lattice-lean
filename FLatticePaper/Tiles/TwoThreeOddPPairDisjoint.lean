import FLatticePaper.Tiles.ThreeTwoEvenQPairDisjoint
import FLatticePaper.Tiles.TwoThreeOrderedPhysicalJ1

/-! The two actual odd-parent copies at the second swapped odd exit. -/
namespace FLatticePaper.Tiles.TwoThreeOddPPairDisjoint

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue ThreeTwoEven BoundaryTransport

private theorem turned_copy (k : ℕ) (i : Fin 2) :
    shift (rot (shift (evenTile (evenRun k)) ((evenQ (exitWord k)).getD i 0)))
        (-tF ((parentsAt (exitWord k)).current .even)) =
      shift (oddTile (swapW (evenRun k)))
        ((oddP (TwoThreeOrderedPhysicalJ1.twoExit k)).getD i 0) := by
  have hq : (parentsAt (exitWord k)).even = fracEven (evenRun k) :=
    (WeakStepAssembly.regsAt_parents (exitWord k)).2 (evenRun k) (by rw [registers_exit])
  have ha := RotationOffsets.evenQ_to_oddP (exitWord k) i
  rw [TwoThreeOrderedPhysicalJ1.swapped_exit, phase_exit, hq] at ha
  have hi : RotationOffsets.evenQToOddP (0 == 1) i = i := by fin_cases i <;> decide
  rw [hi] at ha
  rw [rot_shift, (rot_standard_tiles (evenRun k)).2, shift_shift, shift_shift, ha]
  congr 1
  rw [show (parentsAt (evenRun k)).current .even = fracEven (evenRun k) from rfl]
  abel

/-- Rotation preserves the disjointness of the two actual source site copies. -/
theorem p_sites_disjoint (k : ℕ) :
    Disjoint
      (shift (oddTile (swapW (evenRun k)))
        ((oddP (TwoThreeOrderedPhysicalJ1.twoExit k)).getD 0 0))
      (shift (oddTile (swapW (evenRun k)))
        ((oddP (TwoThreeOrderedPhysicalJ1.twoExit k)).getD 1 0)) := by
  change Disjoint
    (shift (oddTile (swapW (evenRun k)))
      ((oddP (TwoThreeOrderedPhysicalJ1.twoExit k)).getD (↑(0 : Fin 2)) 0))
    (shift (oddTile (swapW (evenRun k)))
      ((oddP (TwoThreeOrderedPhysicalJ1.twoExit k)).getD (↑(1 : Fin 2)) 0))
  rw [← turned_copy k 0, ← turned_copy k 1]
  exact Finset.disjoint_left.mpr fun _ hx hy =>
    Finset.disjoint_left.mp (ThreeTwoEvenQPairDisjoint.q_sites_disjoint k)
      (by rwa [mem_shift, mem_rot] at hx) (by rwa [mem_shift, mem_rot] at hy)

/-- The two actual swapped placements have disjoint cell sets. -/
theorem p_cells_disjoint (k : ℕ) :
    Disjoint
      (shift (cellTileOf (oddTile (swapW (evenRun k))))
        ((oddP (TwoThreeOrderedPhysicalJ1.twoExit k)).getD 0 0))
      (shift (cellTileOf (oddTile (swapW (evenRun k))))
        ((oddP (TwoThreeOrderedPhysicalJ1.twoExit k)).getD 1 0)) := by
  apply Finset.disjoint_left.mpr
  intro z h0 h1
  have site_of_cell {a : Site}
      (h : z ∈ shift (cellTileOf (oddTile (swapW (evenRun k)))) a) :
      z ∈ shift (oddTile (swapW (evenRun k))) a := by
    rw [Standard.mem_shift] at h ⊢
    exact ((BaseCellIdentities.mem_cellTileOf _ _).1 h).1
  exact Finset.disjoint_left.mp (p_sites_disjoint k) (site_of_cell h0) (site_of_cell h1)

end FLatticePaper.Tiles.TwoThreeOddPPairDisjoint
