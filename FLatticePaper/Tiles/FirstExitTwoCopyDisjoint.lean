import FLatticePaper.Tiles.ThreeOneOddOrderedDispatch
import FLatticePaper.Tiles.TwoOneOrderedPhysicalJ1
import FLatticePaper.Tiles.TwoOneReflectedPhysicalJ1
import FLatticePaper.Tiles.SubCriteria

/-! Disjointness of the two actual copies of the same parent at the first ordinary and swapped exits. -/

namespace FLatticePaper.Tiles.FirstExitTwoCopyDisjoint

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteInduction SurgicalWeak JointRot ChildGlue ThreeOneHorizontal

def ordinarySites (k : ℕ) (i : Fin 2) : Tile :=
  shift (oddTile (run k)) ((oddP (exitWord k)).getD i.val 0)

def swappedSites (k : ℕ) (i : Fin 2) : Tile :=
  shift (evenTile (swapW (run k))) ((evenQ (TwoOneOrderedPhysicalJ1.twoExit k)).getD i.val 0)

theorem ordinary_sites_disjoint (k : ℕ) : Disjoint (ordinarySites k 0) (ordinarySites k 1) := by
  have hd : 4 ≤ denominator k := by dsimp [denominator]; omega
  have htile : oddTile (run k) = ladderF (denominator k) :=
    SiteBase.oddTile_rep_three (k + 1) (by omega)
  apply Finset.disjoint_left.mpr
  intro p h0 h1
  obtain ⟨x, y⟩ := p
  change (x,y) ∈ shift (oddTile (run k)) ((oddP (exitWord k)).getD 0 0) at h0
  change (x,y) ∈ shift (oddTile (run k)) ((oddP (exitWord k)).getD 1 0) at h1
  rw [(ThreeOneVerticalPhysicalJ0.actual_offsets k).1, mem_shift, sub_zero,
    htile, BaseTileProps.mem_ladderF_ab _ hd] at h0
  rw [(ThreeOneVerticalReflectedJ0.reflected_placements k).1, mem_shift,
    htile, Prod.mk_sub_mk, BaseTileProps.mem_ladderF_ab _ hd] at h1
  have hupper := h0.1.2.2.2
  have hlower := h1.1.2.2.1
  omega

/-- Phase one preserves the two-copy index when the ordinary P copies become swapped Q copies. -/
theorem swapped_copy (k : ℕ) (i : Fin 2) :
    shift (rot (ordinarySites k i)) (TwoOneOrderedPhysicalJ1.turnOffset k) = swappedSites k i := by
  have hphase : phase (exitWord k) = 1 := by
    simp [exitWord, run, phase, List.count_replicate]
  have hi : (RotationOffsets.oddPToEvenQ (phase (exitWord k) == 1) i).val = i.val := by
    rw [hphase]
    fin_cases i <;> decide
  have hp : (parentsAt (exitWord k)).odd = fracOdd (run k) :=
    (WeakStepAssembly.regsAt_parents (exitWord k)).1 _ (by rw [registers_exit])
  have ho := RotationOffsets.oddP_to_evenQ (exitWord k) i
  rw [hi, TwoOneOrderedPhysicalJ1.swapped_exit, hp] at ho
  unfold ordinarySites swappedSites TwoOneOrderedPhysicalJ1.turnOffset
  rw [rot_shift, (rot_standard_tiles (run k)).1, shift_shift, shift_shift, ho]
  congr 1
  simp only [fracOdd]
  abel

theorem swapped_sites_disjoint (k : ℕ) : Disjoint (swappedSites k 0) (swappedSites k 1) := by
  rw [← swapped_copy k 0, ← swapped_copy k 1]
  exact Finset.disjoint_left.mpr fun _ h0 h1 =>
    Finset.disjoint_left.mp (ordinary_sites_disjoint k)
      (by rwa [mem_shift, mem_rot] at h0) (by rwa [mem_shift, mem_rot] at h1)

private theorem cells_disjoint {T U : Tile} (h : Disjoint T U) :
    Disjoint (cellTileOf T) (cellTileOf U) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have hc : p ∈ cellCorners p := by simp [cellCorners]
  exact Finset.disjoint_left.mp h
    ((SubCriteria.mem_cellTileOf_iff T p).1 hp hc)
    ((SubCriteria.mem_cellTileOf_iff U p).1 hq hc)

theorem ordinary_cells_disjoint (k : ℕ) :
    Disjoint (ThreeOneOddOrderedDispatch.oddCells k 0) (ThreeOneOddOrderedDispatch.oddCells k 1) := by
  change Disjoint
    (shift (cellTileOf (oddTile (run k))) ((oddP (exitWord k)).getD 0 0))
    (shift (cellTileOf (oddTile (run k))) ((oddP (exitWord k)).getD 1 0))
  have h := cells_disjoint (ordinary_sites_disjoint k)
  change Disjoint
    (cellTileOf (shift (oddTile (run k)) ((oddP (exitWord k)).getD 0 0)))
    (cellTileOf (shift (oddTile (run k)) ((oddP (exitWord k)).getD 1 0))) at h
  rw [SeamSymm.cellTileOf_shift, SeamSymm.cellTileOf_shift] at h
  simpa only [shift] using h

theorem swapped_cells_disjoint (k : ℕ) :
    Disjoint
      (shift (cellTileOf (evenTile (swapW (run k)))) ((evenQ (TwoOneOrderedPhysicalJ1.twoExit k)).getD 0 0))
      (shift (cellTileOf (evenTile (swapW (run k)))) ((evenQ (TwoOneOrderedPhysicalJ1.twoExit k)).getD 1 0)) := by
  have h := cells_disjoint (swapped_sites_disjoint k)
  change Disjoint
    (cellTileOf (shift (evenTile (swapW (run k))) ((evenQ (TwoOneOrderedPhysicalJ1.twoExit k)).getD 0 0)))
    (cellTileOf (shift (evenTile (swapW (run k))) ((evenQ (TwoOneOrderedPhysicalJ1.twoExit k)).getD 1 0))) at h
  rw [SeamSymm.cellTileOf_shift, SeamSymm.cellTileOf_shift] at h
  simpa only [shift] using h

/-- The actual ordinary P and swapped Q offsets. -/
theorem actual_offsets (k : ℕ) :
    (oddP (exitWord k)).getD 0 0 = 0 ∧
    (oddP (exitWord k)).getD 1 0 = (denominator k + 2,denominator k + 4) ∧
    (evenQ (TwoOneOrderedPhysicalJ1.twoExit k)).getD 0 0 = (denominator k + 2,denominator k) ∧
    (evenQ (TwoOneOrderedPhysicalJ1.twoExit k)).getD 1 0 = (-2,2 * denominator k + 2) := by
  exact ⟨(ThreeOneVerticalPhysicalJ0.actual_offsets k).1,
    (ThreeOneVerticalReflectedJ0.reflected_placements k).1,
    (TwoOneOrderedPhysicalJ1.target_placements k).2.1,
    (TwoOneReflectedPhysicalJ1.target_placements k).2⟩

/-- All actual placements and site and cell disjointness at k=0. -/
theorem zero_case :
    (oddP (exitWord 0)).getD 0 0 = 0 ∧ (oddP (exitWord 0)).getD 1 0 = (6,8) ∧
    (evenQ (TwoOneOrderedPhysicalJ1.twoExit 0)).getD 0 0 = (6,4) ∧
    (evenQ (TwoOneOrderedPhysicalJ1.twoExit 0)).getD 1 0 = (-2,10) ∧
    Disjoint (ordinarySites 0 0) (ordinarySites 0 1) ∧
    Disjoint (swappedSites 0 0) (swappedSites 0 1) ∧
    Disjoint (ThreeOneOddOrderedDispatch.oddCells 0 0) (ThreeOneOddOrderedDispatch.oddCells 0 1) ∧
    Disjoint
      (shift (cellTileOf (evenTile (swapW (run 0)))) ((evenQ (TwoOneOrderedPhysicalJ1.twoExit 0)).getD 0 0))
      (shift (cellTileOf (evenTile (swapW (run 0)))) ((evenQ (TwoOneOrderedPhysicalJ1.twoExit 0)).getD 1 0)) := by
  have h := actual_offsets 0
  refine ⟨h.1,?_,?_,?_,ordinary_sites_disjoint 0,swapped_sites_disjoint 0,
    ordinary_cells_disjoint 0,swapped_cells_disjoint 0⟩
  · simpa [denominator] using h.2.1
  · simpa [denominator] using h.2.2.1
  · simpa [denominator] using h.2.2.2


end FLatticePaper.Tiles.FirstExitTwoCopyDisjoint
