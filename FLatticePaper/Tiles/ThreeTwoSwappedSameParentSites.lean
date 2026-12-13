import FLatticePaper.Tiles.ThreeTwoSwappedFirstThirdSharedCells

/-! Site rotation and extreme same-parent separation at the second exit. -/
namespace FLatticePaper.Tiles.ThreeTwoSwappedSameParentSites

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue SurgicalWeak ThreeTwoEven

/-- Actual placed ordinary odd-parent sites. -/
def sourceSites (k : ℕ) (i : Fin 4) : Tile :=
  shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD i.val 0)

/-- Actual placed swapped even-parent sites. -/
def targetSites (k : ℕ) (i : Fin 4) : Tile :=
  shift (evenTile (swapW (oddRun k))) ((oddQ (TwoThreeOrderedPhysicalJ1.twoExit k)).getD i.val 0)

/-- The site rotation sends the ordinary index to its phase-zero swapped index. -/
theorem rotated_sites (k : ℕ) (i : Fin 4) :
    shift (rot (sourceSites k i)) (ThreeTwoSwappedFirstThirdSharedCells.turnOffset k) =
      targetSites k (RotationOffsets.evenPToOddQ false i) := by
  have hp : (parentsAt (exitWord k)).odd = fracOdd (oddRun k) :=
    (WeakStepAssembly.regsAt_parents (exitWord k)).1 (oddRun k) (by rw [registers_exit])
  have ha := RotationOffsets.evenP_to_oddQ (exitWord k) i
  rw [TwoThreeOrderedPhysicalJ1.swapped_exit, phase_exit, hp] at ha
  change (oddQ (TwoThreeOrderedPhysicalJ1.twoExit k)).getD (RotationOffsets.evenPToOddQ false i) 0 =
    mulI ((evenP (exitWord k)).getD i.val 0) + tF (fracOdd (oddRun k)) -
      tF ((parentsAt (exitWord k)).current .even) at ha
  rw [sourceSites, targetSites, ThreeTwoSwappedFirstThirdSharedCells.turnOffset, rot_shift, (rot_standard_tiles (oddRun k)).1,
    shift_shift, shift_shift, ha]
  congr 1
  rw [show (parentsAt (oddRun k)).current .odd = fracOdd (oddRun k) from rfl]
  abel

/-- At the ordinary exit the extreme copies have disjoint site sets. -/
theorem source_extreme_disjoint (k : ℕ) : Disjoint (sourceSites k 0) (sourceSites k 3) := by
  have hd : 4 ≤ den k := by dsimp [den, halfDen]; omega
  have ht : oddTile (oddRun k) = ladderF (den k) := by
    rw [oddRun, SiteBase.oddTile_rep_three (k + 1) (by omega)]
    congr 1
  apply Finset.disjoint_left.mpr
  rintro ⟨x, y⟩ h0 h3
  change (x, y) ∈ shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 0 0) at h0
  change (x, y) ∈ shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 3 0) at h3
  rw [Standard.mem_shift, p0, ht, Prod.mk_sub_mk, BaseTileProps.mem_ladderF_ab _ hd] at h0
  rw [Standard.mem_shift, p3, ht, Prod.mk_sub_mk, BaseTileProps.mem_ladderF_ab _ hd] at h3
  have h0y := h0.1.2.2.2
  have h3y := h3.1.2.2.1
  omega

/-- At the swapped exit the extreme copies likewise have disjoint site sets. -/
theorem target_extreme_disjoint (k : ℕ) : Disjoint (targetSites k 0) (targetSites k 3) := by
  have h0 := rotated_sites k (0 : Fin 4)
  have h3 := rotated_sites k (3 : Fin 4)
  change shift (rot (sourceSites k 0)) (ThreeTwoSwappedFirstThirdSharedCells.turnOffset k) = targetSites k 3 at h0
  change shift (rot (sourceSites k 3)) (ThreeTwoSwappedFirstThirdSharedCells.turnOffset k) = targetSites k 0 at h3
  rw [← h3, ← h0]
  apply Finset.disjoint_left.mpr
  intro z hz0 hz3
  rw [Standard.mem_shift, mem_rot] at hz0 hz3
  exact Finset.disjoint_left.mp (source_extreme_disjoint k) hz3 hz0

end FLatticePaper.Tiles.ThreeTwoSwappedSameParentSites
