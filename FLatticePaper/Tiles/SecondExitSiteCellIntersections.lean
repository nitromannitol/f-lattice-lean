import FLatticePaper.Tiles.ThreeTwoSwappedSameParentSites
import FLatticePaper.Tiles.SubCriteria

/-! Intersections of actual placed site copies reconstruct the common cells at the second exits. -/
namespace FLatticePaper.Tiles.SecondExitSiteCellIntersections

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue ThreeTwoEven ThreeTwoSwappedSameParentSites
open ThreeTwoSwappedFirstThirdSharedCells

private theorem reconstruct_intersection (A B : Tile) :
    cellTileOf (A ∩ B) = cellTileOf A ∩ cellTileOf B := by
  ext c
  simp only [Finset.mem_inter, SubCriteria.mem_cellTileOf_iff]
  constructor
  · intro h
    exact ⟨fun _ hc => (Finset.mem_inter.mp (h hc)).1,
      fun _ hc => (Finset.mem_inter.mp (h hc)).2⟩
  · rintro ⟨ha, hb⟩ x hx
    exact Finset.mem_inter.mpr ⟨ha hx, hb hx⟩

/-- Reconstructing from two actual ordinary placed site sets gives their shared cells. -/
theorem ordinary (k : ℕ) (i j : Fin 4) :
    cellTileOf (sourceSites k i ∩ sourceSites k j) =
      shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD i.val 0) ∩
      shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD j.val 0) := by
  simp only [reconstruct_intersection, sourceSites, SeamSymm.cellTileOf_shift]
  rfl

/-- The same reconstruction holds for the actual swapped Q-copy pair. -/
theorem swapped (k : ℕ) (i j : Fin 4) :
    cellTileOf (targetSites k i ∩ targetSites k j) = targetCells k i ∩ targetCells k j := by
  simp only [reconstruct_intersection, targetSites, targetCells, SeamSymm.cellTileOf_shift]
  rfl

end FLatticePaper.Tiles.SecondExitSiteCellIntersections
