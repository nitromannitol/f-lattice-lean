import FLatticePaper.Tiles.Even211BoundaryCornerCoverage
import FLatticePaper.Tiles.CellReconstructionCornerContainment

/-! Tight cell reconstruction at the literal even [one,one,three] alternate piece. -/
namespace FLatticePaper.Tiles.Even113TightReconstruction
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause AlternateBoundaryIntersection Even211BoundaryCornerCoverage
open CellReconstructionCornerContainment

/-- The exact required site set in the actual even alternate boundary. -/
def required : Finset GInt := evenBoundaryPiece [Digit.one, Digit.one, Digit.three]

/-- The tight reconstruction: a cell is included exactly when all four corners are required. -/
def tight : CellTile := cellTileOf required

/-- A site set with corner cells is exactly the vertex set of its tight reconstruction. -/
theorem vertices_of_cornercc (S : Finset GInt) (hS : HasCornerCell S) :
    (cellTileOf S).vertices = S := by
  apply Finset.Subset.antisymm
  · have h := vertices_subset S ∅
    simpa only [Finset.sdiff_empty] using h
  · intro z hz
    obtain ⟨c,hzc,hcorn⟩ := hS z hz
    change z ∈ (cellTileOf S).biUnion cellCorners
    exact Finset.mem_biUnion.mpr ⟨c, (SubCriteria.mem_cellTileOf_iff S c).mpr hcorn, hzc⟩

/-- The tight candidate has precisely the required vertices. -/
theorem tight_vertices : tight.vertices = required :=
  vertices_of_cornercc required (even_boundary_has_corner_cell [Digit.one, Digit.one, Digit.three])

/-- The actual alternate domain meets the tight candidate in exactly the printed boundary piece. -/
theorem tight_intersection : tight.vertices ∩
    JointFamilyPaper.paperJointData.altBdry (some [Digit.one, Digit.one, Digit.three]) false =
      evenBoundaryPiece [Digit.one, Digit.one, Digit.three] := by
  rw [tight_vertices]
  change evenBoundaryPiece [Digit.one, Digit.one, Digit.three] ∩
    JointFamilyPaper.paperJointData.altBdry (some [Digit.one, Digit.one, Digit.three]) false =
      evenBoundaryPiece [Digit.one, Digit.one, Digit.three]
  exact even_boundary_intersection [Digit.one, Digit.one, Digit.three] (by simp [IsBase])

end FLatticePaper.Tiles.Even113TightReconstruction
