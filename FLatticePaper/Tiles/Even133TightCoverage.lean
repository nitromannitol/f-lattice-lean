import FLatticePaper.Tiles.Even113RowFillSafety

/-! Exact tight-corner coverage for the literal even [one,three,three] boundary piece. -/
namespace FLatticePaper.Tiles.Even133TightCoverage
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause AlternateBoundaryIntersection
open Even211BoundaryCornerCoverage Even113TightReconstruction Even113RowFillSafety

/-- The literal ending-three source word is nonbase. -/
theorem input_nonbase : ¬ IsBase [Digit.one,Digit.three,Digit.three] := by
  simp [IsBase]

/-- The tight reconstruction has exactly the actual required vertices. -/
theorem tight_vertices :
    (cellTileOf (evenBoundaryPiece [Digit.one,Digit.three,Digit.three])).vertices =
      evenBoundaryPiece [Digit.one,Digit.three,Digit.three] :=
  vertices_of_cornercc _ (even_boundary_has_corner_cell [Digit.one,Digit.three,Digit.three])

/-- At this ending-three word the actual even alternate domain is the required piece. -/
theorem domain_eq_boundary :
    JointFamilyPaper.paperJointData.altBdry (some [Digit.one,Digit.three,Digit.three]) false =
      evenBoundaryPiece [Digit.one,Digit.three,Digit.three] :=
  even_domain_eq_standard_copies [Digit.one,Digit.three,Digit.three] input_nonbase rfl

end FLatticePaper.Tiles.Even133TightCoverage
