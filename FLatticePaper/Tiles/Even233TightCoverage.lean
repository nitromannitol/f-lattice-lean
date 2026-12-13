import FLatticePaper.Tiles.Even113RowFillSafety

/-! Exact tight-corner coverage for the literal even [two,three,three] boundary piece. -/
namespace FLatticePaper.Tiles.Even233TightCoverage
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause AlternateBoundaryIntersection
open Even211BoundaryCornerCoverage Even113TightReconstruction Even113RowFillSafety

/-- The literal ending-three source word is nonbase. -/
theorem input_nonbase : ¬ IsBase [Digit.two,Digit.three,Digit.three] := by
  simp [IsBase]

/-- The literal alternate type is the final digit three. -/
theorem input_type : SurgicalAlt.altTypeOf [Digit.two,Digit.three,Digit.three] = some Digit.three := rfl

/-- The tight reconstruction has exactly the actual required vertices. -/
theorem tight_vertices :
    (cellTileOf (evenBoundaryPiece [Digit.two,Digit.three,Digit.three])).vertices =
      evenBoundaryPiece [Digit.two,Digit.three,Digit.three] :=
  vertices_of_cornercc _ (even_boundary_has_corner_cell [Digit.two,Digit.three,Digit.three])

/-- At this ending-three word the actual even alternate domain is the required piece. -/
theorem domain_eq_boundary :
    JointFamilyPaper.paperJointData.altBdry (some [Digit.two,Digit.three,Digit.three]) false =
      evenBoundaryPiece [Digit.two,Digit.three,Digit.three] :=
  even_domain_eq_standard_copies [Digit.two,Digit.three,Digit.three] input_nonbase input_type

end FLatticePaper.Tiles.Even233TightCoverage
