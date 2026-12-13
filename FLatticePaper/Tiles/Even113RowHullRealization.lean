import FLatticePaper.Tiles.Even113TightConnectivity
import FLatticePaper.Tiles.Even113RowFillSafety

/-! The literal even [one,one,three] realization by filling the tight rows. -/
namespace FLatticePaper.Tiles.Even113RowHullRealization
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open AlternateBoundaryIntersection CellRealizationRowHull Even113TightReconstruction
open Even113TightNonempty Even113TightConnectivity Even113RowFillSafety

set_option maxRecDepth 8192 in
/-- The row hull is simple and meets the actual alternate domain in precisely the prescribed piece. -/
theorem even_one_one_three_rowHull : IsSimpleTile (rowHull tight) ∧
    (rowHull tight).vertices ∩
      JointFamilyPaper.paperJointData.altBdry (some [Digit.one,Digit.one,Digit.three]) false =
      evenBoundaryPiece [Digit.one,Digit.one,Digit.three] := by
  change IsSimpleTile (rowHull tight) ∧
    (rowHull tight).vertices ∩
      JointFamilyPaper.paperJointData.altBdry (some [Digit.one,Digit.one,Digit.three]) false = required
  exact simple_realization_of_row_fill
    (C := tight)
    (A := JointFamilyPaper.paperJointData.altBdry (some [Digit.one,Digit.one,Digit.three]) false)
    (S := required)
    tight_nonempty tight_connected tight_intersection row_fill_safe

end FLatticePaper.Tiles.Even113RowHullRealization
