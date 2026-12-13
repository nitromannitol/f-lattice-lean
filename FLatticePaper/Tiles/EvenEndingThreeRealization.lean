import FLatticePaper.Tiles.Even113RowHullRealization
import FLatticePaper.Tiles.Even123RowHullRealization
import FLatticePaper.Tiles.Even133RowHullRealization
import FLatticePaper.Tiles.Even213RowHullRealization
import FLatticePaper.Tiles.Even223RowHullRealization
import FLatticePaper.Tiles.Even233RowHullRealization
import FLatticePaper.Tiles.Even313RowHullRealization
import FLatticePaper.Tiles.Even323RowHullRealization

/-! Simple even alternate boundary realizations for nonbase three-digit words ending in three. -/
namespace FLatticePaper.Tiles.EvenEndingThreeRealization
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause AlternateBoundaryIntersection CellRealizationRowHull

/-- Each nonbase length-three word ending in three has the prescribed simple realization. -/
theorem even_ending_three (a b : Digit) (h : ¬ IsBase [a,b,Digit.three]) :
    ∃ T : CellTile, IsSimpleTile T ∧
      T.vertices ∩ JointFamilyPaper.paperJointData.altBdry (some [a,b,Digit.three]) false =
        evenBoundaryPiece [a,b,Digit.three] := by
  cases a <;> cases b
  · exact ⟨rowHull Even113TightReconstruction.tight, Even113RowHullRealization.even_one_one_three_rowHull⟩
  · exact ⟨rowHull Even123ArithmeticReader.tight, Even123RowHullRealization.even_one_two_three_rowHull⟩
  · exact ⟨rowHull Even133CoreConnectivity.tight, Even133RowHullRealization.even_one_three_three_rowHull⟩
  · exact ⟨rowHull Even213CoreConnectivity.tight, Even213RowHullRealization.even_two_one_three_rowHull⟩
  · exact ⟨rowHull Even223CoreConnectivity.tight, Even223RowHullRealization.even_two_two_three_rowHull⟩
  · exact ⟨rowHull Even233CoreConnectivity.tight, Even233RowHullRealization.even_two_three_three_rowHull⟩
  · exact ⟨rowHull Even313CoreConnectivity.tight, Even313RowHullRealization.even_three_one_three_rowHull⟩
  · exact ⟨rowHull Even323CoreConnectivity.tight, Even323RowHullRealization.even_three_two_three_rowHull⟩
  · exfalso
    apply h
    simp [IsBase]
end FLatticePaper.Tiles.EvenEndingThreeRealization
