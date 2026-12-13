import FLatticePaper.Tiles.EvenEndingThreeRealization
import FLatticePaper.Tiles.AlternateRealizationEquivalence

/-! Uniform odd alternate boundary realizations for nonbase length-three words ending in two. -/
namespace FLatticePaper.Tiles.OddEndingTwoRealization
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause AlternateBoundaryIntersection AlternateRealizationEquivalence
open EvenEndingThreeRealization

/-- Each nonbase length-three word ending in two has the prescribed simple realization. -/
theorem odd_ending_two (a b : Digit) (h : ¬ IsBase [a,b,Digit.two]) :
    ∃ T : CellTile, IsSimpleTile T ∧
      T.vertices ∩ JointFamilyPaper.paperJointData.altBdry (some [a,b,Digit.two]) true =
        oddBoundaryPiece [a,b,Digit.two] := by
  have hw : ¬ IsBase (swapW [a,b,Digit.two]) := by
    intro hb
    apply h
    simpa only [JointRot.swapW_swapW'] using JointRot.isBase_swapW hb
  have hw' : ¬ IsBase [Digit.swapTwoThree a,Digit.swapTwoThree b,Digit.three] := hw
  have he := even_ending_three (Digit.swapTwoThree a) (Digit.swapTwoThree b) hw'
  have ho := (even_iff_swapped_odd (swapW [a,b,Digit.two]) hw).mp he
  simpa only [JointRot.swapW_swapW'] using ho
end FLatticePaper.Tiles.OddEndingTwoRealization
