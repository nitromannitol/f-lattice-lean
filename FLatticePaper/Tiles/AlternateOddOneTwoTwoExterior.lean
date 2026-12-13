import FLatticePaper.Tiles.Even133RowHullRealization
import FLatticePaper.Tiles.AlternateRealizationEquivalence

/-! Literal odd [one,two,two] realization from the checked even [one,three,three] row hull. -/
namespace FLatticePaper.Tiles.AlternateOddOneTwoTwoExterior
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard AlternateBoundaryIntersection AlternateRealizationEquivalence
open CellRealizationRowHull Even133CoreConnectivity Even133RowHullRealization

/-- The literal even source word swaps to the requested odd word. -/
theorem swap_word : swapW [Digit.one, Digit.three, Digit.three] =
    [Digit.one, Digit.two, Digit.two] := rfl

/-- The literal even source word satisfies the nonbase hypothesis. -/
theorem input_nonbase : ¬ IsBase [Digit.one, Digit.three, Digit.three] := by
  simp [IsBase]

set_option maxRecDepth 8192 in
/-- The actual odd [one,two,two] alternate piece has a simple cell realization. -/
theorem odd_one_two_two : ∃ T : CellTile, IsSimpleTile T ∧
    T.vertices ∩ JointFamilyPaper.paperJointData.altBdry (some [Digit.one, Digit.two, Digit.two]) true =
      oddBoundaryPiece [Digit.one, Digit.two, Digit.two] := by
  have h := (even_iff_swapped_odd [Digit.one, Digit.three, Digit.three] input_nonbase).mp
    ⟨rowHull tight, even_one_three_three_rowHull⟩
  simpa only [swap_word] using h

end FLatticePaper.Tiles.AlternateOddOneTwoTwoExterior
