import FLatticePaper.Tiles.Even233RowHullRealization
import FLatticePaper.Tiles.AlternateRealizationEquivalence

/-! Literal odd [three,two,two] realization from the checked even [two,three,three] row hull. -/
namespace FLatticePaper.Tiles.AlternateOddThreeTwoTwoExterior
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard AlternateBoundaryIntersection AlternateRealizationEquivalence
open CellRealizationRowHull Even233CoreConnectivity Even233RowHullRealization

/-- The literal even source word swaps to the requested odd word. -/
theorem swap_word : swapW [Digit.two, Digit.three, Digit.three] =
    [Digit.three, Digit.two, Digit.two] := rfl

/-- The literal even source word satisfies the nonbase hypothesis. -/
theorem input_nonbase : ¬ IsBase [Digit.two, Digit.three, Digit.three] := by
  simp [IsBase]

set_option maxRecDepth 8192 in
/-- The actual odd [three,two,two] alternate piece has a simple cell realization. -/
theorem odd_three_two_two : ∃ T : CellTile, IsSimpleTile T ∧
    T.vertices ∩ JointFamilyPaper.paperJointData.altBdry (some [Digit.three, Digit.two, Digit.two]) true =
      oddBoundaryPiece [Digit.three, Digit.two, Digit.two] := by
  have h := (even_iff_swapped_odd [Digit.two, Digit.three, Digit.three] input_nonbase).mp
    ⟨rowHull tight, even_two_three_three_rowHull⟩
  simpa only [swap_word] using h

end FLatticePaper.Tiles.AlternateOddThreeTwoTwoExterior
