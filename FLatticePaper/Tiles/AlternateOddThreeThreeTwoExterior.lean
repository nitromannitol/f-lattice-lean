import FLatticePaper.Tiles.Even223RowHullRealization
import FLatticePaper.Tiles.AlternateRealizationEquivalence

/-! Literal odd [three,three,two] realization from the checked even [two,two,three] row hull. -/
namespace FLatticePaper.Tiles.AlternateOddThreeThreeTwoExterior
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard AlternateBoundaryIntersection AlternateRealizationEquivalence
open CellRealizationRowHull Even223CoreConnectivity Even223RowHullRealization

/-- The literal even source word swaps to the requested odd word. -/
theorem swap_word : swapW [Digit.two, Digit.two, Digit.three] =
    [Digit.three, Digit.three, Digit.two] := rfl

/-- The literal even source word satisfies the nonbase hypothesis. -/
theorem input_nonbase : ¬ IsBase [Digit.two, Digit.two, Digit.three] := by
  simp [IsBase]

set_option maxRecDepth 8192 in
/-- The actual odd [three,three,two] alternate piece has a simple cell realization. -/
theorem odd_three_three_two : ∃ T : CellTile, IsSimpleTile T ∧
    T.vertices ∩ JointFamilyPaper.paperJointData.altBdry (some [Digit.three, Digit.three, Digit.two]) true =
      oddBoundaryPiece [Digit.three, Digit.three, Digit.two] := by
  have h := (even_iff_swapped_odd [Digit.two, Digit.two, Digit.three] input_nonbase).mp
    ⟨rowHull tight, even_two_two_three_rowHull⟩
  simpa only [swap_word] using h

end FLatticePaper.Tiles.AlternateOddThreeThreeTwoExterior
