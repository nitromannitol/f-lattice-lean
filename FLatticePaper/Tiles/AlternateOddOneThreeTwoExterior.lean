import FLatticePaper.Tiles.Even123RowHullRealization
import FLatticePaper.Tiles.AlternateRealizationEquivalence

/-! Literal odd [one,three,two] realization from the checked even [one,two,three] row hull. -/
namespace FLatticePaper.Tiles.AlternateOddOneThreeTwoExterior
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard AlternateBoundaryIntersection AlternateRealizationEquivalence
open CellRealizationRowHull Even123ArithmeticReader Even123RowHullRealization

/-- The literal even source word swaps to the requested odd word. -/
theorem swap_word : swapW [Digit.one, Digit.two, Digit.three] =
    [Digit.one, Digit.three, Digit.two] := rfl

/-- The literal even source word satisfies the nonbase hypothesis. -/
theorem input_nonbase : ¬ IsBase [Digit.one, Digit.two, Digit.three] := by
  simp [IsBase]

set_option maxRecDepth 8192 in
/-- The actual odd [one,three,two] alternate piece has a simple cell realization. -/
theorem odd_one_three_two : ∃ T : CellTile, IsSimpleTile T ∧
    T.vertices ∩ JointFamilyPaper.paperJointData.altBdry (some [Digit.one, Digit.three, Digit.two]) true =
      oddBoundaryPiece [Digit.one, Digit.three, Digit.two] := by
  have h := (even_iff_swapped_odd [Digit.one, Digit.two, Digit.three] input_nonbase).mp
    ⟨rowHull tight, even_one_two_three_rowHull⟩
  simpa only [swap_word] using h

end FLatticePaper.Tiles.AlternateOddOneThreeTwoExterior
