import FLatticePaper.Tiles.Even313RowHullRealization
import FLatticePaper.Tiles.AlternateRealizationEquivalence

/-! Literal odd [two,one,two] realization from the checked even [three,one,three] row hull. -/
namespace FLatticePaper.Tiles.AlternateOddTwoOneTwoExterior
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard AlternateBoundaryIntersection AlternateRealizationEquivalence
open CellRealizationRowHull Even313CoreConnectivity Even313RowHullRealization

/-- The literal even source word swaps to the requested odd word. -/
theorem swap_word : swapW [Digit.three, Digit.one, Digit.three] =
    [Digit.two, Digit.one, Digit.two] := rfl

/-- The literal even source word satisfies the nonbase hypothesis. -/
theorem input_nonbase : ¬ IsBase [Digit.three, Digit.one, Digit.three] := by
  simp [IsBase]

set_option maxRecDepth 8192 in
/-- The actual odd [two,one,two] alternate piece has a simple cell realization. -/
theorem odd_two_one_two : ∃ T : CellTile, IsSimpleTile T ∧
    T.vertices ∩ JointFamilyPaper.paperJointData.altBdry (some [Digit.two, Digit.one, Digit.two]) true =
      oddBoundaryPiece [Digit.two, Digit.one, Digit.two] := by
  have h := (even_iff_swapped_odd [Digit.three, Digit.one, Digit.three] input_nonbase).mp
    ⟨rowHull tight, even_three_one_three_rowHull⟩
  simpa only [swap_word] using h

end FLatticePaper.Tiles.AlternateOddTwoOneTwoExterior
