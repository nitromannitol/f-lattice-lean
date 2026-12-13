import FLatticePaper.Tiles.Even113RowHullRealization
import FLatticePaper.Tiles.AlternateRealizationEquivalence

/-! Literal odd [one,one,two] realization from the checked even [one,one,three] row hull. -/
namespace FLatticePaper.Tiles.AlternateOddOneOneTwoExterior
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard AlternateBoundaryIntersection AlternateRealizationEquivalence
open CellRealizationRowHull Even113TightReconstruction Even113RowHullRealization

/-- The literal even source word swaps to the requested odd word. -/
theorem swap_word : swapW [Digit.one, Digit.one, Digit.three] =
    [Digit.one, Digit.one, Digit.two] := rfl

/-- The literal even source word satisfies the transport theorem's nonbase hypothesis. -/
theorem input_nonbase : ¬ IsBase [Digit.one, Digit.one, Digit.three] := by
  simp [IsBase]

set_option maxRecDepth 8192 in
/-- The actual odd [one,one,two] alternate piece has a simple cell realization. -/
theorem odd_one_one_two : ∃ T : CellTile, IsSimpleTile T ∧
    T.vertices ∩ JointFamilyPaper.paperJointData.altBdry (some [Digit.one, Digit.one, Digit.two]) true =
      oddBoundaryPiece [Digit.one, Digit.one, Digit.two] := by
  have h := (even_iff_swapped_odd [Digit.one, Digit.one, Digit.three] input_nonbase).mp
    ⟨rowHull tight, even_one_one_three_rowHull⟩
  simpa only [swap_word] using h

end FLatticePaper.Tiles.AlternateOddOneOneTwoExterior
