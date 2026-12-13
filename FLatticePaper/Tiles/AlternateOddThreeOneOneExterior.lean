import FLatticePaper.Tiles.Even211SimpleRealization
import FLatticePaper.Tiles.AlternateRealizationEquivalence

/-! The literal swapped odd [three,one,one] simple-tile realization. -/
namespace FLatticePaper.Tiles.AlternateOddThreeOneOneExterior
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard AlternateBoundaryIntersection AlternateRealizationEquivalence
open Even211SimpleRealization

/-- The actual even input word swaps to the literal odd target word. -/
theorem swap_word : swapW [Digit.two, Digit.one, Digit.one] =
    [Digit.three, Digit.one, Digit.one] := rfl

/-- The input word is nonbase, as required by the transport theorem. -/
theorem input_nonbase : ¬ IsBase [Digit.two, Digit.one, Digit.one] := by
  simp [IsBase]

/-- The actual odd [three,one,one] alternate piece has a simple cell realization. -/
theorem odd_three_one_one : ∃ T : CellTile, IsSimpleTile T ∧
    T.vertices ∩ JointFamilyPaper.paperJointData.altBdry (some [Digit.three, Digit.one, Digit.one]) true =
      oddBoundaryPiece [Digit.three, Digit.one, Digit.one] := by
  have h := (even_iff_swapped_odd [Digit.two, Digit.one, Digit.one] input_nonbase).mp
    even_two_one_one_simple
  simpa only [swap_word] using h

end FLatticePaper.Tiles.AlternateOddThreeOneOneExterior
