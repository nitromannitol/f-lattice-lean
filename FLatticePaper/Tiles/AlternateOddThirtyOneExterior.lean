import FLatticePaper.Tiles.AlternateEvenTwentyOneExterior
import FLatticePaper.Tiles.AlternateRealizationEquivalence

/-! The exact swapped odd [three,one] caller for the checked even [two,one] witness. -/
namespace FLatticePaper.Tiles.AlternateOddThirtyOneExterior
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard AlternateBoundaryIntersection AlternateRealizationEquivalence

/-- The even [two,one] exterior realization transports to the actual odd [three,one] boundary. -/
theorem odd_thirty_one : ∃ T : CellTile, IsSimpleTile T ∧
    T.vertices ∩ JointFamilyPaper.paperJointData.altBdry (some [Digit.three,Digit.one]) true =
      oddBoundaryPiece [Digit.three,Digit.one] := by
  have hw : ¬ IsBase [Digit.two,Digit.one] := by simp [IsBase]
  have h := (even_iff_swapped_odd [Digit.two,Digit.one] hw).mp
    AlternateEvenTwentyOneExterior.even_twenty_one
  have hs : swapW [Digit.two,Digit.one] = [Digit.three,Digit.one] := rfl
  rw [hs] at h
  exact h

end FLatticePaper.Tiles.AlternateOddThirtyOneExterior
