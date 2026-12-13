import FLatticePaper.Tiles.CorrectedAlternateRecursion
import FLatticePaper.Tiles.MixedRegisterOneDirect
import FLatticePaper.Tiles.MixedRegisterOneReverse
import FLatticePaper.Tiles.MixedRegisterTwoDirect
import FLatticePaper.Tiles.MixedRegisterTwoReverse

/-! The alternate polygon comparison at both exits of every non-base predecessor. -/

namespace FLatticePaper.Tiles.MixedOrientedCoverage

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open CorrectedRegisterDiagram CorrectedDomainLattice CorrectedRegisterWords CorrectedWordCoverage
open CorrectedEvenPlacement CorrectedPlacementFrames CorrectedChildColumns LCorrecProps

theorem mixed : CorrectedAlternateRecursion.RegisterComparisons := by
  intro x xs hn one even z
  dsimp only
  rcases (parentsAt_valid (x::xs)).unit_det with pos|neg <;> cases one
  · rw [pos]; exact MixedRegisterTwoDirect.word x xs hn even z pos
  · rw [pos]; exact MixedRegisterOneDirect.word x xs hn even z pos
  · rw [neg]; exact MixedRegisterTwoReverse.word x xs hn even z neg
  · rw [neg]; exact MixedRegisterOneReverse.word x xs hn even z neg

end FLatticePaper.Tiles.MixedOrientedCoverage
