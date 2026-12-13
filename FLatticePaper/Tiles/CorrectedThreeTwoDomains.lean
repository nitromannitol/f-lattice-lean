import FLatticePaper.Tiles.CorrectedSixCopyAlternates
import FLatticePaper.Tiles.BaseCorrectedThreeTwoShortEvenSitesChild
import FLatticePaper.Tiles.BaseCorrectedThreeTwoShortOddSitesChild
import FLatticePaper.Tiles.BaseCorrectedThreeTwoLongEvenSitesChild
import FLatticePaper.Tiles.BaseCorrectedThreeTwoLongOddSitesChild

/-! The two native corrected domains at a two exit from a positive run of threes. -/

namespace FLatticePaper.Tiles.CorrectedThreeTwoDomains

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointRot LCorrecProps CorrectedChildColumns CorrectedEvenPlacement CorrectedPlacementFrames

theorem shows (v : Word) (j : ℕ) (pre : stemPrefix v=List.replicate (j+1) .three++[exit false]) (long : Bool) (z : Site) :
    CorrectedBaseTransport.Shows v false long z := by
  cases long <;> cases par : CorrectedCellsBands.oddSite z
  · exact BaseCorrectedThreeTwoShortEvenSitesChild.at_word v j pre z par
  · exact BaseCorrectedThreeTwoShortOddSitesChild.at_word v j pre z par
  · exact BaseCorrectedThreeTwoLongEvenSitesChild.at_word v j pre z par
  · exact BaseCorrectedThreeTwoLongOddSitesChild.at_word v j pre z par

/-- Both domains at the first two after a positive run of threes and at every length of
the ensuing column. The alternate target is the six-copy alternate at the three exit. -/
theorem domains (v : Word) (j : ℕ) (pre : stemPrefix v=List.replicate (j+1) .three++[exit false]) :
    evenChild evenLCells v false=oddTile (v++[.three]) ∧
    evenChild evenLCells v true=altEvenT (v++[.three]) := by
  let w : Word := List.replicate (j+1) .three
  have prev : -(parentsAt w).odd.det (parentsAt w).even=1 := by
    simp [w,BaseTileProps.parents_three,Fraction.det]
  have ph := CorrectedBaseHeadPlacement.phase v w false pre prev
  have sg : decide (CorrectedRegisterDiagram.orientation false 1≠1)=W1Odd v := by rw [ph]; decide
  have hn : ¬IsBase (stemPrefix v) := by
    rw [pre]; exact CorrectedMixedBasePlacement.nonbase true false j (by decide)
  have splitWord := strip_append_replicate Digit.three v
  change stemPrefix v++List.replicate (trailingCount .three v) .three=v at splitWord
  have hv : ¬IsBase v := splitWord ▸ CorrectedSixCopyAlternates.nonbase_append _ _ hn
  exact ⟨CorrectedBaseTransport.ordinary v false sg (shows v j pre false),
    CorrectedBaseTransport.elongated v w false pre prev (CorrectedSixCopyAlternates.after_three v hv)
      (shows v j pre true)⟩

end FLatticePaper.Tiles.CorrectedThreeTwoDomains
