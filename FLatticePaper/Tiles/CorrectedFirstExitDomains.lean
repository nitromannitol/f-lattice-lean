import FLatticePaper.Tiles.CorrectedAlternateRecursion
import FLatticePaper.Tiles.BaseCorrectedThreeOneShortEvenSitesChild
import FLatticePaper.Tiles.BaseCorrectedThreeOneShortOddSitesChild
import FLatticePaper.Tiles.BaseCorrectedThreeOneLongEvenSitesChild
import FLatticePaper.Tiles.BaseCorrectedThreeOneLongOddSitesChild
import FLatticePaper.Tiles.CorrectedThreeTwoDomains
import FLatticePaper.Tiles.BaseCorrectedTwoOneShortEvenSitesChild
import FLatticePaper.Tiles.BaseCorrectedTwoOneShortOddSitesChild
import FLatticePaper.Tiles.BaseCorrectedTwoOneLongEvenSitesChild
import FLatticePaper.Tiles.BaseCorrectedTwoOneLongOddSitesChild
import FLatticePaper.Tiles.BaseCorrectedTwoTwoShortEvenSitesChild
import FLatticePaper.Tiles.BaseCorrectedTwoTwoShortOddSitesChild
import FLatticePaper.Tiles.BaseCorrectedTwoTwoLongEvenSitesChild
import FLatticePaper.Tiles.BaseCorrectedTwoTwoLongOddSitesChild
import FLatticePaper.Tiles.BaseCorrectedRootOneShortEvenSitesChild
import FLatticePaper.Tiles.BaseCorrectedRootOneShortOddSitesChild
import FLatticePaper.Tiles.BaseCorrectedRootOneLongEvenSitesChild
import FLatticePaper.Tiles.BaseCorrectedRootOneLongOddSitesChild

/-! Both native corrected domains when the predecessor before the exit is a base word. -/

namespace FLatticePaper.Tiles.CorrectedFirstExitDomains

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily LCorrecProps CorrectedChildColumns CorrectedEvenPlacement CorrectedPlacementFrames

theorem threeOne (v : Word) (j : ℕ) (pre : stemPrefix v=List.replicate (j+1) .three++[exit true]) (long : Bool) (z : Site) :
    CorrectedBaseTransport.Shows v true long z := by
  cases long <;> cases par : CorrectedCellsBands.oddSite z
  · exact BaseCorrectedThreeOneShortEvenSitesChild.at_word v j pre z par
  · exact BaseCorrectedThreeOneShortOddSitesChild.at_word v j pre z par
  · exact BaseCorrectedThreeOneLongEvenSitesChild.at_word v j pre z par
  · exact BaseCorrectedThreeOneLongOddSitesChild.at_word v j pre z par

theorem threeTwo (v : Word) (j : ℕ) (pre : stemPrefix v=List.replicate (j+1) .three++[exit false]) (long : Bool) (z : Site) :
    CorrectedBaseTransport.Shows v false long z :=
  CorrectedThreeTwoDomains.shows v j pre long z

theorem twoOne (v : Word) (j : ℕ) (pre : stemPrefix v=List.replicate (j+1) .two++[exit true]) (long : Bool) (z : Site) :
    CorrectedBaseTransport.Shows v true long z := by
  cases long <;> cases par : CorrectedCellsBands.oddSite z
  · exact BaseCorrectedTwoOneShortEvenSitesChild.at_word v j pre z par
  · exact BaseCorrectedTwoOneShortOddSitesChild.at_word v j pre z par
  · exact BaseCorrectedTwoOneLongEvenSitesChild.at_word v j pre z par
  · exact BaseCorrectedTwoOneLongOddSitesChild.at_word v j pre z par

theorem twoTwo (v : Word) (j : ℕ) (pre : stemPrefix v=List.replicate j .two++[exit false]) (long : Bool) (z : Site) :
    CorrectedBaseTransport.Shows v false long z := by
  cases long <;> cases par : CorrectedCellsBands.oddSite z
  · exact BaseCorrectedTwoTwoShortEvenSitesChild.at_word v j pre z par
  · exact BaseCorrectedTwoTwoShortOddSitesChild.at_word v j pre z par
  · exact BaseCorrectedTwoTwoLongEvenSitesChild.at_word v j pre z par
  · exact BaseCorrectedTwoTwoLongOddSitesChild.at_word v j pre z par

theorem rootOne (v : Word) (pre : stemPrefix v=([]:Word)++[exit true]) (long : Bool) (z : Site) :
    CorrectedBaseTransport.Shows v true long z := by
  cases long <;> cases par : CorrectedCellsBands.oddSite z
  · exact BaseCorrectedRootOneShortEvenSitesChild.at_word v pre z par
  · exact BaseCorrectedRootOneShortOddSitesChild.at_word v pre z par
  · exact BaseCorrectedRootOneLongEvenSitesChild.at_word v pre z par
  · exact BaseCorrectedRootOneLongOddSitesChild.at_word v pre z par

theorem shows (v w : Word) (one long : Bool) (pre : stemPrefix v=w++[exit one]) (hb : IsBase w) (z : Site) :
    CorrectedBaseTransport.Shows v one long z := by
  by_cases nil : w=[]
  · subst w; cases one
    · exact twoTwo v 0 pre long z
    · exact rootOne v pre long z
  have pos : 0<w.length := List.length_pos_iff.mpr nil
  obtain ⟨j,len⟩ : ∃ j, w.length=j+1 := ⟨w.length-1,by omega⟩
  rcases hb with empty|three|two
  · exact False.elim (nil empty)
  · obtain rfl : w=List.replicate (j+1) .three := List.eq_replicate_iff.mpr ⟨len,three⟩
    cases one
    · exact threeTwo v j pre long z
    · exact threeOne v j pre long z
  · obtain rfl : w=List.replicate (j+1) .two := List.eq_replicate_iff.mpr ⟨len,two⟩
    cases one
    · exact twoTwo v (j+1) pre long z
    · exact twoOne v j pre long z

theorem domains (v w : Word) (one : Bool) (pre : stemPrefix v=w++[exit one]) (hb : IsBase w)
    (h : CorrectedAlternatePolygons.MixedAt (v++[.three]) true) :
    evenChild evenLCells v false=oddTile (v++[.three]) ∧ evenChild evenLCells v true=altEvenT (v++[.three]) := by
  have prev : -(parentsAt w).odd.det (parentsAt w).even=1 := by
    rcases hb with rfl|three|two
    · decide
    · have e : w=List.replicate w.length .three := List.eq_replicate_iff.mpr ⟨rfl,three⟩
      have parents := BaseTileProps.parents_three w.length
      rw [←e] at parents
      simp [parents,Fraction.det]
    · have e : w=List.replicate w.length .two := List.eq_replicate_iff.mpr ⟨rfl,two⟩
      have parents := BaseTileProps.parents_two w.length
      rw [←e] at parents
      simp [parents,Fraction.det]
  have ph := CorrectedBaseHeadPlacement.phase v w one pre prev
  have sg : decide (CorrectedRegisterDiagram.orientation one 1≠1)=W1Odd v := by rw [ph]; cases one <;> decide
  exact ⟨CorrectedBaseTransport.ordinary v one sg (shows v w one false pre hb),
    CorrectedBaseTransport.elongated v w one pre prev h (shows v w one true pre hb)⟩

end FLatticePaper.Tiles.CorrectedFirstExitDomains
