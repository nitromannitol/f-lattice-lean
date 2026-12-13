import FLatticePaper.Tiles.CorrectedAlternateRecursion
import FLatticePaper.Tiles.BaseMixedThreeOneOddEvenSitesChild
import FLatticePaper.Tiles.BaseMixedThreeOneOddOddSitesChild
import FLatticePaper.Tiles.BaseMixedThreeOneEvenEvenSitesChild
import FLatticePaper.Tiles.BaseMixedThreeOneEvenOddSitesChild
import FLatticePaper.Tiles.BaseMixedThreeTwoOddEvenSitesChild
import FLatticePaper.Tiles.BaseMixedThreeTwoOddOddSitesChild
import FLatticePaper.Tiles.BaseMixedThreeTwoEvenEvenSitesChild
import FLatticePaper.Tiles.BaseMixedThreeTwoEvenOddSitesChild
import FLatticePaper.Tiles.BaseMixedTwoOneOddEvenSitesChild
import FLatticePaper.Tiles.BaseMixedTwoOneOddOddSitesChild
import FLatticePaper.Tiles.BaseMixedTwoOneEvenEvenSitesChild
import FLatticePaper.Tiles.BaseMixedTwoOneEvenOddSitesChild

/-! Both actual alternate domains at the first non-base exit of each pure word. -/

namespace FLatticePaper.Tiles.CorrectedAlternateFirstExits

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open CorrectedAlternatePolygons CorrectedEvenPlacement CorrectedPlacementFrames CorrectedMixedBasePlacement

theorem three_one_odd (j : ℕ) : MixedAt (child true true j) false := by
  intro z
  cases par : CorrectedCellsBands.oddSite z
  · exact BaseMixedThreeOneOddEvenSitesChild.at_word j z par
  · exact BaseMixedThreeOneOddOddSitesChild.at_word j z par

theorem three_one_even (j : ℕ) : MixedAt (child true true j) true := by
  intro z
  cases par : CorrectedCellsBands.oddSite z
  · exact BaseMixedThreeOneEvenEvenSitesChild.at_word j z par
  · exact BaseMixedThreeOneEvenOddSitesChild.at_word j z par

theorem three_two_odd (j : ℕ) : MixedAt (child true false j) false := by
  intro z
  cases par : CorrectedCellsBands.oddSite z
  · exact BaseMixedThreeTwoOddEvenSitesChild.at_word j z par
  · exact BaseMixedThreeTwoOddOddSitesChild.at_word j z par

theorem three_two_even (j : ℕ) : MixedAt (child true false j) true := by
  intro z
  cases par : CorrectedCellsBands.oddSite z
  · exact BaseMixedThreeTwoEvenEvenSitesChild.at_word j z par
  · exact BaseMixedThreeTwoEvenOddSitesChild.at_word j z par

theorem two_one_odd (j : ℕ) : MixedAt (child false true j) false := by
  intro z
  cases par : CorrectedCellsBands.oddSite z
  · exact BaseMixedTwoOneOddEvenSitesChild.at_word j z par
  · exact BaseMixedTwoOneOddOddSitesChild.at_word j z par

theorem two_one_even (j : ℕ) : MixedAt (child false true j) true := by
  intro z
  cases par : CorrectedCellsBands.oddSite z
  · exact BaseMixedTwoOneEvenEvenSitesChild.at_word j z par
  · exact BaseMixedTwoOneEvenOddSitesChild.at_word j z par

/-- The first-exit hypothesis of the all-word alternate induction. -/
theorem first : CorrectedAlternateRecursion.FirstExits := by
  intro w one even old nonbase
  by_cases empty : w=[]
  · subst w
    cases one
    · exact False.elim (nonbase (AltRotStep.isBase_replicate_two 1))
    · exact CorrectedAlternatePolygons.first even
  have pos : 0<w.length := List.length_pos_iff.mpr empty
  obtain ⟨j,len⟩ : ∃ j, w.length=j+1 := ⟨w.length-1,by omega⟩
  rcases old with nil|three|two
  · exact False.elim (empty nil)
  · obtain rfl : w=List.replicate (j+1) .three := List.eq_replicate_iff.mpr ⟨len,three⟩
    cases one <;> cases even
    · exact three_two_odd j
    · exact three_two_even j
    · exact three_one_odd j
    · exact three_one_even j
  · obtain rfl : w=List.replicate (j+1) .two := List.eq_replicate_iff.mpr ⟨len,two⟩
    cases one
    · apply False.elim; apply nonbase
      change IsBase (List.replicate (j+1) .two++[.two])
      rw [←List.replicate_succ']; exact AltRotStep.isBase_replicate_two _
    · cases even
      · exact two_one_odd j
      · exact two_one_even j

end FLatticePaper.Tiles.CorrectedAlternateFirstExits
