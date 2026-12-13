import FLatticePaper.Tiles.CorrectedAllRotations
import FLatticePaper.Tiles.CorrectedDomainsAfterTwo
import FLatticePaper.Tiles.MixedOrientedCoverage
import FLatticePaper.Tiles.CorrectedAlternateFirstExits
import FLatticePaper.Tiles.CorrectedFirstExitDomains

/-! The four corrected tile domains on the entire Farey tree. -/

namespace FLatticePaper.Tiles.CorrectedDomains

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard

/-- Each corrected standard or alternate piece union is exactly its printed tile. -/
theorem correctedCells : LCorrecProps.CorrectedCells := by
  have alt := CorrectedAlternateRecursion.all_words CorrectedAlternateFirstExits.first MixedOrientedCoverage.mixed
  apply CorrectedAllRotations.corrected
  intro v u one pre hn
  by_cases initial : IsBase u
  · exact CorrectedFirstExitDomains.domains v u one pre initial (alt _ hn true)
  · exact CorrectedDomainsAfterTwo.domains v u one pre initial (alt u initial false)

end FLatticePaper.Tiles.CorrectedDomains
