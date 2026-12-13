import FLatticePaper.Section9.IdentInduction
import FLatticePaper.Section9.IdentPlaceIn
import FLatticePaper.Section9.IdentPlaceAltTwo
import FLatticePaper.Section9.IdentLettersHead
import FLatticePaper.Section9.IdentBaseAlt
import FLatticePaper.Section9.IdentLeaves
import FLatticePaper.Section9.WordTargetAll
import FLatticePaper.Section9.IdentMeetAll
import FLatticePaper.Section9.IdentCoverOmit

/-!
# The identification from the remaining statements

The base readings, leaves, letters and the chart-two placements with alternate sources are
proved, and so are the meeting of the leaves and the cover; the identification follows from the
three other placement parts inside the part of the child.
-/

namespace FLatticePaper.Section9.Ident

/-- The identification from the statements still to be proved. -/
theorem identificationStatement_of_rest
    (h1 : PlacementInPart ChartOneType StdType)
    (h2 : PlacementInPart ChartOneType (fun t => ¬ StdType t))
    (h3 : PlacementInPart (fun t => ¬ ChartOneType t) StdType) :
    IdentificationStatement :=
  identificationStatement_of baseReadingsStatement leafStatement
    (leafReadingsStatement_of baseReadingsStatement
      (placementStatement_of_parts h1 h2 h3 placementInPart_two_alt))
    (letterStatement_of baseReadingsStatement) coverStatement meetStatement

end FLatticePaper.Section9.Ident
