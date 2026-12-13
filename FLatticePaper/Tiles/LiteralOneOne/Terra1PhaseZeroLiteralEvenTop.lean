import FLatticePaper.Tiles.LiteralOneOne.Terra1PhaseZeroLiteral

namespace FLatticePaper.Tiles.Terra1PhaseZeroLiteralEvenTop

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles
open Standard StandardClause StandardBoundary SiteInduction SurgicalWeak ChildGlue
open Terra1PhaseZeroEvenTop Terra1PhaseZeroLiteral

/-- Every physical shared vertex of the actual literal P[1]/Q[0] pair lies on the placed even top. -/
theorem literal_even_top (z : Site)
    (hz : z ∈ AltItem5.sharedVerts
      (shift (cellTileOf (oddTile [Digit.one])) ((oddP [Digit.one,Digit.one]).getD 1 0))
      (shift (cellTileOf (evenTile [Digit.one])) ((oddQ [Digit.one,Digit.one]).getD 0 0))) :
    z ∈ F2Word.walk
      ((oddQ [Digit.one,Digit.one]).getD 0 0 + F2Word.sum (evenBottom [Digit.one]) +
        F2Word.sum (evenRight [Digit.one]))
      ((evenBottom [Digit.one]).map Unit4.neg) :=
  (even_top_of_extra_site node parent parent literal_guards.2.2 literal_guards.1 z hz
    (literal_all_shared z hz)).1

#print axioms literal_even_top

end FLatticePaper.Tiles.Terra1PhaseZeroLiteralEvenTop
