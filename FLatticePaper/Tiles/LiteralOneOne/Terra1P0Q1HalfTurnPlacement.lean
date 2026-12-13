import FLatticePaper.Tiles.LiteralOneOne.Terra1P0Q1EndpointCounterexample
import FLatticePaper.Tiles.H3Data
import FLatticePaper.Tiles.SeamSymm
import FLatticePaper.Tiles.SiteHullOdd
import FLatticePaper.Tiles.SiteHullEven

set_option maxRecDepth 4096

namespace FLatticePaper.Tiles.Terra1P0Q1HalfTurnPlacement

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles
open Standard StandardClause StandardBoundary SiteStrings SiteInduction ChildGlue FourWalks
open Terra1PhaseZeroLiteral Terra1P0Q1EndpointCounterexample

/-- The common physical half-turn constant for the literal odd child. -/
def childCentre : GInt := (18,26)

/-- The two source offsets and their proposed target offsets in the actual table. -/
theorem indexed_offsets :
    (oddP node).getD 0 0 = (14,6) ∧ (oddP node).getD 1 0 = (-4,10) ∧
    (oddQ node).getD 1 0 = (7,3) ∧ (oddQ node).getD 2 0 = (7,11) :=
  ⟨literal_offsets.1, by decide +kernel, literal_offsets.2, by decide +kernel⟩

/-- Actual odd and even register half-turn centers. -/
theorem parent_centres :
    halfTurnCentre (oddTile parent) = (8,10) ∧ halfTurnCentre (evenTile parent) = (4,12) := by
  constructor
  · rw [SiteHullOdd.centre_odd]
    decide +kernel
  · rw [SiteHullEven.centre_even]
    decide +kernel

/-- The common physical center is the actual odd-child half-turn center. -/
theorem actual_child_centre : halfTurnCentre (oddTile node) = childCentre := by
  rw [SiteHullOdd.centre_odd]
  decide +kernel

/-- The parent vertex centers agree with the sums used by boundary-edge half turns. -/
theorem parent_centres_eq_boundary_sums :
    halfTurnCentre (oddTile parent) = F2Word.sum (oddBottom parent) + F2Word.sum (oddRight parent) ∧
    halfTurnCentre (evenTile parent) = F2Word.sum (evenBottom parent) + F2Word.sum (evenRight parent) := by
  constructor
  · rw [SiteHullOdd.centre_odd, H3Data.sum_oddBottom_eq, H3Data.sum_oddRight_eq]
    decide +kernel
  · rw [SiteHullEven.centre_even, H3Data.sum_evenBottom_eq, H3Data.sum_evenRight_eq]
    decide +kernel

/-- Existing odd and even parent boundary symmetries use those actual centers. -/
theorem parent_boundary_halfturns :
    (∀ e ∈ (cellTileOf (oddTile parent)).boundaryEdges,
      halfE (halfTurnCentre (oddTile parent)) e ∈ (cellTileOf (oddTile parent)).boundaryEdges) ∧
    (∀ e ∈ (cellTileOf (evenTile parent)).boundaryEdges,
      halfE (halfTurnCentre (evenTile parent)) e ∈ (cellTileOf (evenTile parent)).boundaryEdges) := by
  constructor
  · rw [parent_centres_eq_boundary_sums.1]
    exact SeamSymm.symm_odd parent
  · rw [parent_centres_eq_boundary_sums.2]
    exact SeamSymm.symm_even parent

/-- P[0]/Q[1] maps to P[1]/Q[2] by one common physical half turn. -/
theorem actual_reflected_placements :
    childCentre - (oddP node).getD 1 0 = halfTurnCentre (oddTile parent) + (oddP node).getD 0 0 ∧
    childCentre - (oddQ node).getD 2 0 = halfTurnCentre (evenTile parent) + (oddQ node).getD 1 0 := by
  rw [parent_centres.1, parent_centres.2]
  decide +kernel

/-- The same indexed chart, expressed using the actual child half-turn center. -/
theorem actual_child_centre_chart :
    halfTurnCentre (oddTile node) - (oddP node).getD 1 0 =
        halfTurnCentre (oddTile parent) + (oddP node).getD 0 0 ∧
    halfTurnCentre (oddTile node) - (oddQ node).getD 2 0 =
        halfTurnCentre (evenTile parent) + (oddQ node).getD 1 0 := by
  rw [actual_child_centre]
  exact actual_reflected_placements

#print axioms indexed_offsets
#print axioms parent_centres
#print axioms actual_child_centre
#print axioms parent_centres_eq_boundary_sums
#print axioms parent_boundary_halfturns
#print axioms actual_reflected_placements
#print axioms actual_child_centre_chart

end FLatticePaper.Tiles.Terra1P0Q1HalfTurnPlacement
