import FLatticePaper.Tiles.LiteralOneOne.Terra1PhaseZeroLiteral

namespace FLatticePaper.Tiles.Terra1PhaseZeroLiteralOddBottom

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause StandardBoundary SiteStrings SiteInduction SurgicalWeak ChildGlue
open MixedCompatEdges Terra1MixedEdgePaths Terra1PhaseZeroLiteral

/-- The previously certified executable physical vertices all lie on the actual anchored bottom. -/
theorem literal_bottom_list :
    sharedVertices.all (fun z => decide (z ∈ F2Word.walk p (oddBottom parent))) = true := by
  decide +kernel

/-- Every physical shared vertex of the actual literal P[1]/Q[0] pair lies on the odd bottom. -/
theorem literal_odd_bottom (z : Site)
    (hz : z ∈ AltItem5.sharedVerts
      (shift (cellTileOf (oddTile [Digit.one])) ((oddP [Digit.one,Digit.one]).getD 1 0))
      (shift (cellTileOf (evenTile [Digit.one])) ((oddQ [Digit.one,Digit.one]).getD 0 0))) :
    z ∈ F2Word.walk ((oddP [Digit.one,Digit.one]).getD 1 0) (oddBottom [Digit.one]) := by
  have hm : z ∈ sharedVertices := (shared_vertices_iff z).2 hz
  exact of_decide_eq_true (List.all_eq_true.mp literal_bottom_list z hm)

/-- The identical bottom membership under the checked mixed-edge normalization. -/
theorem literal_odd_bottom_edge (z : Site)
    (hz : z ∈ AltItem5.sharedVerts
      (shift (cellTileOf (oddTile [Digit.one])) ((oddP [Digit.one,Digit.one]).getD 1 0))
      (shift (cellTileOf (evenTile [Digit.one])) ((oddQ [Digit.one,Digit.one]).getD 0 0))) :
    edge (hWordOf parent false) (hWordOf (swapW parent) true)
      (texV1Odd (curO parent)) (texV2 (curO parent)) .hPlus (z-p) := by
  have h : z ∈ canonicalPath p (oddBottom parent) (oddRight parent) .hPlus :=
    literal_odd_bottom z hz
  exact (odd_edge_iff parent p z .hPlus).2 h

/-- The previously checked literal contact is physically shared and on the actual bottom. -/
theorem literal_bottom_witness :
    ((-3,10) : Site) ∈ AltItem5.sharedVerts
      (shift (cellTileOf (oddTile parent)) p) (shift (cellTileOf (evenTile parent)) q) ∧
    ((-3,10) : Site) ∈ F2Word.walk p (oddBottom parent) :=
  ⟨literal_witness.1, literal_odd_bottom _ literal_witness.1⟩

#print axioms literal_bottom_list
#print axioms literal_odd_bottom
#print axioms literal_odd_bottom_edge
#print axioms literal_bottom_witness

end FLatticePaper.Tiles.Terra1PhaseZeroLiteralOddBottom
