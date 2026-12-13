import FLatticePaper.Tiles.LiteralOneOne.Terra1ConditionalRightLeft
import FLatticePaper.Tiles.LiteralOneOne.Terra1PhaseZeroLiteral

set_option maxRecDepth 4096

namespace FLatticePaper.Tiles.Terra1P0Q1EndpointCounterexample

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles
open Standard StandardClause StandardBoundary SurgicalWeak ChildGlue MixedOverlapStrings
open Terra1PhaseZeroLiteral Terra1ConditionalRightLeft

def p0 : GInt := (oddP node).getD 0 0
def q1 : GInt := (oddQ node).getD 1 0
def site : GInt := (14,6)
def oddEdge : GInt × GInt := ((14,7),(14,6))

/-- The literal satisfies the phase, predecessor, register, and chosen-side guards. -/
theorem literal_setup : phase node = 0 ∧ ¬ IsBase node.dropLast ∧
    regsAt node = (some parent, some parent) ∧
    chooseOdd (phase node == 1) 0 1 = ((1,3) : Fin 4 × Fin 4) :=
  ⟨literal_guards.1, literal_guards.2.1, literal_guards.2.2, by decide +kernel⟩

/-- The exact indexed offsets of this distinct pair. -/
theorem literal_offsets : p0 = (14,6) ∧ q1 = (7,3) :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- One directed physical common edge, checked in both standard boundary words. -/
theorem literal_shared_edge :
    oddEdge ∈ CellTile.boundaryEdges (shift (cellTileOf (oddTile parent)) p0) ∧
    (oddEdge.2,oddEdge.1) ∈ CellTile.boundaryEdges (shift (cellTileOf (evenTile parent)) q1) := by
  constructor
  · apply (placed_edges_iff (cellTileOf (oddTile parent)) p0 (oddBottom parent) (oddRight parent)
      (OverlapSides.boundary_odd parent) oddEdge).2
    decide +kernel
  · apply (placed_edges_iff (cellTileOf (evenTile parent)) q1 (evenBottom parent) (evenRight parent)
      (OverlapSides.boundary_even parent) (oddEdge.2,oddEdge.1)).2
    decide +kernel

/-- The lower endpoint is an actual physical shared vertex. -/
theorem literal_shared_vertex :
    site ∈ AltItem5.sharedVerts (shift (cellTileOf (oddTile parent)) p0)
      (shift (cellTileOf (evenTile parent)) q1) :=
  ⟨oddEdge, literal_shared_edge.1, literal_shared_edge.2, Or.inr rfl⟩

/-- The same endpoint misses both walks required by the right/left premise. -/
theorem literal_off_required_walks :
    site ∉ F2Word.walk (p0 + F2Word.sum (oddBottom parent)) (oddRight parent) ∧
    site ∉ F2Word.walk (q1 + F2Word.sum (evenRight parent)) ((evenRight parent).map Unit4.neg) :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- The actual conditional right/left endpoint premise is false on this pair. -/
theorem not_shared_endpoints : ¬ SharedEndpoints parent parent p0 q1 := by
  intro h
  exact literal_off_required_walks.1 (h site literal_shared_vertex).1

#print axioms literal_setup
#print axioms literal_offsets
#print axioms literal_shared_edge
#print axioms literal_shared_vertex
#print axioms literal_off_required_walks
#print axioms not_shared_endpoints

end FLatticePaper.Tiles.Terra1P0Q1EndpointCounterexample
