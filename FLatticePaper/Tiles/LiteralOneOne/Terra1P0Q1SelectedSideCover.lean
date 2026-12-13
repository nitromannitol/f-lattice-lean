import FLatticePaper.Tiles.LiteralOneOne.Terra1P0Q1EndpointCounterexample

set_option maxRecDepth 4096

namespace FLatticePaper.Tiles.Terra1P0Q1SelectedSideCover

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles
open Standard StandardClause StandardBoundary SurgicalWeak ChildGlue MixedOverlapStrings MixedCompatWalks
open Terra1PhaseZeroLiteral Terra1P0Q1EndpointCounterexample

/-- The selected table entry is the odd left and the even right side. -/
theorem literal_selected_sides :
    stringSide (chooseOdd (phase node == 1) 0 1).1 = .vMinus ∧
    stringSide (chooseOdd (phase node == 1) 0 1).2 = .vPlus := by
  decide +kernel

/-- Actual odd-directed boundary edges whose reversals are on the even boundary. -/
def sharedEdges : List (GInt × GInt) :=
  (edgesFrom p0 (boundaryWordOf (oddBottom parent) (oddRight parent))).filter (fun e =>
    decide ((e.2,e.1) ∈ edgesFrom q1 (boundaryWordOf (evenBottom parent) (evenRight parent))))

/-- The executable filter is precisely the physical shared directed edge predicate. -/
theorem mem_sharedEdges (e : GInt × GInt) :
    e ∈ sharedEdges ↔
      e ∈ CellTile.boundaryEdges (shift (cellTileOf (oddTile parent)) p0) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (shift (cellTileOf (evenTile parent)) q1) := by
  simp only [sharedEdges, List.mem_filter, decide_eq_true_eq]
  exact and_congr
    (placed_edges_iff (cellTileOf (oddTile parent)) p0 (oddBottom parent) (oddRight parent)
      (OverlapSides.boundary_odd parent) e).symm
    (placed_edges_iff (cellTileOf (evenTile parent)) q1 (evenBottom parent) (evenRight parent)
      (OverlapSides.boundary_even parent) (e.2,e.1)).symm

/-- The finite boundary-word list meets both actual selected walk tests. -/
theorem literal_selected_cover_test :
    sharedEdges.all (fun e => decide
      (e ∈ edgesFrom (p0 + F2Word.sum (oddRight parent)) ((oddRight parent).map Unit4.neg) ∧
       (e.2,e.1) ∈ edgesFrom (q1 + F2Word.sum (evenBottom parent)) (evenRight parent))) = true := by
  decide +kernel

/-- Every actual physical shared directed edge lies on the two table-selected sides. -/
theorem all_physical_shared_edges (e : GInt × GInt)
    (ho : e ∈ CellTile.boundaryEdges (shift (cellTileOf (oddTile parent)) p0))
    (he : (e.2,e.1) ∈ CellTile.boundaryEdges (shift (cellTileOf (evenTile parent)) q1)) :
    e ∈ edgesFrom (p0 + F2Word.sum (oddRight parent)) ((oddRight parent).map Unit4.neg) ∧
    (e.2,e.1) ∈ edgesFrom (q1 + F2Word.sum (evenBottom parent)) (evenRight parent) := by
  have hm : e ∈ sharedEdges := (mem_sharedEdges e).2 ⟨ho,he⟩
  exact of_decide_eq_true (List.all_eq_true.mp literal_selected_cover_test e hm)

/-- The previously checked physical edge witnesses that the selected interface is nonempty. -/
theorem selected_physical_witness :
    oddEdge ∈ CellTile.boundaryEdges (shift (cellTileOf (oddTile parent)) p0) ∧
    (oddEdge.2,oddEdge.1) ∈ CellTile.boundaryEdges (shift (cellTileOf (evenTile parent)) q1) ∧
    oddEdge ∈ edgesFrom (p0 + F2Word.sum (oddRight parent)) ((oddRight parent).map Unit4.neg) ∧
    (oddEdge.2,oddEdge.1) ∈ edgesFrom (q1 + F2Word.sum (evenBottom parent)) (evenRight parent) := by
  exact ⟨literal_shared_edge.1, literal_shared_edge.2,
    (all_physical_shared_edges oddEdge literal_shared_edge.1 literal_shared_edge.2).1,
    (all_physical_shared_edges oddEdge literal_shared_edge.1 literal_shared_edge.2).2⟩

#print axioms literal_selected_sides
#print axioms mem_sharedEdges
#print axioms literal_selected_cover_test
#print axioms all_physical_shared_edges
#print axioms selected_physical_witness

end FLatticePaper.Tiles.Terra1P0Q1SelectedSideCover
