import FLatticePaper.Tiles.LiteralOneOne.Terra1P0Q0P0Q2Classification
import FLatticePaper.Tiles.OppositeHorizontalOrder

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace FLatticePaper.Tiles.Terra1P0Q2PhysicalOrdered

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles
open Standard StandardClause StandardBoundary SiteStrings ChildGlue FourWalks
open ThreeOneOddOrderedDispatch OppositeHorizontalOrder
open Terra1PhaseZeroLiteral Terra1P0Q1EndpointCounterexample Terra1P0Q0P0Q2Classification

def q2 : GInt := (oddQ node).getD 2 0

/-- The actual short bottom and right boundary words of the two parents. -/
theorem parent_word_chart :
    oddBottom parent = [.one,.one,.i,.one,.one,.i,.one,.one,.one,.i,.one,.one,.one] ∧
    oddRight parent = [.i,.i,.negOne,.i,.i,.negOne,.i,.i,.i] ∧
    evenBottom parent = [.one,.one,.i,.one,.one,.i,.one,.one,.one] ∧
    evenRight parent = [.i,.i,.negOne,.i,.i,.negOne,.i,.i,.i,.negOne,.i,.i,.i] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The actual indexed placements of the nonempty representative. -/
theorem actual_offsets : p0 = (14,6) ∧ q2 = (7,11) :=
  ⟨pair_offsets.1, pair_offsets.2.2.2.2.1⟩

/-- The odd-directed shared boundary-word edges in their physical walk order. -/
def sharedList : List (GInt × GInt) :=
  (edgesFrom p0 (boundaryWordOf (oddBottom parent) (oddRight parent))).filter (fun e =>
    decide ((e.2,e.1) ∈ edgesFrom q2 (boundaryWordOf (evenBottom parent) (evenRight parent))))

/-- The short word calculation gives exactly the two physical edge candidates. -/
theorem shared_list_exact :
    sharedList = [((14,13),(13,13)), ((13,13),(12,13))] := by
  simp only [sharedList, parent_word_chart.1, parent_word_chart.2.1,
    parent_word_chart.2.2.1, parent_word_chart.2.2.2, actual_offsets.1, actual_offsets.2]
  decide +kernel

/-- The finite word list is exactly the actual physical shared-edge predicate. -/
theorem mem_sharedList (e : GInt × GInt) :
    e ∈ sharedList ↔ e ∈ FixedInterfaceExact.sharedEdges (oddCells 0) (evenCells 2) := by
  change e ∈ sharedList ↔
    e ∈ CellTile.boundaryEdges (shift (cellTileOf (oddTile parent)) p0) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (shift (cellTileOf (evenTile parent)) q2)
  simp only [sharedList, List.mem_filter, decide_eq_true_eq]
  exact and_congr
    (placed_edges_iff (cellTileOf (oddTile parent)) p0 (oddBottom parent) (oddRight parent)
      (OverlapSides.boundary_odd parent) e).symm
    (placed_edges_iff (cellTileOf (evenTile parent)) q2 (evenBottom parent) (evenRight parent)
      (OverlapSides.boundary_even parent) (e.2,e.1)).symm

/-- Reversing the physical list gives an ordered sublist of the actual even bottom. -/
theorem reversed_on_even_bottom :
    (reverseEdges sharedList).Sublist (edgesFrom q2 (evenBottom parent)) := by
  rw [shared_list_exact]
  decide +kernel

/-- Each reversed even edge has its opposite on the actual placed odd top. -/
theorem odd_top_cover_test :
    (reverseEdges sharedList).all (fun e => decide
      ((e.2,e.1) ∈ edgesFrom (p0 + F2Word.sum (oddBottom parent) + F2Word.sum (oddRight parent))
        ((oddBottom parent).map Unit4.neg))) = true := by
  rw [shared_list_exact]
  decide +kernel

/-- The odd-directed physical list is ordered on the actual odd top. -/
theorem on_odd_top :
    sharedList.Sublist (edgesFrom (p0 + F2Word.sum (oddBottom parent) + F2Word.sum (oddRight parent))
      ((oddBottom parent).map Unit4.neg)) := by
  have hs := oppositeHorizontalReverseSublist q2
    (p0 + F2Word.sum (oddBottom parent) + F2Word.sum (oddRight parent))
    (evenBottom parent) ((oddBottom parent).map Unit4.neg) (reverseEdges sharedList)
    (StandardSimple.evenBottom_letters parent)
    (by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
      rcases StandardSimple.oddBottom_letters parent t ht with rfl | rfl <;> decide)
    reversed_on_even_bottom
    (by
      intro e he
      exact of_decide_eq_true (List.all_eq_true.mp odd_top_cover_test e he))
  simpa only [reverseEdges_involutive] using hs

/-- Exact physical edge list, membership, and both actual canonical orders. -/
theorem actual_interface :
    sharedList = [((14,13),(13,13)), ((13,13),(12,13))] ∧
    (∀ e, e ∈ sharedList ↔ e ∈ FixedInterfaceExact.sharedEdges (oddCells 0) (evenCells 2)) ∧
    sharedList.Sublist (edgesFrom (((oddP node).getD 0 0) + F2Word.sum (oddBottom parent) +
      F2Word.sum (oddRight parent)) ((oddBottom parent).map Unit4.neg)) ∧
    (reverseEdges sharedList).Sublist (edgesFrom ((oddQ node).getD 2 0) (evenBottom parent)) :=
  ⟨shared_list_exact, mem_sharedList, on_odd_top, reversed_on_even_bottom⟩

#print axioms parent_word_chart
#print axioms actual_offsets
#print axioms shared_list_exact
#print axioms mem_sharedList
#print axioms reversed_on_even_bottom
#print axioms odd_top_cover_test
#print axioms on_odd_top
#print axioms actual_interface

end FLatticePaper.Tiles.Terra1P0Q2PhysicalOrdered
