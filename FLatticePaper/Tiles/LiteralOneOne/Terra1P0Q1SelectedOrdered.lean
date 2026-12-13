import FLatticePaper.Tiles.LiteralOneOne.Terra1P0Q1SelectedSideCover
import FLatticePaper.Tiles.LiteralOneOne.Terra1OppositeVerticalOrder

set_option maxRecDepth 4096

namespace FLatticePaper.Tiles.Terra1P0Q1SelectedOrdered

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles
open Standard StandardClause StandardBoundary BoundaryWalks ThreeOneOddOrderedDispatch
open Terra1PhaseZeroLiteral Terra1P0Q1EndpointCounterexample Terra1P0Q1SelectedSideCover
open Terra1PlacedCanonicalLeft Terra1OppositeVerticalOrder

/-- Actual even-right edges filtered by reversal membership in the odd physical boundary. -/
def sharedEvenEdges : List (GInt × GInt) :=
  (edgesFrom (q1 + F2Word.sum (evenBottom parent)) (evenRight parent)).filter (fun e =>
    decide ((e.2,e.1) ∈ CellTile.boundaryEdges (shift (cellTileOf (oddTile parent)) p0)))

/-- The actual placed even-right block lies in the even physical boundary. -/
theorem even_right_physical {e : GInt × GInt}
    (he : e ∈ edgesFrom (q1 + F2Word.sum (evenBottom parent)) (evenRight parent)) :
    e ∈ CellTile.boundaryEdges (shift (cellTileOf (evenTile parent)) q1) := by
  have hfrom := ((isBoundaryWordAt_iff _ 0 _).mp (OverlapSides.boundary_even parent)).2
  have hplaced : IsBoundaryFrom (shift (cellTileOf (evenTile parent)) q1) q1
      (boundaryWordOf (evenBottom parent) (evenRight parent)) := by
    simpa only [shift, zero_add] using
      isBoundaryFrom_translate (cellTileOf (evenTile parent)) 0 q1 _ hfrom
  rw [← hplaced.2.2, List.mem_toFinset]
  have hw : boundaryWordOf (evenBottom parent) (evenRight parent) =
      evenBottom parent ++ (evenRight parent ++ ((F2Word.rev (evenBottom parent)).hat ++
        (F2Word.rev (evenRight parent)).hat)) := by
    simp [boundaryWordOf, List.append_assoc]
  rw [hw, edgesFrom_append, List.mem_append, edgesFrom_append, List.mem_append]
  exact Or.inr (Or.inl he)

/-- The actual placed odd-left block lies in the odd physical boundary. -/
theorem odd_left_physical {e : GInt × GInt}
    (he : e ∈ edgesFrom (p0 + F2Word.sum (oddRight parent)) ((oddRight parent).map Unit4.neg)) :
    e ∈ CellTile.boundaryEdges (shift (cellTileOf (oddTile parent)) p0) :=
  placed_left_boundary _ p0 _ _ (OverlapSides.boundary_odd parent) e he

/-- Membership is precisely the actual physical even-directed shared-edge predicate. -/
theorem mem_sharedEvenEdges (e : GInt × GInt) :
    e ∈ sharedEvenEdges ↔
      e ∈ CellTile.boundaryEdges (shift (cellTileOf (evenTile parent)) q1) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (shift (cellTileOf (oddTile parent)) p0) := by
  rcases e with ⟨x,y⟩
  simp only [sharedEvenEdges, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨hr,ho⟩
    exact ⟨even_right_physical hr,ho⟩
  · rintro ⟨he,ho⟩
    exact ⟨(all_physical_shared_edges (y,x) ho he).2, ho⟩

/-- Reversing the even-directed physical interface gives a sublist of the actual odd left. -/
theorem selected_reversed_sublist :
    (reverseEdges sharedEvenEdges).Sublist
      (edgesFrom (p0 + F2Word.sum (oddRight parent)) ((oddRight parent).map Unit4.neg)) := by
  apply oppositeVerticalReverseSublist
    (q1 + F2Word.sum (evenBottom parent)) (p0 + F2Word.sum (oddRight parent))
    (evenRight parent) ((oddRight parent).map Unit4.neg) sharedEvenEdges
  · exact StandardSimple.evenRight_letters parent
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    rcases StandardSimple.oddRight_letters parent t ht with rfl | rfl <;> decide
  · exact List.filter_sublist
  · intro e he
    rcases e with ⟨x,y⟩
    obtain ⟨hE,hO⟩ := (mem_sharedEvenEdges (x,y)).1 he
    exact (all_physical_shared_edges (y,x) hO hE).1

#print axioms even_right_physical
#print axioms odd_left_physical
#print axioms mem_sharedEvenEdges
#print axioms selected_reversed_sublist

end FLatticePaper.Tiles.Terra1P0Q1SelectedOrdered
