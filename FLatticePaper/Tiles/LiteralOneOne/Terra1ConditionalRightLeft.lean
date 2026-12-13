import FLatticePaper.Tiles.LiteralOneOne.Terra1PlacedCanonicalLeft
import FLatticePaper.Tiles.LiteralOneOne.Terra1OppositeVerticalOrder

namespace FLatticePaper.Tiles.Terra1ConditionalRightLeft

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles
open Standard StandardClause StandardBoundary BoundaryWalks ThreeOneOddOrderedDispatch
open Terra1PlacedCanonicalLeft Terra1OppositeVerticalOrder

/-- Every physical shared endpoint is on the actual odd-right and even-left walks. -/
def SharedEndpoints (u v : Word) (a b : GInt) : Prop :=
  ∀ z ∈ AltItem5.sharedVerts (shift (cellTileOf (oddTile u)) a)
      (shift (cellTileOf (evenTile v)) b),
    z ∈ F2Word.walk (a + F2Word.sum (oddBottom u)) (oddRight u) ∧
    z ∈ F2Word.walk (b + F2Word.sum (evenRight v)) ((evenRight v).map Unit4.neg)

/-- The odd right walk filtered by the opposite physical even boundary. -/
def sharedRightEdges (u v : Word) (a b : GInt) : List (GInt × GInt) :=
  (edgesFrom (a + F2Word.sum (oddBottom u)) (oddRight u)).filter (fun e =>
    decide ((e.2,e.1) ∈ CellTile.boundaryEdges (shift (cellTileOf (evenTile v)) b)))

/-- The actual placed right block is part of the physical odd boundary. -/
theorem right_edges_physical (u : Word) (a : GInt) {e : GInt × GInt}
    (he : e ∈ edgesFrom (a + F2Word.sum (oddBottom u)) (oddRight u)) :
    e ∈ CellTile.boundaryEdges (shift (cellTileOf (oddTile u)) a) := by
  have hfrom := ((isBoundaryWordAt_iff _ 0 _).mp (OverlapSides.boundary_odd u)).2
  have hplaced : IsBoundaryFrom (shift (cellTileOf (oddTile u)) a) a
      (boundaryWordOf (oddBottom u) (oddRight u)) := by
    simpa only [shift, zero_add] using
      isBoundaryFrom_translate (cellTileOf (oddTile u)) 0 a _ hfrom
  rw [← hplaced.2.2, List.mem_toFinset]
  have hw : boundaryWordOf (oddBottom u) (oddRight u) =
      oddBottom u ++ (oddRight u ++ ((F2Word.rev (oddBottom u)).hat ++
        (F2Word.rev (oddRight u)).hat)) := by
    simp [boundaryWordOf, List.append_assoc]
  rw [hw, edgesFrom_append, List.mem_append, edgesFrom_append, List.mem_append]
  exact Or.inr (Or.inl he)

/-- The filtered list is exactly the physical directed shared-edge interface. -/
theorem mem_sharedRightEdges (u v : Word) (a b : GInt) (hends : SharedEndpoints u v a b)
    (e : GInt × GInt) :
    e ∈ sharedRightEdges u v a b ↔
      e ∈ CellTile.boundaryEdges (shift (cellTileOf (oddTile u)) a) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (shift (cellTileOf (evenTile v)) b) := by
  simp only [sharedRightEdges, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨hr,he⟩
    exact ⟨right_edges_physical u a hr,he⟩
  · rintro ⟨ho,he⟩
    have hx : e.1 ∈ AltItem5.sharedVerts (shift (cellTileOf (oddTile u)) a)
        (shift (cellTileOf (evenTile v)) b) := ⟨e,ho,he,Or.inl rfl⟩
    have hy : e.2 ∈ AltItem5.sharedVerts (shift (cellTileOf (oddTile u)) a)
        (shift (cellTileOf (evenTile v)) b) := ⟨e,ho,he,Or.inr rfl⟩
    have hr := SolPlacedCanonicalRight.odd_right_edge u a ho (hends e.1 hx).1 (hends e.2 hy).1
    exact ⟨hr,he⟩

/-- The physical odd interface reverses into an ordered sublist of the even left. -/
theorem shared_right_reversed_sublist (u v : Word) (a b : GInt) (hends : SharedEndpoints u v a b) :
    (reverseEdges (sharedRightEdges u v a b)).Sublist
      (edgesFrom (b + F2Word.sum (evenRight v)) ((evenRight v).map Unit4.neg)) := by
  apply oddRightEvenLeftReverseSublist u v a b (sharedRightEdges u v a b)
  · exact List.filter_sublist
  · intro e he
    obtain ⟨ho,hrev⟩ := (mem_sharedRightEdges u v a b hends e).1 he
    have hx : e.1 ∈ AltItem5.sharedVerts (shift (cellTileOf (oddTile u)) a)
        (shift (cellTileOf (evenTile v)) b) := ⟨e,ho,hrev,Or.inl rfl⟩
    have hy : e.2 ∈ AltItem5.sharedVerts (shift (cellTileOf (oddTile u)) a)
        (shift (cellTileOf (evenTile v)) b) := ⟨e,ho,hrev,Or.inr rfl⟩
    exact even_left_edge v b hrev (hends e.2 hy).2 (hends e.1 hx).2

#print axioms SolPlacedCanonicalRight.odd_right_edge
#print axioms Terra1PlacedCanonicalLeft.even_left_edge
#print axioms Terra1OppositeVerticalOrder.oddRightEvenLeftReverseSublist
#print axioms right_edges_physical
#print axioms mem_sharedRightEdges
#print axioms shared_right_reversed_sublist

end FLatticePaper.Tiles.Terra1ConditionalRightLeft
