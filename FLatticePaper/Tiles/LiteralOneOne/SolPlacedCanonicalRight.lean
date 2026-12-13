import FLatticePaper.Tiles.LiteralOneOne.SolFixedInterfaceQuarterSide
import FLatticePaper.Tiles.OverlapSides
import FLatticePaper.Tiles.StandardSimple

namespace FLatticePaper.Tiles.SolPlacedCanonicalRight

open FLatticePaper.Farey
open Standard StandardClause StandardBoundary BoundaryWalks

private theorem placed_right_boundary (T : CellTile) (a : GInt) (b r : F2Word)
    (hword : IsBoundaryWordAt T 0 (boundaryWordOf b r)) :
    ∀ e ∈ edgesFrom (a + F2Word.sum b) r, e ∈ CellTile.boundaryEdges (shift T a) := by
  have hfrom := ((isBoundaryWordAt_iff T 0 (boundaryWordOf b r)).mp hword).2
  have hplaced : IsBoundaryFrom (shift T a) a (boundaryWordOf b r) := by
    simpa only [shift, zero_add] using isBoundaryFrom_translate T 0 a (boundaryWordOf b r) hfrom
  intro e he
  rw [← hplaced.2.2, List.mem_toFinset]
  have hword' : boundaryWordOf b r = b ++ (r ++ ((F2Word.rev b).hat ++ (F2Word.rev r).hat)) := by
    simp [boundaryWordOf, List.append_assoc]
  rw [hword', edgesFrom_append, List.mem_append, edgesFrom_append, List.mem_append]
  exact Or.inr (Or.inl he)

/-- A physical edge on the two endpoints of a placed odd right walk is a directed edge of that walk. -/
theorem odd_right_edge (u : Word) (a : GInt) {x y : GInt}
    (he : (x, y) ∈ CellTile.boundaryEdges (shift (cellTileOf (oddTile u)) a))
    (hx : x ∈ F2Word.walk (a + F2Word.sum (oddBottom u)) (oddRight u))
    (hy : y ∈ F2Word.walk (a + F2Word.sum (oddBottom u)) (oddRight u)) :
    (x, y) ∈ edgesFrom (a + F2Word.sum (oddBottom u)) (oddRight u) :=
  SolFixedInterfaceQuarterSide.edge_mem_quarter_side _ _ _
    (StandardSimple.evenBottom_letters (u.map Digit.swapTwoThree))
    (placed_right_boundary _ a _ _ (OverlapSides.boundary_odd u)) he hx hy

/-- A physical edge on the two endpoints of a placed even right walk is a directed edge of that walk. -/
theorem even_right_edge (v : Word) (a : GInt) {x y : GInt}
    (he : (x, y) ∈ CellTile.boundaryEdges (shift (cellTileOf (evenTile v)) a))
    (hx : x ∈ F2Word.walk (a + F2Word.sum (evenBottom v)) (evenRight v))
    (hy : y ∈ F2Word.walk (a + F2Word.sum (evenBottom v)) (evenRight v)) :
    (x, y) ∈ edgesFrom (a + F2Word.sum (evenBottom v)) (evenRight v) :=
  SolFixedInterfaceQuarterSide.edge_mem_quarter_side _ _ _
    (StandardSimple.oddBottom_letters (v.map Digit.swapTwoThree))
    (placed_right_boundary _ a _ _ (OverlapSides.boundary_even v)) he hx hy

#print axioms odd_right_edge
#print axioms even_right_edge

end FLatticePaper.Tiles.SolPlacedCanonicalRight
