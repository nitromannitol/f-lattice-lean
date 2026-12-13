import FLatticePaper.Tiles.LiteralOneOne.SolFixedInterfaceSideContainment
import FLatticePaper.Tiles.OverlapSides
import FLatticePaper.Tiles.SeamBase
import FLatticePaper.Tiles.StandardSimple

namespace FLatticePaper.Tiles.SolPlacedCanonicalBottom

open FLatticePaper.Farey
open Standard StandardClause StandardBoundary BoundaryWalks

private theorem placed_bottom_of_endpoints (T : CellTile) (a : GInt) (b r : F2Word)
    (hword : IsBoundaryWordAt T 0 (boundaryWordOf b r))
    (hsteps : ∀ s ∈ b, s = .one ∨ s = .i) {x y : GInt}
    (he : (x, y) ∈ CellTile.boundaryEdges (shift T a))
    (hx : x ∈ F2Word.walk a b) (hy : y ∈ F2Word.walk a b) :
    (x, y) ∈ edgesFrom a b := by
  have hfrom := ((isBoundaryWordAt_iff T 0 (boundaryWordOf b r)).mp hword).2
  have hplaced : IsBoundaryFrom (shift T a) a (boundaryWordOf b r) := by
    simpa only [shift, zero_add] using isBoundaryFrom_translate T 0 a (boundaryWordOf b r) hfrom
  exact SolFixedInterfaceSideContainment.edge_mem_horizontal_side _ a b hsteps
    (fun _ h => SeamBase.mem_boundary_of_prefix hplaced h) he hx hy

/-- Endpoint containment on an odd parent's placed bottom implies directed edge containment. -/
theorem odd_bottom_edge (u : Word) (a : GInt) {x y : GInt}
    (he : (x, y) ∈ CellTile.boundaryEdges (shift (cellTileOf (oddTile u)) a))
    (hx : x ∈ F2Word.walk a (oddBottom u)) (hy : y ∈ F2Word.walk a (oddBottom u)) :
    (x, y) ∈ edgesFrom a (oddBottom u) :=
  placed_bottom_of_endpoints _ a _ _ (OverlapSides.boundary_odd u)
    (StandardSimple.oddBottom_letters u) he hx hy

/-- Endpoint containment on an even parent's placed bottom implies directed edge containment. -/
theorem even_bottom_edge (v : Word) (a : GInt) {x y : GInt}
    (he : (x, y) ∈ CellTile.boundaryEdges (shift (cellTileOf (evenTile v)) a))
    (hx : x ∈ F2Word.walk a (evenBottom v)) (hy : y ∈ F2Word.walk a (evenBottom v)) :
    (x, y) ∈ edgesFrom a (evenBottom v) :=
  placed_bottom_of_endpoints _ a _ _ (OverlapSides.boundary_even v)
    (StandardSimple.evenBottom_letters v) he hx hy

#print axioms odd_bottom_edge
#print axioms even_bottom_edge

end FLatticePaper.Tiles.SolPlacedCanonicalBottom
