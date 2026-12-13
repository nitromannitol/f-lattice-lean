import FLatticePaper.Tiles.SameParentOddExits
import FLatticePaper.Tiles.AltItem5
import FLatticePaper.Tiles.SeamSymm
import FLatticePaper.Tiles.FixedInterfaceExact

/-! Physical-edge emptiness for the site-disjoint first-odd parent pairs. -/
namespace FLatticePaper.Tiles.ThreeOneOddDisjointPhysical

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue ThreeOneHorizontal FixedInterfaceExact

/-- Site-disjoint placed tiles have no directed shared boundary edge. -/
theorem disjoint_edges (T U : Tile) (a b : Site) (hdis : Disjoint (shift T a) (shift U b)) :
    sharedEdges (shift (cellTileOf T) a) (shift (cellTileOf U) b) = ∅ := by
  have hplaced : sharedEdges (cellTileOf (shift T a)) (cellTileOf (shift U b)) = ∅ := by
    rw [SeamSymm.cellTileOf_shift, SeamSymm.cellTileOf_shift]
    ext e
    simp only [Set.mem_empty_iff_false, iff_false]
    intro he
    have hp := (AltItem5.mem_of_boundaryEdge T a e he.1).1
    have hq := (AltItem5.mem_of_boundaryEdge U b (e.2, e.1) he.2).2
    exact (Finset.disjoint_left.mp hdis) hp hq
  rw [SeamSymm.cellTileOf_shift, SeamSymm.cellTileOf_shift] at hplaced
  change sharedEdges ((cellTileOf T).image (· + a)) ((cellTileOf U).image (· + b)) = ∅
  exact hplaced

/-- The actual three disjoint Q pairs have no physical edges in either direction. -/
theorem far_pairs (k : ℕ) :
    let C := fun i : ℕ => shift (cellTileOf (evenTile (run k))) ((oddQ (exitWord k)).getD i 0)
    (sharedEdges (C 0) (C 2) = ∅ ∧ sharedEdges (C 2) (C 0) = ∅) ∧
    (sharedEdges (C 1) (C 2) = ∅ ∧ sharedEdges (C 2) (C 1) = ∅) ∧
    (sharedEdges (C 1) (C 3) = ∅ ∧ sharedEdges (C 3) (C 1) = ∅) := by
  obtain ⟨h02, h12, h13⟩ := SameParentOddExits.first_separated k
  exact ⟨⟨disjoint_edges _ _ _ _ h02, disjoint_edges _ _ _ _ h02.symm⟩,
    ⟨disjoint_edges _ _ _ _ h12, disjoint_edges _ _ _ _ h12.symm⟩,
    ⟨disjoint_edges _ _ _ _ h13, disjoint_edges _ _ _ _ h13.symm⟩⟩

end FLatticePaper.Tiles.ThreeOneOddDisjointPhysical
