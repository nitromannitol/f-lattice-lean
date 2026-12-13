import FLatticePaper.Tiles.MonotoneSharedEdge
import FLatticePaper.Tiles.WalkCover

namespace FLatticePaper.Tiles.SolFixedInterfaceSideContainment

open FLatticePaper.Farey

/-- A cell boundary contains at most one orientation of each unit edge. -/
theorem reverse_not_boundary (T : CellTile) (x y : GInt)
    (he : (x, y) ∈ T.boundaryEdges) : (y, x) ∉ T.boundaryEdges := by
  intro hr
  rcases boundary_out T x y he with ⟨rfl, hcell, hother⟩ | ⟨rfl, hcell, hother⟩ |
    ⟨rfl, hcell, hother⟩ | ⟨rfl, hcell, hother⟩
  · have hw : (x + gOne, x + gOne - gOne) ∈ T.boundaryEdges := by simpa using hr
    exact ((WalkCover.west_mem_boundaryEdges_iff T _).mp hw).2 (by simpa using hcell)
  · have hs : (x + gI, x + gI - gI) ∈ T.boundaryEdges := by simpa using hr
    exact hother (by simpa using ((WalkCover.south_mem_boundaryEdges_iff T _).mp hs).1)
  · have he' : (x - gOne, x - gOne + gOne) ∈ T.boundaryEdges := by simpa using hr
    exact hother ((SubCriteria.east_mem_boundaryEdges_iff T _).mp he').1
  · have hn : (x - gI, x - gI + gI) ∈ T.boundaryEdges := by simpa using hr
    exact ((SubCriteria.north_mem_boundaryEdges_iff T _).mp hn).2 hcell

/-- A forward horizontal boundary walk contains every boundary edge with both endpoints on it. -/
theorem edge_mem_horizontal_side (T : CellTile) (c : GInt) (w : F2Word)
    (hsteps : ∀ s ∈ w, s = .one ∨ s = .i)
    (hboundary : ∀ e ∈ edgesFrom c w, e ∈ T.boundaryEdges) {x y : GInt}
    (he : (x, y) ∈ T.boundaryEdges) (hx : x ∈ F2Word.walk c w) (hy : y ∈ F2Word.walk c w) :
    (x, y) ∈ edgesFrom c w := by
  rcases boundary_out T x y he with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
  · exact MonotoneSharedEdge.of_positive_step c w hsteps hx hy (Or.inl h)
  · exact MonotoneSharedEdge.of_positive_step c w hsteps hx hy (Or.inr h)
  · have hr : (y, x) ∈ edgesFrom c w :=
      MonotoneSharedEdge.of_positive_step c w hsteps hy hx (Or.inl (by rw [h, sub_add_cancel]))
    exact (reverse_not_boundary T x y he (hboundary _ hr)).elim
  · have hr : (y, x) ∈ edgesFrom c w :=
      MonotoneSharedEdge.of_positive_step c w hsteps hy hx (Or.inr (by rw [h, sub_add_cancel]))
    exact (reverse_not_boundary T x y he (hboundary _ hr)).elim

#print axioms reverse_not_boundary
#print axioms edge_mem_horizontal_side

end FLatticePaper.Tiles.SolFixedInterfaceSideContainment
