import FLatticePaper.Tiles.TilingGreen

/-! # Assembling cell boundaries from disjoint pieces -/

namespace FLatticePaper.Tiles.CellBoundaryUnion

private theorem reversed_edge_iff {X Y : CellTile} (h : Disjoint X Y)
    {c : GInt} {j : Fin 4} (hc : c ∈ X) :
    edgeRev (cellEdge c j) ∈ Y.boundaryEdges ↔ cellOther c j ∈ Y := by
  rw [← cellEdge_involution, mem_cellBoundary_iff]
  constructor
  · rintro ⟨d, hd, i, he, _⟩
    have hij : (d, i) = (cellOther c j, j + 2) := cellEdge_injective he
    have hd' : d = cellOther c j := congrArg Prod.fst hij
    simpa only [hd'] using hd
  · intro ho
    refine ⟨cellOther c j, ho, j + 2, rfl, ?_⟩
    rw [cellOther_involution]
    exact fun hy => Finset.disjoint_left.mp h hc hy

private theorem keeps_edge {X Y : CellTile} (h : Disjoint X Y) {c : GInt} {j : Fin 4}
    (hc : c ∈ X) (ho : cellOther c j ∉ X ∪ Y) :
    cellEdge c j ∈ X.boundaryEdges ∧ edgeRev (cellEdge c j) ∉ Y.boundaryEdges := by
  refine ⟨(mem_cellBoundary_iff _ _).mpr ⟨c, hc, j, rfl, ?_⟩, ?_⟩
  · exact fun hx => ho (Finset.mem_union.mpr (Or.inl hx))
  · exact fun hy => ho (Finset.mem_union.mpr (Or.inr ((reversed_edge_iff h hc).mp hy)))

private theorem keeps_cell {X Y : CellTile} (h : Disjoint X Y) {e : GInt × GInt}
    (he : e ∈ X.boundaryEdges) (hr : edgeRev e ∉ Y.boundaryEdges) :
    e ∈ (X ∪ Y).boundaryEdges := by
  obtain ⟨c, hc, j, rfl, ho⟩ := (mem_cellBoundary_iff _ _).mp he
  refine (mem_cellBoundary_iff _ _).mpr ⟨c, Finset.mem_union.mpr (Or.inl hc), j, rfl, ?_⟩
  intro hmem
  rcases Finset.mem_union.mp hmem with hx | hy
  · exact ho hx
  · exact hr ((reversed_edge_iff h hc).mpr hy)

/-- Gluing disjoint cell tiles removes the reversed edge matches from both boundaries. -/
theorem boundary_union {X Y : CellTile} (h : Disjoint X Y) :
    (X ∪ Y).boundaryEdges =
      (X.boundaryEdges.filter fun e => edgeRev e ∉ Y.boundaryEdges) ∪
        (Y.boundaryEdges.filter fun e => edgeRev e ∉ X.boundaryEdges) := by
  ext e
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · intro he
    obtain ⟨c, hc, j, rfl, ho⟩ := (mem_cellBoundary_iff _ _).mp he
    rcases Finset.mem_union.mp hc with hx | hy
    · exact Or.inl (keeps_edge h hx ho)
    · exact Or.inr (keeps_edge h.symm hy (by simpa only [Finset.union_comm] using ho))
  · rintro (⟨he, hr⟩ | ⟨he, hr⟩)
    · exact keeps_cell h he hr
    · simpa only [Finset.union_comm] using keeps_cell h.symm he hr

/-- The vertices of a cell union are the union of the vertices of its pieces. -/
theorem vertices_union (X Y : CellTile) : CellTile.vertices (X ∪ Y) = X.vertices ∪ Y.vertices := by
  ext z
  simp only [CellTile.vertices, Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨c, hc | hc, hz⟩
    · exact Or.inl ⟨c, hc, hz⟩
    · exact Or.inr ⟨c, hc, hz⟩
  · rintro (⟨c, hc, hz⟩ | ⟨c, hc, hz⟩)
    · exact ⟨c, Or.inl hc, hz⟩
    · exact ⟨c, Or.inr hc, hz⟩

end FLatticePaper.Tiles.CellBoundaryUnion
