import FLatticePaper.Tiles.AltItem5
import FLatticePaper.Tiles.BoundaryWalks

/-! Quarter-turn transport of physical shared edges and their order. -/

namespace FLatticePaper.Tiles.OrderedContactRotation

open FLatticePaper.Farey
open Standard BoundaryTransport BoundaryWalks

private theorem mem_rotated_boundary (T : CellTile) (v : GInt) (e : GInt × GInt) :
    transE v (rotE e) ∈ CellTile.boundaryEdges (shift (rotCells T) v) ↔ e ∈ T.boundaryEdges := by
  rw [AltItem5.mem_boundaryEdges_shift]
  simp only [transE, add_sub_cancel_right]
  rw [boundaryEdges_rotCells, Finset.mem_image]
  constructor
  · rintro ⟨d, hd, hde⟩
    have hd' : d = e := rotE_injective hde
    simpa only [hd'] using hd
  · intro he
    exact ⟨e, he, rfl⟩

/-- Rotation and common translation preserve both directions of a physical shared edge. -/
theorem shared_edge (X Y : CellTile) (v : GInt) (e : GInt × GInt) :
    (transE v (rotE e) ∈ CellTile.boundaryEdges (shift (rotCells X) v) ∧
      edgeRev (transE v (rotE e)) ∈ CellTile.boundaryEdges (shift (rotCells Y) v)) ↔
      e ∈ X.boundaryEdges ∧ edgeRev e ∈ Y.boundaryEdges := by
  change (transE v (rotE e) ∈ CellTile.boundaryEdges (shift (rotCells X) v) ∧
      transE v (rotE (edgeRev e)) ∈ CellTile.boundaryEdges (shift (rotCells Y) v)) ↔ _
  rw [mem_rotated_boundary, mem_rotated_boundary]

/-- The same selection of edges remains in order in the turned boundary word. -/
theorem sublist (v c : GInt) (w : F2Word) (xs : List (GInt × GInt))
    (h : xs.Sublist (edgesFrom c w)) :
    (xs.map (transE v ∘ rotE)).Sublist (edgesFrom (rotI c + v) (w.map Unit4.mulI)) := by
  rw [edgesFrom_translate, edgesFrom_rotI, List.map_map]
  exact h.map _

end FLatticePaper.Tiles.OrderedContactRotation
