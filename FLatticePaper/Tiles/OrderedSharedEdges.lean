import FLatticePaper.Tiles.AltItem5
import FLatticePaper.Tiles.WalkRows

/-! # Ordering the exact shared edges by the first tile's boundary word -/

namespace FLatticePaper.Tiles.OrderedSharedEdges

open FLatticePaper.Farey

/-- Filter a boundary walk by the reversed boundary edges of the other tile. -/
def fromWord (Y : CellTile) (c : GInt) (w : F2Word) : List (GInt × GInt) :=
  (edgesFrom c w).filter fun e => decide ((e.2, e.1) ∈ Y.boundaryEdges)

/-- The retained directed edges have the same relative order as in the boundary word. -/
theorem sublist (Y : CellTile) (c : GInt) (w : F2Word) :
    (fromWord Y c w).Sublist (edgesFrom c w) :=
  List.filter_sublist

/-- A boundary word lists exactly the directed common edges after filtering, with no repetitions. -/
theorem exact_of_boundary {X Y : CellTile} {c : GInt} {w : F2Word}
    (h : IsBoundaryWordAt X c w) :
    (fromWord Y c w).Nodup ∧
      (fromWord Y c w).toFinset = X.boundaryEdges.filter (fun e => (e.2, e.1) ∈ Y.boundaryEdges) := by
  obtain ⟨_, _, hnd, he⟩ := h
  rw [zip_walk_eq] at hnd he
  refine ⟨hnd.sublist (sublist Y c w), ?_⟩
  ext e
  have he' : e ∈ edgesFrom c w ↔ e ∈ X.boundaryEdges := by
    rw [← he, List.mem_toFinset]
  simp [fromWord, he']

end FLatticePaper.Tiles.OrderedSharedEdges
