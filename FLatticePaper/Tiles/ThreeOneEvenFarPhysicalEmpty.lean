import FLatticePaper.Tiles.SameParentSeparatedExits
import FLatticePaper.Tiles.ThreeOneEvenPeriodNeighborPhysical
import FLatticePaper.Tiles.LiteralOneOne.Terra1P0Q0P0Q2Classification

/-! Empty physical interfaces of the separated first-even same-parent copies. -/
namespace FLatticePaper.Tiles.ThreeOneEvenFarPhysicalEmpty

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue ThreeOneHorizontal FixedInterfaceExact
private abbrev placedCells := ThreeOneEvenPeriodNeighborPhysical.cells

private theorem empty_of_site_disjoint (k : ℕ) (i j : Fin 4)
    (h : Disjoint
      (shift (oddTile (run k)) ((evenP (exitWord k)).getD i.val 0))
      (shift (oddTile (run k)) ((evenP (exitWord k)).getD j.val 0))) :
    sharedEdges (placedCells k i) (placedCells k j) = ∅ ∧ sharedEdges (placedCells k j) (placedCells k i) = ∅ :=
  ⟨Terra1P0Q0P0Q2Classification.no_edges_of_disjoint _ _ _ _ h,
    Terra1P0Q0P0Q2Classification.no_edges_of_disjoint _ _ _ _ h.symm⟩

/-- Both directed physical interfaces are empty for each of the three far pairs. -/
theorem far_pairs (k : ℕ) :
    (sharedEdges (placedCells k 0) (placedCells k 2) = ∅ ∧ sharedEdges (placedCells k 2) (placedCells k 0) = ∅) ∧
    (sharedEdges (placedCells k 0) (placedCells k 3) = ∅ ∧ sharedEdges (placedCells k 3) (placedCells k 0) = ∅) ∧
    (sharedEdges (placedCells k 1) (placedCells k 3) = ∅ ∧ sharedEdges (placedCells k 3) (placedCells k 1) = ∅) := by
  obtain ⟨h02, h03, h13⟩ := SameParentSeparatedExits.first_even_P_separated k
  exact ⟨empty_of_site_disjoint k 0 2 h02, empty_of_site_disjoint k 0 3 h03,
    empty_of_site_disjoint k 1 3 h13⟩

end FLatticePaper.Tiles.ThreeOneEvenFarPhysicalEmpty
