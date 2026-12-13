import FLatticePaper.Tiles.ThreeTwoSwappedSameParentSites
import FLatticePaper.Tiles.LiteralOneOne.Terra1P0Q0P0Q2Classification

/-! Empty physical interfaces of the extreme same-parent pairs at the second exits. -/
namespace FLatticePaper.Tiles.SecondExitExtremePhysicalEmpty

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue ThreeTwoEven
open ThreeTwoSwappedSameParentSites
open Terra1P0Q0P0Q2Classification

/-- Neither direction of the actual ordinary extreme P-copy interface has any edge. -/
theorem ordinary (k : ℕ) :
    let A := shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 0 0)
    let B := shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 3 0)
    FixedInterfaceExact.sharedEdges A B = ∅ ∧ FixedInterfaceExact.sharedEdges B A = ∅ :=
  ⟨no_edges_of_disjoint _ _ _ _ (source_extreme_disjoint k),
    no_edges_of_disjoint _ _ _ _ (source_extreme_disjoint k).symm⟩

/-- Neither direction of the actual swapped extreme Q-copy interface has any edge. -/
theorem swapped (k : ℕ) :
    let A := shift (cellTileOf (evenTile (swapW (oddRun k))))
      ((oddQ (TwoThreeOrderedPhysicalJ1.twoExit k)).getD 0 0)
    let B := shift (cellTileOf (evenTile (swapW (oddRun k))))
      ((oddQ (TwoThreeOrderedPhysicalJ1.twoExit k)).getD 3 0)
    FixedInterfaceExact.sharedEdges A B = ∅ ∧ FixedInterfaceExact.sharedEdges B A = ∅ :=
  ⟨no_edges_of_disjoint _ _ _ _ (target_extreme_disjoint k),
    no_edges_of_disjoint _ _ _ _ (target_extreme_disjoint k).symm⟩

end FLatticePaper.Tiles.SecondExitExtremePhysicalEmpty
