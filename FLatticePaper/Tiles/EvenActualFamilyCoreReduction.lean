import FLatticePaper.Tiles.EvenTypeThreeRowHullReduction
import FLatticePaper.Tiles.Even113CoreAttachment

/-! The actual even alternate-family cell core and its connectivity reduction. -/
namespace FLatticePaper.Tiles.EvenActualFamilyCoreReduction
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SurgicalAlt SurgicalAltTiles AlternateBoundaryIntersection
open CellRealizationRowHull EvenTypeThreeRowHullReduction

/-- Reconstruct cells from each actual placed tile in the even alternate parent families. -/
def actualCore (w : Word) : CellTile :=
  (altEvenPFam w ++ altEvenQFam w).toFinset.biUnion cellTileOf

/-- Membership identifies an actual family tile containing all four cell corners. -/
theorem mem_actualCore_iff (w : Word) (c : GInt) :
    c ∈ actualCore w ↔ ∃ P ∈ altEvenPFam w ++ altEvenQFam w, c ∈ cellTileOf P := by
  simp only [actualCore,Finset.mem_biUnion,List.mem_toFinset]

/-- The actual family core is contained in the tight reconstruction of the boundary piece. -/
theorem core_subset (w : Word) : actualCore w ⊆ cellTileOf (evenBoundaryPiece w) := by
  intro c hc
  obtain ⟨P,hP,hcP⟩ := (mem_actualCore_iff w c).mp hc
  have hsub : P ⊆ evenBoundaryPiece w := by
    change P ⊆ tileUnion (altEvenPFam w ++ altEvenQFam w)
    exact Even113TightNonempty.in_tileUnion _ _ hP
  exact Even113CoreAttachment.cellTile_mono hsub hcP

/-- Tight edge connectivity follows from connectivity and universal attachment to the actual core. -/
theorem tight_connected_of_core (w : Word) (hcore : EdgeConnected (actualCore w))
    (hattach : ∀ c ∈ cellTileOf (evenBoundaryPiece w),
      c ∈ actualCore w ∨ ∃ s ∈ actualCore w, CellAdj s c) :
    EdgeConnected (cellTileOf (evenBoundaryPiece w)) := by
  apply (edgeConnected_iff _).mpr
  exact edgeConnectedIn_of_core ((edgeConnected_iff _).mp hcore) (core_subset w) hattach

/-- The general type-three row hull follows from the same two actual-family geometry inputs. -/
theorem rowHull_of_core (w : Word) (hw : ¬ IsBase w) (ht : altTypeOf w = some Digit.three)
    (hcore : EdgeConnected (actualCore w))
    (hattach : ∀ c ∈ cellTileOf (evenBoundaryPiece w),
      c ∈ actualCore w ∨ ∃ s ∈ actualCore w, CellAdj s c) :
    IsSimpleTile (rowHull (cellTileOf (evenBoundaryPiece w))) ∧
      (rowHull (cellTileOf (evenBoundaryPiece w))).vertices ∩
        JointFamilyPaper.paperJointData.altBdry (some w) false = evenBoundaryPiece w :=
  even_type_three_rowHull w hw ht (tight_connected_of_core w hcore hattach)
end FLatticePaper.Tiles.EvenActualFamilyCoreReduction
