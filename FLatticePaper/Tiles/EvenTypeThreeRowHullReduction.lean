import FLatticePaper.Tiles.Even113TightNonempty
import FLatticePaper.Tiles.Even113RowFillSafety

/-! General even type-three row-hull realization from tight edge connectivity. -/
namespace FLatticePaper.Tiles.EvenTypeThreeRowHullReduction
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SurgicalAlt SurgicalAltTiles AlternateBoundaryIntersection
open Even211BoundaryCornerCoverage Even113TightReconstruction Even113RowFillSafety
open CellRealizationRowHull

/-- The offset of the first actual odd-parent copy in the even alternate family. -/
def firstOddOffset (w : Word) : GInt :=
  coeffOff (texV1Odd (parentsAt w).odd) (texV2 (parentsAt w).odd)
    (texV1Even (parentsAt w).even) (texV2 (parentsAt w).even)
    (altQ0Coeff (phase w == 1) .p1Plus)

/-- A nonbase word has a cell in its actual tight even boundary reconstruction. -/
theorem tight_nonempty (w : Word) (hw : ¬ IsBase w) :
    (cellTileOf (evenBoundaryPiece w)).Nonempty := by
  have hn : IsNormalised (stateAt w).tOdd :=
    ((norm_all w).2.1).resolve_left (fun h => hw (Or.inr (Or.inl h)))
  have hm : shift (stateAt w).tOdd (firstOddOffset w) ∈ altEvenPFam w := by
    change shift (stateAt w).tOdd (firstOddOffset w) ∈
      [shift (stateAt w).tOdd (firstOddOffset w), _]
    simp
  have hp : firstOddOffset w ∈ shift (stateAt w).tOdd (firstOddOffset w) := by
    rw [mem_shift]
    simpa using hn.1
  have hv : firstOddOffset w ∈ evenBoundaryPiece w := by
    change firstOddOffset w ∈ tileUnion (altEvenPFam w ++ altEvenQFam w)
    exact Even113TightNonempty.in_tileUnion _ _ (List.mem_append.mpr (Or.inl hm)) hp
  apply Even113TightNonempty.nonempty_of_vertex _ (firstOddOffset w)
  rw [vertices_of_cornercc _ (even_boundary_has_corner_cell w)]
  exact hv

/-- Type-three realization, with tight edge connectivity as the remaining geometric input. -/
theorem even_type_three_rowHull (w : Word) (hw : ¬ IsBase w)
    (ht : altTypeOf w = some Digit.three)
    (hconn : EdgeConnected (cellTileOf (evenBoundaryPiece w))) :
    IsSimpleTile (rowHull (cellTileOf (evenBoundaryPiece w))) ∧
      (rowHull (cellTileOf (evenBoundaryPiece w))).vertices ∩
        JointFamilyPaper.paperJointData.altBdry (some w) false = evenBoundaryPiece w := by
  have hvertices : (cellTileOf (evenBoundaryPiece w)).vertices = evenBoundaryPiece w :=
    vertices_of_cornercc _ (even_boundary_has_corner_cell w)
  have hdomain : JointFamilyPaper.paperJointData.altBdry (some w) false = evenBoundaryPiece w :=
    even_domain_eq_standard_copies w hw ht
  have hinter : (cellTileOf (evenBoundaryPiece w)).vertices ∩
      JointFamilyPaper.paperJointData.altBdry (some w) false = evenBoundaryPiece w := by
    rw [hvertices,hdomain,Finset.inter_self]
  have hfill : ∀ c ∈ rowHull (cellTileOf (evenBoundaryPiece w)),
      c ∉ cellTileOf (evenBoundaryPiece w) →
      Disjoint (cellCorners c) (JointFamilyPaper.paperJointData.altBdry (some w) false \ evenBoundaryPiece w) := by
    intro c _ _
    rw [hdomain,Finset.sdiff_self]
    apply Finset.disjoint_left.mpr
    intro x _ hx
    exact Finset.notMem_empty x hx
  exact simple_realization_of_row_fill (tight_nonempty w hw) hconn hinter hfill
end FLatticePaper.Tiles.EvenTypeThreeRowHullReduction
