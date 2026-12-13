import FLatticePaper.Tiles.JointFamilyPaper

/-! # The standard-copy boundary of an alternate tile

The boundary piece is the union of the placed paper standard boundary copies.
Its intersection with the full nonbase alternate tile is the same union. -/

namespace FLatticePaper.Tiles.AlternateBoundaryIntersection

open FLatticePaper.Farey FLatticePaper.Construction
open FLatticePaper.Tiles
open FLatticePaper.Tiles.SurgicalAltTiles

/-- The union of a list of physically placed tiles. -/
def tileUnion (ts : List Standard.Tile) : Standard.Tile :=
  ts.foldr (· ∪ ·) ∅

/-- The standard-copy boundary piece of the odd alternate child. -/
def oddBoundaryPiece (w : Word) : Standard.Tile :=
  tileUnion (altOddPFam w ++ altOddQFam w)

/-- The standard-copy boundary piece of the even alternate child. -/
def evenBoundaryPiece (w : Word) : Standard.Tile :=
  tileUnion (altEvenPFam w ++ altEvenQFam w)

/-- The paper odd-register boundary tile is the standard odd register tile. -/
theorem odd_register_paper_boundary (w : Word) :
    (Standard.stateAt w).tOdd = WeakStepPaper.paperS.bdry (SurgicalWeak.regsAt w).1 true := by
  change (Standard.stateAt w).tOdd = WeakStepPaper.regTile (SurgicalWeak.regsAt w).1 true
  generalize hr : (SurgicalWeak.regsAt w).1 = r
  cases r with
  | none => exact (WeakStepPaper.regsAt_tiles w).2.1 hr
  | some u => exact (WeakStepPaper.regsAt_tiles w).1 u hr

/-- The paper even-register boundary tile is the standard even register tile. -/
theorem even_register_paper_boundary (w : Word) :
    (Standard.stateAt w).tEven = WeakStepPaper.paperS.bdry (SurgicalWeak.regsAt w).2 false := by
  change (Standard.stateAt w).tEven = WeakStepPaper.regTile (SurgicalWeak.regsAt w).2 false
  generalize hr : (SurgicalWeak.regsAt w).2 = r
  cases r with
  | none => exact (WeakStepPaper.regsAt_tiles w).2.2.2 hr
  | some u => exact (WeakStepPaper.regsAt_tiles w).2.2.1 u hr

/-- Every standard boundary piece is contained in the full odd alternate tile. -/
theorem odd_boundary_subset (base : Word → Standard.Tile × Standard.Tile) (w : Word)
    (hw : ¬ Standard.IsBase w) : oddBoundaryPiece w ⊆ altOddTile base w := by
  intro z hz
  simp only [oddBoundaryPiece, tileUnion, altOddPFam, altOddQFam, List.cons_append,
    List.nil_append, List.foldr_cons, List.foldr_nil, Finset.union_empty, Finset.mem_union] at hz
  simp only [altOddTile, altChild, if_neg hw]
  simp only [altOddPieces, Finset.mem_union]
  tauto

/-- Every standard boundary piece is contained in the full even alternate tile. -/
theorem even_boundary_subset (base : Word → Standard.Tile × Standard.Tile) (w : Word)
    (hw : ¬ Standard.IsBase w) : evenBoundaryPiece w ⊆ altEvenTile base w := by
  intro z hz
  simp only [evenBoundaryPiece, tileUnion, altEvenPFam, altEvenQFam, List.cons_append,
    List.nil_append, List.foldr_cons, List.foldr_nil, Finset.union_empty, Finset.mem_union] at hz
  simp only [altEvenTile, altChild, if_neg hw]
  simp only [altEvenPieces, Finset.mem_union]
  tauto

/-- The odd alternate boundary piece intersects the full paper domain in exactly the standard-copy union. -/
theorem odd_boundary_intersection (w : Word) (hw : ¬ Standard.IsBase w) :
    oddBoundaryPiece w ∩ JointFamilyPaper.paperJointData.altBdry (some w) true =
      tileUnion (altOddPFam w ++ altOddQFam w) := by
  change oddBoundaryPiece w ∩ altOddTile PaperAltBase.paperAltBaseTiles w = oddBoundaryPiece w
  ext z
  simp only [Finset.mem_inter]
  exact ⟨And.left, fun hz => ⟨hz, odd_boundary_subset _ w hw hz⟩⟩

/-- The even alternate boundary piece intersects the full paper domain in exactly the standard-copy union. -/
theorem even_boundary_intersection (w : Word) (hw : ¬ Standard.IsBase w) :
    evenBoundaryPiece w ∩ JointFamilyPaper.paperJointData.altBdry (some w) false =
      tileUnion (altEvenPFam w ++ altEvenQFam w) := by
  change evenBoundaryPiece w ∩ altEvenTile PaperAltBase.paperAltBaseTiles w = evenBoundaryPiece w
  ext z
  simp only [Finset.mem_inter]
  exact ⟨And.left, fun hz => ⟨hz, even_boundary_subset _ w hw hz⟩⟩

end FLatticePaper.Tiles.AlternateBoundaryIntersection
