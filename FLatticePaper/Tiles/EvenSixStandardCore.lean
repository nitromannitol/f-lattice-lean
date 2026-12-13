import FLatticePaper.Tiles.EvenFamilyEntryConnectivity

/-! The six actual standard-parent cell copies in an even alternate boundary. -/
namespace FLatticePaper.Tiles.EvenSixStandardCore
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SurgicalAlt SurgicalAltTiles SurgicalDict
open EvenFamilyEntryConnectivity AlternateBoundaryIntersection

/-- The exact phase-dependent coefficient offset in the actual even family. -/
def copyOffset (w : Word) (piece : AltQ0Piece) : GInt :=
  coeffOff (texV1Odd (parentsAt w).odd) (texV2 (parentsAt w).odd)
    (texV1Even (parentsAt w).even) (texV2 (parentsAt w).even)
    (altQ0Coeff (phase w == 1) piece)

/-- The two odd and four even standard-parent cell copies. -/
def sixCore (w : Word) : CellTile :=
  shift (cellTileOf (stateAt w).tOdd) (copyOffset w .p1Plus) ∪
  shift (cellTileOf (stateAt w).tOdd) (copyOffset w .p1Minus) ∪
  shift (cellTileOf (stateAt w).tEven) (copyOffset w .dsQ1Plus) ∪
  shift (cellTileOf (stateAt w).tEven) (evenDoublingShift w + copyOffset w .dsQ1Plus) ∪
  shift (cellTileOf (stateAt w).tEven) (copyOffset w .dsQ1Minus) ∪
  shift (cellTileOf (stateAt w).tEven) (evenDoublingShift w + copyOffset w .dsQ1Minus)

/-- Both pieces of a shifted doubled site tile contribute cell cores to any containing tile. -/
theorem doubled_cores_subset (T R : Tile) (s t : GInt)
    (h : shift (doubled T s) t ⊆ R) :
    shift (cellTileOf T) t ⊆ cellTileOf R ∧
      shift (cellTileOf T) (s + t) ⊆ cellTileOf R := by
  have hs : shift T t ∪ shift T (s + t) ⊆ R := by
    simpa only [doubled,shift_union,shift_shift] using h
  exact ⟨Even113CoreAttachment.shifted_core_subset T R t (Finset.union_subset_iff.mp hs).1,
    Even113CoreAttachment.shifted_core_subset T R (s + t) (Finset.union_subset_iff.mp hs).2⟩

/-- Each of the six standard copies lies in the actual even alternate boundary. -/
theorem sixCore_subset (w : Word) : sixCore w ⊆ cellTileOf (evenBoundaryPiece w) := by
  let fam := altEvenPFam w ++ altEvenQFam w
  have hp0 : shift (stateAt w).tOdd (copyOffset w .p1Plus) ∈ fam := by
    apply List.mem_append.mpr
    left
    exact List.Mem.head _
  have hp1 : shift (stateAt w).tOdd (copyOffset w .p1Minus) ∈ fam := by
    apply List.mem_append.mpr
    left
    exact List.Mem.tail _ (List.Mem.head _)
  have hq0 : shift (doubled (stateAt w).tEven (evenDoublingShift w))
      (copyOffset w .dsQ1Plus) ∈ fam := by
    apply List.mem_append.mpr
    right
    exact List.Mem.head _
  have hq1 : shift (doubled (stateAt w).tEven (evenDoublingShift w))
      (copyOffset w .dsQ1Minus) ∈ fam := by
    apply List.mem_append.mpr
    right
    exact List.Mem.tail _ (List.Mem.head _)
  have hP0 : shift (stateAt w).tOdd (copyOffset w .p1Plus) ⊆ evenBoundaryPiece w :=
    Even113TightNonempty.in_tileUnion _ _ hp0
  have hP1 : shift (stateAt w).tOdd (copyOffset w .p1Minus) ⊆ evenBoundaryPiece w :=
    Even113TightNonempty.in_tileUnion _ _ hp1
  have hQ0 : shift (doubled (stateAt w).tEven (evenDoublingShift w))
      (copyOffset w .dsQ1Plus) ⊆ evenBoundaryPiece w :=
    Even113TightNonempty.in_tileUnion _ _ hq0
  have hQ1 : shift (doubled (stateAt w).tEven (evenDoublingShift w))
      (copyOffset w .dsQ1Minus) ⊆ evenBoundaryPiece w :=
    Even113TightNonempty.in_tileUnion _ _ hq1
  have h0 := doubled_cores_subset _ _ _ _ hQ0
  have h1 := doubled_cores_subset _ _ _ _ hQ1
  simp only [sixCore,Finset.union_subset_iff]
  exact ⟨⟨⟨⟨⟨Even113CoreAttachment.shifted_core_subset _ _ _ hP0,
    Even113CoreAttachment.shifted_core_subset _ _ _ hP1⟩,h0.1⟩,h0.2⟩,h1.1⟩,h1.2⟩
end FLatticePaper.Tiles.EvenSixStandardCore
