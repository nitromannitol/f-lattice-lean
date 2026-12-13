import FLatticePaper.Tiles.Even323TightBounds
import FLatticePaper.Tiles.Even113CoreConnectivity
import FLatticePaper.Tiles.Even113CoreAttachment

/-! The connected six-parent cell core in the literal even [three,two,three] tile. -/
namespace FLatticePaper.Tiles.Even323CoreConnectivity
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteInduction AlternateBoundaryIntersection Even323TightBounds
open Even113CoreConnectivity Even113CoreAttachment

def required : Finset GInt := evenBoundaryPiece [Digit.three,Digit.two,Digit.three]
def tight : CellTile := cellTileOf required

def core : CellTile :=
    shift (cellTileOf oddParent) (11,3) ∪ shift (cellTileOf oddParent) (-22,16) ∪
    shift (cellTileOf evenParent) 0 ∪ shift (cellTileOf evenParent) (-14,2) ∪
    shift (cellTileOf evenParent) (5,7) ∪ shift (cellTileOf evenParent) (-9,9)

/-- Four compact parent reads for one cell. -/
def oddCell (c : GInt) : Bool := decide
  (InH (⟨1,4⟩ : Fraction) c ∧ InH (⟨1,4⟩ : Fraction) (c + gOne) ∧
   InH (⟨1,4⟩ : Fraction) (c + gI) ∧ InH (⟨1,4⟩ : Fraction) (c + (gOne + gI)))
def evenCell (c : GInt) : Bool := decide
  (InH (⟨3,11⟩ : Fraction) c ∧ InH (⟨3,11⟩ : Fraction) (c + gOne) ∧
   InH (⟨3,11⟩ : Fraction) (c + gI) ∧ InH (⟨3,11⟩ : Fraction) (c + (gOne + gI)))

theorem oddCell_iff (c : GInt) : c ∈ cellTileOf oddParent ↔ oddCell c = true := by
  simp only [SubCriteria.mem_cellTileOf_iff,cellCorners,Finset.insert_subset_iff,
    Finset.singleton_subset_iff,oddCell,decide_eq_true_eq,← odd_parent_iff]

theorem evenCell_iff (c : GInt) : c ∈ cellTileOf evenParent ↔ evenCell c = true := by
  simp only [SubCriteria.mem_cellTileOf_iff,cellCorners,Finset.insert_subset_iff,
    Finset.singleton_subset_iff,evenCell,decide_eq_true_eq,← even_parent_iff]

/-- Each of the six actual placed cores lies in the tight reconstruction. -/
theorem core_subset : core ⊆ tight := by
  have hA : shift oddParent (11,3) ⊆ required := by
    intro z hz
    exact (required_iff z).mpr (Or.inl (mem_shift.mp hz))
  have hB : shift oddParent (-22,16) ⊆ required := by
    intro z hz
    exact (required_iff z).mpr (Or.inr (Or.inl (mem_shift.mp hz)))
  have hC : shift evenParent 0 ⊆ required := by
    intro z hz
    exact (required_iff z).mpr (Or.inr (Or.inr (Or.inl (by simpa using (mem_shift.mp hz)))))
  have hD : shift evenParent (-14,2) ⊆ required := by
    intro z hz
    exact (required_iff z).mpr (Or.inr (Or.inr (Or.inr (Or.inl (mem_shift.mp hz)))))
  have hE : shift evenParent (5,7) ⊆ required := by
    intro z hz
    exact (required_iff z).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_shift.mp hz))))))
  have hF : shift evenParent (-9,9) ⊆ required := by
    intro z hz
    exact (required_iff z).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_shift.mp hz))))))
  change core ⊆ cellTileOf required
  simp only [core,Finset.union_subset_iff]
  exact ⟨⟨⟨⟨⟨shifted_core_subset _ _ _ hA,shifted_core_subset _ _ _ hB⟩,
    shifted_core_subset _ _ _ hC⟩,shifted_core_subset _ _ _ hD⟩,
    shifted_core_subset _ _ _ hE⟩,shifted_core_subset _ _ _ hF⟩

/-- A literal odd-parent cell witnesses nonemptiness. -/
theorem core_nonempty : core.Nonempty := by
  have ha : ((9,6) : GInt) ∈ shift (cellTileOf oddParent) (11,3) := by
    rw [mem_shift,oddCell_iff]
    decide +kernel
  refine ⟨(9,6), ?_⟩
  simp only [core,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ha))))

/-- Five literal neighboring-cell contacts connect all six parent copies. -/
theorem core_connected : EdgeConnected core := by
  let A := shift (cellTileOf oddParent) (11,3)
  let B := shift (cellTileOf oddParent) (-22,16)
  let C := shift (cellTileOf evenParent) 0
  let D := shift (cellTileOf evenParent) (-14,2)
  let E := shift (cellTileOf evenParent) (5,7)
  let F := shift (cellTileOf evenParent) (-9,9)
  have ho : EdgeConnected (cellTileOf oddParent) := by
    rw [parent_words.1]
    exact (StandardAll.simpleOdd_all [Digit.three]).2
  have he : EdgeConnected (cellTileOf evenParent) := by
    rw [parent_words.2]
    exact (StandardAll.simpleEven_all [Digit.three,Digit.two]).2
  have hA : EdgeConnectedIn A := connected_shift _ _ ho
  have hB : EdgeConnectedIn B := connected_shift _ _ ho
  have hC : EdgeConnectedIn C := connected_shift _ _ he
  have hD : EdgeConnectedIn D := connected_shift _ _ he
  have hE : EdgeConnectedIn E := connected_shift _ _ he
  have hF : EdgeConnectedIn F := connected_shift _ _ he
  have hCE : ((3,9) : GInt) ∈ C ∧ ((4,9) : GInt) ∈ E := by
    constructor
    · rw [mem_shift,evenCell_iff]; decide +kernel
    · rw [mem_shift,evenCell_iff]; decide +kernel
  have hCF : ((-5,9) : GInt) ∈ C ∧ ((-5,10) : GInt) ∈ F := by
    constructor
    · rw [mem_shift,evenCell_iff]; decide +kernel
    · rw [mem_shift,evenCell_iff]; decide +kernel
  have hFD : ((-11,13) : GInt) ∈ F ∧ ((-10,13) : GInt) ∈ D := by
    constructor
    · rw [mem_shift,evenCell_iff]; decide +kernel
    · rw [mem_shift,evenCell_iff]; decide +kernel
  have hCA : ((8,6) : GInt) ∈ C ∧ ((9,6) : GInt) ∈ A := by
    constructor
    · rw [mem_shift,evenCell_iff]; decide +kernel
    · rw [mem_shift,oddCell_iff]; decide +kernel
  have hDB : ((-20,15) : GInt) ∈ D ∧ ((-20,16) : GInt) ∈ B := by
    constructor
    · rw [mem_shift,evenCell_iff]; decide +kernel
    · rw [mem_shift,oddCell_iff]; decide +kernel
  have hCEconn : EdgeConnectedIn (C ∪ E) :=
    connected_union_adjacent hC hE hCE.1 hCE.2 (Or.inl rfl)
  have hCEFconn : EdgeConnectedIn ((C ∪ E) ∪ F) :=
    connected_union_adjacent hCEconn hF (Finset.mem_union_left _ hCF.1) hCF.2
      (Or.inr (Or.inr (Or.inl rfl)))
  have hCEFDconn : EdgeConnectedIn (((C ∪ E) ∪ F) ∪ D) :=
    connected_union_adjacent hCEFconn hD (Finset.mem_union_right _ hFD.1) hFD.2 (Or.inl rfl)
  have hCEFDAconn : EdgeConnectedIn ((((C ∪ E) ∪ F) ∪ D) ∪ A) :=
    connected_union_adjacent hCEFDconn hA
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hCA.1))) hCA.2 (Or.inl rfl)
  have hAll : EdgeConnectedIn (((((C ∪ E) ∪ F) ∪ D) ∪ A) ∪ B) :=
    connected_union_adjacent hCEFDAconn hB (Finset.mem_union_left _ (Finset.mem_union_right _ hDB.1)) hDB.2
      (Or.inr (Or.inr (Or.inl rfl)))
  have hEq : (((((C ∪ E) ∪ F) ∪ D) ∪ A) ∪ B) = core := by
    change (((((C ∪ E) ∪ F) ∪ D) ∪ A) ∪ B) = (((((A ∪ B) ∪ C) ∪ D) ∪ E) ∪ F)
    ac_rfl
  exact (edgeConnected_iff _).mpr (by rw [← hEq]; exact hAll)
end FLatticePaper.Tiles.Even323CoreConnectivity
