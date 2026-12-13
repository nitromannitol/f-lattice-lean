import FLatticePaper.Tiles.Even223PlacedMembership
import FLatticePaper.Tiles.Even113CoreConnectivity
import FLatticePaper.Tiles.Even113CoreAttachment

/-! Connected standard-parent cell core for the actual even [two,two,three] piece. -/
namespace FLatticePaper.Tiles.Even223CoreConnectivity
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteInduction AlternateBoundaryIntersection Even223PlacedMembership
open Even113CoreConnectivity Even113CoreAttachment

def required : Finset GInt := evenBoundaryPiece [Digit.two,Digit.two,Digit.three]
def tight : CellTile := cellTileOf required

def core : CellTile :=
    shift (cellTileOf oddParent) (7,5) ∪ shift (cellTileOf oddParent) (-10,12) ∪
    shift (cellTileOf evenParent) 0 ∪ shift (cellTileOf evenParent) (-8,0) ∪
    shift (cellTileOf evenParent) (5,9) ∪ shift (cellTileOf evenParent) (-3,9)

/-- Four compact parent reads for one cell. -/
def oddCell (c : GInt) : Bool := decide
  (InH (⟨2,3⟩ : Fraction) c ∧ InH (⟨2,3⟩ : Fraction) (c + gOne) ∧
   InH (⟨2,3⟩ : Fraction) (c + gI) ∧ InH (⟨2,3⟩ : Fraction) (c + (gOne + gI)))
def evenCell (c : GInt) : Bool := decide
  (InH (⟨5,7⟩ : Fraction) c ∧ InH (⟨5,7⟩ : Fraction) (c + gOne) ∧
   InH (⟨5,7⟩ : Fraction) (c + gI) ∧ InH (⟨5,7⟩ : Fraction) (c + (gOne + gI)))

theorem oddCell_iff (c : GInt) : c ∈ cellTileOf oddParent ↔ oddCell c = true := by
  simp only [SubCriteria.mem_cellTileOf_iff,cellCorners,Finset.insert_subset_iff,
    Finset.singleton_subset_iff,oddCell,decide_eq_true_eq,← odd_parent_iff]

theorem evenCell_iff (c : GInt) : c ∈ cellTileOf evenParent ↔ evenCell c = true := by
  simp only [SubCriteria.mem_cellTileOf_iff,cellCorners,Finset.insert_subset_iff,
    Finset.singleton_subset_iff,evenCell,decide_eq_true_eq,← even_parent_iff]

/-- Each of the six actual placed cores lies in the tight reconstruction. -/
theorem core_subset : core ⊆ tight := by
  have hA : shift oddParent (7,5) ⊆ required := by
    intro z hz
    exact (required_iff z).mpr (Or.inl (mem_shift.mp hz))
  have hB : shift oddParent (-10,12) ⊆ required := by
    intro z hz
    exact (required_iff z).mpr (Or.inr (Or.inl (mem_shift.mp hz)))
  have hC : shift evenParent 0 ⊆ required := by
    intro z hz
    exact (required_iff z).mpr (Or.inr (Or.inr (Or.inl (by simpa using (mem_shift.mp hz)))))
  have hD : shift evenParent (-8,0) ⊆ required := by
    intro z hz
    exact (required_iff z).mpr (Or.inr (Or.inr (Or.inr (Or.inl (mem_shift.mp hz)))))
  have hE : shift evenParent (5,9) ⊆ required := by
    intro z hz
    exact (required_iff z).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_shift.mp hz))))))
  have hF : shift evenParent (-3,9) ⊆ required := by
    intro z hz
    exact (required_iff z).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_shift.mp hz))))))
  change core ⊆ cellTileOf required
  simp only [core,Finset.union_subset_iff]
  exact ⟨⟨⟨⟨⟨shifted_core_subset _ _ _ hA,shifted_core_subset _ _ _ hB⟩,
    shifted_core_subset _ _ _ hC⟩,shifted_core_subset _ _ _ hD⟩,
    shifted_core_subset _ _ _ hE⟩,shifted_core_subset _ _ _ hF⟩

/-- Five literal neighboring-cell pairs connect all six parent cores. -/
theorem core_connected : EdgeConnected core := by
  let A := shift (cellTileOf oddParent) (7,5)
  let B := shift (cellTileOf oddParent) (-10,12)
  let C := shift (cellTileOf evenParent) 0
  let D := shift (cellTileOf evenParent) (-8,0)
  let E := shift (cellTileOf evenParent) (5,9)
  let F := shift (cellTileOf evenParent) (-3,9)
  have ho : EdgeConnected (cellTileOf oddParent) := by
    rw [parent_words.1]
    exact (StandardAll.simpleOdd_all [Digit.two]).2
  have he : EdgeConnected (cellTileOf evenParent) := by
    rw [parent_words.2]
    exact (StandardAll.simpleEven_all [Digit.two,Digit.two]).2
  have hA : EdgeConnectedIn A := connected_shift _ _ ho
  have hB : EdgeConnectedIn B := connected_shift _ _ ho
  have hC : EdgeConnectedIn C := connected_shift _ _ he
  have hD : EdgeConnectedIn D := connected_shift _ _ he
  have hE : EdgeConnectedIn E := connected_shift _ _ he
  have hF : EdgeConnectedIn F := connected_shift _ _ he
  have hCE : ((5,8) : GInt) ∈ C ∧ ((5,9) : GInt) ∈ E := by
    constructor
    · rw [mem_shift,evenCell_iff]; decide +kernel
    · rw [mem_shift,evenCell_iff]; decide +kernel
  have hCF : ((-1,9) : GInt) ∈ C ∧ ((-2,9) : GInt) ∈ F := by
    constructor
    · rw [mem_shift,evenCell_iff]; decide +kernel
    · rw [mem_shift,evenCell_iff]; decide +kernel
  have hFD : ((-3,9) : GInt) ∈ F ∧ ((-3,8) : GInt) ∈ D := by
    constructor
    · rw [mem_shift,evenCell_iff]; decide +kernel
    · rw [mem_shift,evenCell_iff]; decide +kernel
  have hCA : ((6,5) : GInt) ∈ C ∧ ((7,5) : GInt) ∈ A := by
    constructor
    · rw [mem_shift,evenCell_iff]; decide +kernel
    · rw [mem_shift,oddCell_iff]; decide +kernel
  have hDB : ((-9,11) : GInt) ∈ D ∧ ((-9,12) : GInt) ∈ B := by
    constructor
    · rw [mem_shift,evenCell_iff]; decide +kernel
    · rw [mem_shift,oddCell_iff]; decide +kernel
  have hCEconn : EdgeConnectedIn (C ∪ E) :=
    connected_union_adjacent hC hE hCE.1 hCE.2 (Or.inr (Or.inr (Or.inl rfl)))
  have hCEFconn : EdgeConnectedIn ((C ∪ E) ∪ F) :=
    connected_union_adjacent hCEconn hF (Finset.mem_union_left _ hCF.1) hCF.2 (Or.inr (Or.inl rfl))
  have hCEFDconn : EdgeConnectedIn (((C ∪ E) ∪ F) ∪ D) :=
    connected_union_adjacent hCEFconn hD (Finset.mem_union_right _ hFD.1) hFD.2
      (Or.inr (Or.inr (Or.inr rfl)))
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
end FLatticePaper.Tiles.Even223CoreConnectivity
