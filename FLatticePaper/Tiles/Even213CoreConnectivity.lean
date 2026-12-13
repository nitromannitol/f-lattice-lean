import FLatticePaper.Tiles.Even213PlacedMembership
import FLatticePaper.Tiles.Even113CoreConnectivity
import FLatticePaper.Tiles.Even113CoreAttachment

/-! A connected backbone of actual placed standard parent cell cores. -/
namespace FLatticePaper.Tiles.Even213CoreConnectivity
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteInduction AlternateBoundaryIntersection Even213PlacedMembership
open Even113CoreConnectivity Even113CoreAttachment


/-- The actual required site set and its tight four-corner reconstruction. -/
def required : Finset GInt := evenBoundaryPiece [Digit.two,Digit.one,Digit.three]
def tight : CellTile := cellTileOf required

/-- Six actual placed standard-parent cell cores. -/
def core : CellTile :=
    shift (cellTileOf oddParent) 0 ∪ shift (cellTileOf oddParent) (17,37) ∪
    shift (cellTileOf evenParent) (6,4) ∪ shift (cellTileOf evenParent) (16,16) ∪
    shift (cellTileOf evenParent) (-1,5) ∪ shift (cellTileOf evenParent) (9,17)

/-- Four compact parent reads for a single literal cell. -/
def oddCell (c : GInt) : Bool := decide
  (InH (⟨2,3⟩ : Fraction) c ∧ InH (⟨2,3⟩ : Fraction) (c + gOne) ∧
   InH (⟨2,3⟩ : Fraction) (c + gI) ∧ InH (⟨2,3⟩ : Fraction) (c + (gOne + gI)))
def evenCell (c : GInt) : Bool := decide
  (InH (⟨7,11⟩ : Fraction) c ∧ InH (⟨7,11⟩ : Fraction) (c + gOne) ∧
   InH (⟨7,11⟩ : Fraction) (c + gI) ∧ InH (⟨7,11⟩ : Fraction) (c + (gOne + gI)))

theorem oddCell_iff (c : GInt) : c ∈ cellTileOf oddParent ↔ oddCell c = true := by
  simp only [SubCriteria.mem_cellTileOf_iff,cellCorners,Finset.insert_subset_iff,
    Finset.singleton_subset_iff,oddCell,decide_eq_true_eq,← odd_parent_iff]

theorem evenCell_iff (c : GInt) : c ∈ cellTileOf evenParent ↔ evenCell c = true := by
  simp only [SubCriteria.mem_cellTileOf_iff,cellCorners,Finset.insert_subset_iff,
    Finset.singleton_subset_iff,evenCell,decide_eq_true_eq,← even_parent_iff]

/-- Each of the six placed standard cores is contained in the actual reconstruction. -/
theorem core_subset : core ⊆ tight := by
  have hA : shift oddParent 0 ⊆ required := by
    intro z hz
    exact (required_iff z).mpr (Or.inl (by simpa using (mem_shift.mp hz)))
  have hB : shift oddParent (17,37) ⊆ required := by
    intro z hz
    exact (required_iff z).mpr (Or.inr (Or.inl (mem_shift.mp hz)))
  have hC : shift evenParent (6,4) ⊆ required := by
    intro z hz
    exact (required_iff z).mpr (Or.inr (Or.inr (Or.inl (mem_shift.mp hz))))
  have hD : shift evenParent (16,16) ⊆ required := by
    intro z hz
    exact (required_iff z).mpr (Or.inr (Or.inr (Or.inr (Or.inl (mem_shift.mp hz)))))
  have hE : shift evenParent (-1,5) ⊆ required := by
    intro z hz
    exact (required_iff z).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_shift.mp hz))))))
  have hF : shift evenParent (9,17) ⊆ required := by
    intro z hz
    exact (required_iff z).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_shift.mp hz))))))
  change core ⊆ cellTileOf required
  simp only [core,Finset.union_subset_iff]
  exact ⟨⟨⟨⟨⟨shifted_core_subset _ _ _ hA,shifted_core_subset _ _ _ hB⟩,
    shifted_core_subset _ _ _ hC⟩,shifted_core_subset _ _ _ hD⟩,
    shifted_core_subset _ _ _ hE⟩,shifted_core_subset _ _ _ hF⟩

/-- The literal six-copy core is connected via five actual neighboring-cell contacts. -/
theorem core_connected : EdgeConnected core := by
  let A := shift (cellTileOf oddParent) 0
  let B := shift (cellTileOf oddParent) (17,37)
  let C := shift (cellTileOf evenParent) (6,4)
  let D := shift (cellTileOf evenParent) (16,16)
  let E := shift (cellTileOf evenParent) (-1,5)
  let F := shift (cellTileOf evenParent) (9,17)
  have ho : EdgeConnected (cellTileOf oddParent) := by
    rw [parent_words.1]
    exact (StandardAll.simpleOdd_all [Digit.two]).2
  have he : EdgeConnected (cellTileOf evenParent) := by
    rw [parent_words.2]
    exact (StandardAll.simpleEven_all [Digit.two,Digit.one]).2
  have hA : EdgeConnectedIn A := connected_shift _ _ ho
  have hB : EdgeConnectedIn B := connected_shift _ _ ho
  have hC : EdgeConnectedIn C := connected_shift _ _ he
  have hD : EdgeConnectedIn D := connected_shift _ _ he
  have hE : EdgeConnectedIn E := connected_shift _ _ he
  have hF : EdgeConnectedIn F := connected_shift _ _ he
  have hAC : ((5,4) : GInt) ∈ A ∧ ((6,4) : GInt) ∈ C := by
    constructor
    · rw [mem_shift,oddCell_iff]; decide +kernel
    · rw [mem_shift,evenCell_iff]; decide +kernel
  have hAE : ((0,4) : GInt) ∈ A ∧ ((0,5) : GInt) ∈ E := by
    constructor
    · rw [mem_shift,oddCell_iff]; decide +kernel
    · rw [mem_shift,evenCell_iff]; decide +kernel
  have hCF : ((9,16) : GInt) ∈ C ∧ ((9,17) : GInt) ∈ F := by
    constructor
    · rw [mem_shift,evenCell_iff]; decide +kernel
    · rw [mem_shift,evenCell_iff]; decide +kernel
  have hFD : ((14,21) : GInt) ∈ F ∧ ((15,21) : GInt) ∈ D := by
    constructor
    · rw [mem_shift,evenCell_iff]; decide +kernel
    · rw [mem_shift,evenCell_iff]; decide +kernel
  have hDB : ((18,36) : GInt) ∈ D ∧ ((18,37) : GInt) ∈ B := by
    constructor
    · rw [mem_shift,evenCell_iff]; decide +kernel
    · rw [mem_shift,oddCell_iff]; decide +kernel
  have hACconn : EdgeConnectedIn (A ∪ C) :=
    connected_union_adjacent hA hC hAC.1 hAC.2 (Or.inl rfl)
  have hACEconn : EdgeConnectedIn ((A ∪ C) ∪ E) :=
    connected_union_adjacent hACconn hE (Finset.mem_union_left _ hAE.1) hAE.2
      (Or.inr (Or.inr (Or.inl rfl)))
  have hACEFconn : EdgeConnectedIn (((A ∪ C) ∪ E) ∪ F) :=
    connected_union_adjacent hACEconn hF
      (Finset.mem_union_left _ (Finset.mem_union_right _ hCF.1)) hCF.2
      (Or.inr (Or.inr (Or.inl rfl)))
  have hACEFDconn : EdgeConnectedIn ((((A ∪ C) ∪ E) ∪ F) ∪ D) :=
    connected_union_adjacent hACEFconn hD (Finset.mem_union_right _ hFD.1) hFD.2 (Or.inl rfl)
  have hAll : EdgeConnectedIn (((((A ∪ C) ∪ E) ∪ F) ∪ D) ∪ B) :=
    connected_union_adjacent hACEFDconn hB (Finset.mem_union_right _ hDB.1) hDB.2
      (Or.inr (Or.inr (Or.inl rfl)))
  have hEq : (((((A ∪ C) ∪ E) ∪ F) ∪ D) ∪ B) = core := by
    change (((((A ∪ C) ∪ E) ∪ F) ∪ D) ∪ B) = (((((A ∪ B) ∪ C) ∪ D) ∪ E) ∪ F)
    ac_rfl
  exact (edgeConnected_iff _).mpr (by rw [← hEq]; exact hAll)
end FLatticePaper.Tiles.Even213CoreConnectivity
