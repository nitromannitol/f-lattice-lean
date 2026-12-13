import FLatticePaper.Tiles.Even123CoreReader
import FLatticePaper.Tiles.Even113CoreConnectivity
import FLatticePaper.Tiles.Even113CoreAttachment

/-! A connected backbone of actual placed standard parent cell cores. -/
namespace FLatticePaper.Tiles.Even123CoreConnectivity
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause Even123TightCoverage Even123ArithmeticReader Even123CoreReader
open Even113CoreConnectivity Even113CoreAttachment

/-- Each of the six placed standard cores is contained in the actual reconstruction. -/
theorem core_subset : core ⊆ tight := by
  have hA : shift oddParent 0 ⊆ required := by
    intro z hz
    exact (required_iff z).mpr (Or.inl (by simpa using (mem_shift.mp hz)))
  have hB : shift oddParent (15,35) ⊆ required := by
    intro z hz
    exact (required_iff z).mpr (Or.inr (Or.inl (mem_shift.mp hz)))
  have hC : shift evenParent (10,4) ⊆ required := by
    intro z hz
    exact (required_iff z).mpr (Or.inr (Or.inr (Or.inl (mem_shift.mp hz))))
  have hD : shift evenParent (20,16) ⊆ required := by
    intro z hz
    exact (required_iff z).mpr (Or.inr (Or.inr (Or.inr (Or.inl (mem_shift.mp hz)))))
  have hE : shift evenParent (-3,7) ⊆ required := by
    intro z hz
    exact (required_iff z).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_shift.mp hz))))))
  have hF : shift evenParent (7,19) ⊆ required := by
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
  let B := shift (cellTileOf oddParent) (15,35)
  let C := shift (cellTileOf evenParent) (10,4)
  let D := shift (cellTileOf evenParent) (20,16)
  let E := shift (cellTileOf evenParent) (-3,7)
  let F := shift (cellTileOf evenParent) (7,19)
  have ho : EdgeConnected (cellTileOf oddParent) := by
    rw [parent_words.1]
    exact (StandardAll.simpleOdd_all [Digit.one]).2
  have he : EdgeConnected (cellTileOf evenParent) := by
    rw [parent_words.2]
    exact (StandardAll.simpleEven_all [Digit.one,Digit.two]).2
  have hA : EdgeConnectedIn A := connected_shift _ _ ho
  have hB : EdgeConnectedIn B := connected_shift _ _ ho
  have hC : EdgeConnectedIn C := connected_shift _ _ he
  have hD : EdgeConnectedIn D := connected_shift _ _ he
  have hE : EdgeConnectedIn E := connected_shift _ _ he
  have hF : EdgeConnectedIn F := connected_shift _ _ he
  have hAC : ((7,9) : GInt) ∈ A ∧ ((8,9) : GInt) ∈ C := by
    constructor
    · rw [mem_shift,oddCell_iff]; decide +kernel
    · rw [mem_shift,evenCell_iff]; decide +kernel
  have hAE : ((-2,6) : GInt) ∈ A ∧ ((-2,7) : GInt) ∈ E := by
    constructor
    · rw [mem_shift,oddCell_iff]; decide +kernel
    · rw [mem_shift,evenCell_iff]; decide +kernel
  have hCF : ((6,19) : GInt) ∈ C ∧ ((7,19) : GInt) ∈ F := by
    constructor
    · rw [mem_shift,evenCell_iff]; decide +kernel
    · rw [mem_shift,evenCell_iff]; decide +kernel
  have hFD : ((12,32) : GInt) ∈ F ∧ ((13,32) : GInt) ∈ D := by
    constructor
    · rw [mem_shift,evenCell_iff]; decide +kernel
    · rw [mem_shift,evenCell_iff]; decide +kernel
  have hDB : ((16,34) : GInt) ∈ D ∧ ((16,35) : GInt) ∈ B := by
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
      (Finset.mem_union_left _ (Finset.mem_union_right _ hCF.1)) hCF.2 (Or.inl rfl)
  have hACEFDconn : EdgeConnectedIn ((((A ∪ C) ∪ E) ∪ F) ∪ D) :=
    connected_union_adjacent hACEFconn hD (Finset.mem_union_right _ hFD.1) hFD.2 (Or.inl rfl)
  have hAll : EdgeConnectedIn (((((A ∪ C) ∪ E) ∪ F) ∪ D) ∪ B) :=
    connected_union_adjacent hACEFDconn hB (Finset.mem_union_right _ hDB.1) hDB.2
      (Or.inr (Or.inr (Or.inl rfl)))
  have hEq : (((((A ∪ C) ∪ E) ∪ F) ∪ D) ∪ B) = core := by
    change (((((A ∪ C) ∪ E) ∪ F) ∪ D) ∪ B) = (((((A ∪ B) ∪ C) ∪ D) ∪ E) ∪ F)
    ac_rfl
  exact (edgeConnected_iff _).mpr (by rw [← hEq]; exact hAll)
end FLatticePaper.Tiles.Even123CoreConnectivity
