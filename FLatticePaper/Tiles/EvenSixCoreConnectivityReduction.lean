import FLatticePaper.Tiles.EvenSixStandardCore

/-! Conditional connectivity of the six actual standard-parent cell copies. -/
namespace FLatticePaper.Tiles.EvenSixCoreConnectivityReduction
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SurgicalDict EvenFamilyEntryConnectivity EvenSixStandardCore

/-- A shared cell or a directed edge-adjacent pair. -/
def Join (S T : CellTile) : Prop :=
  ∃ a ∈ S, ∃ b ∈ T, a = b ∨ CellAdj a b

theorem join_symm {S T : CellTile} (h : Join S T) : Join T S := by
  obtain ⟨a,ha,b,hb,he⟩ := h
  refine ⟨b,hb,a,ha,?_⟩
  rcases he with he | he
  · exact Or.inl he.symm
  · exact Or.inr (cellAdj_symm he)

theorem join_left_mono {S T U : CellTile} (hsub : S ⊆ T) (h : Join S U) : Join T U := by
  obtain ⟨a,ha,b,hb,he⟩ := h
  exact ⟨a,hsub ha,b,hb,he⟩

theorem connected_union_of_join {S T : CellTile} (hS : EdgeConnectedIn S)
    (hT : EdgeConnectedIn T) (h : Join S T) : EdgeConnectedIn (S ∪ T) := by
  obtain ⟨a,ha,b,hb,he⟩ := h
  rcases he with rfl | he
  · exact edgeConnectedIn_union hS hT ha hb
  · exact Even113CoreConnectivity.connected_union_adjacent hS hT ha hb he

def copyA (w : Word) : CellTile := shift (cellTileOf (stateAt w).tOdd) (copyOffset w .p1Plus)
def copyB (w : Word) : CellTile := shift (cellTileOf (stateAt w).tOdd) (copyOffset w .p1Minus)
def copyC (w : Word) : CellTile := shift (cellTileOf (stateAt w).tEven) (copyOffset w .dsQ1Plus)
def copyD (w : Word) : CellTile := shift (cellTileOf (stateAt w).tEven) (evenDoublingShift w + copyOffset w .dsQ1Plus)
def copyE (w : Word) : CellTile := shift (cellTileOf (stateAt w).tEven) (copyOffset w .dsQ1Minus)
def copyF (w : Word) : CellTile := shift (cellTileOf (stateAt w).tEven) (evenDoublingShift w + copyOffset w .dsQ1Minus)

/-- Five explicit joins connect the exact six standard-parent copies. -/
theorem sixCore_connected_of_joins (w : Word) (hw : ¬ IsBase w)
    (hAC : Join (copyA w) (copyC w)) (hCF : Join (copyC w) (copyF w))
    (hFD : Join (copyF w) (copyD w)) (hDB : Join (copyD w) (copyB w))
    (hE : Join (copyE w) (copyC w) ∨ Join (copyE w) (copyA w)) :
    EdgeConnected (sixCore w) := by
  obtain ⟨u,hu⟩ := (parent_registers w hw).1
  have ho : EdgeConnected (cellTileOf (stateAt w).tOdd) := by
    rw [hu]
    exact (StandardAll.simpleOdd_all u).2
  have he := even_parent_connected w hw
  have hA : EdgeConnectedIn (copyA w) := Even113CoreConnectivity.connected_shift _ _ ho
  have hB : EdgeConnectedIn (copyB w) := Even113CoreConnectivity.connected_shift _ _ ho
  have hC : EdgeConnectedIn (copyC w) := Even113CoreConnectivity.connected_shift _ _ he
  have hD : EdgeConnectedIn (copyD w) := Even113CoreConnectivity.connected_shift _ _ he
  have hEc : EdgeConnectedIn (copyE w) := Even113CoreConnectivity.connected_shift _ _ he
  have hF : EdgeConnectedIn (copyF w) := Even113CoreConnectivity.connected_shift _ _ he
  have hACc : EdgeConnectedIn (copyA w ∪ copyC w) := connected_union_of_join hA hC hAC
  have hACF : EdgeConnectedIn ((copyA w ∪ copyC w) ∪ copyF w) :=
    connected_union_of_join hACc hF (join_left_mono Finset.subset_union_right hCF)
  have hACFD : EdgeConnectedIn (((copyA w ∪ copyC w) ∪ copyF w) ∪ copyD w) :=
    connected_union_of_join hACF hD (join_left_mono Finset.subset_union_right hFD)
  have hACFDB : EdgeConnectedIn ((((copyA w ∪ copyC w) ∪ copyF w) ∪ copyD w) ∪ copyB w) :=
    connected_union_of_join hACFD hB (join_left_mono Finset.subset_union_right hDB)
  have hEjoin : Join ((((copyA w ∪ copyC w) ∪ copyF w) ∪ copyD w) ∪ copyB w) (copyE w) := by
    rcases hE with h | h
    · apply join_left_mono ?_ (join_symm h)
      intro x hx
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
    · apply join_left_mono ?_ (join_symm h)
      intro x hx
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
  have hall := connected_union_of_join hACFDB hEc hEjoin
  have heq : ((((copyA w ∪ copyC w) ∪ copyF w) ∪ copyD w) ∪ copyB w) ∪ copyE w = sixCore w := by
    unfold sixCore copyA copyB copyC copyD copyE copyF
    ac_rfl
  exact (edgeConnected_iff _).mpr (by rw [← heq]; exact hall)
end FLatticePaper.Tiles.EvenSixCoreConnectivityReduction
