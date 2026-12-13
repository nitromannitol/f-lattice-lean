import FLatticePaper.Tiles.EvenActualFamilyCoreReduction
import FLatticePaper.Tiles.Even113CoreConnectivity

/-! Connectivity of actual even alternate-family entries, reduced to the doubled even parent. -/
namespace FLatticePaper.Tiles.EvenFamilyEntryConnectivity
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteInduction SurgicalAltTiles SurgicalDict

/-- The actual even-parent doubling shift used in both Q-family entries. -/
def evenDoublingShift (w : Word) : GInt :=
  (altShifts (phase w == 1) (texV2 (parentsAt w).odd) (texV1Even (parentsAt w).even)).2

/-- Both registers of a nonbase word are standard parent tiles. -/
theorem parent_registers (w : Word) (hw : ¬ IsBase w) :
    (∃ u : Word, (stateAt w).tOdd = oddTile u) ∧
      (∃ v : Word, (stateAt w).tEven = evenTile v) := by
  have ho : ∃ x ∈ w, x ≠ Digit.three := by
    by_contra hn
    apply hw
    right; left
    intro x hx
    by_contra hne
    exact hn ⟨x,hx,hne⟩
  have he : ∃ x ∈ w, x ≠ Digit.two := by
    by_contra hn
    apply hw
    right; right
    intro x hx
    by_contra hne
    exact hn ⟨x,hx,hne⟩
  obtain ⟨u,_,hu,_⟩ := regOdd_exists w ho
  obtain ⟨v,_,hv,_⟩ := regEven_exists w he
  exact ⟨⟨u,hu⟩,⟨v,hv⟩⟩

/-- The even register itself is a connected standard parent. -/
theorem even_parent_connected (w : Word) (hw : ¬ IsBase w) :
    EdgeConnected (cellTileOf (stateAt w).tEven) := by
  obtain ⟨v, hv⟩ := (parent_registers w hw).2
  rw [hv]
  exact (StandardAll.simpleEven_all v).2

/-- Translation of a vertex tile preserves connectivity of its reconstructed cells. -/
theorem shifted_cells_connected (P : Tile) (v : GInt) (h : EdgeConnected (cellTileOf P)) :
    EdgeConnected (cellTileOf (shift P v)) := by
  rw [SeamSymm.cellTileOf_shift]
  exact Even113CoreConnectivity.connected_shift _ _ h

/-- Every actual plain odd-parent entry has connected reconstructed cells. -/
theorem p_family_connected (w : Word) (hw : ¬ IsBase w) (P : Tile)
    (hP : P ∈ altEvenPFam w) : EdgeConnected (cellTileOf P) := by
  obtain ⟨u,hu⟩ := (parent_registers w hw).1
  have hc : EdgeConnected (cellTileOf (stateAt w).tOdd) := by
    rw [hu]
    exact (StandardAll.simpleOdd_all u).2
  simp only [altEvenPFam,List.mem_cons,List.not_mem_nil,or_false] at hP
  rcases hP with rfl | rfl <;> exact shifted_cells_connected _ _ hc

/-- Either actual doubled Q entry is a translate of the same reconstructed doubled parent. -/
theorem q_family_connected_of_doubled (w : Word)
    (hq : EdgeConnected (cellTileOf (doubled (stateAt w).tEven (evenDoublingShift w))))
    (P : Tile) (hP : P ∈ altEvenQFam w) : EdgeConnected (cellTileOf P) := by
  simp only [altEvenQFam,List.mem_cons,List.not_mem_nil,or_false] at hP
  rcases hP with rfl | rfl <;> exact shifted_cells_connected _ _ hq

/-- All actual family entries are connected once the actual doubled even parent is connected. -/
theorem family_connected_of_doubled (w : Word) (hw : ¬ IsBase w)
    (hq : EdgeConnected (cellTileOf (doubled (stateAt w).tEven (evenDoublingShift w))))
    (P : Tile) (hP : P ∈ altEvenPFam w ++ altEvenQFam w) : EdgeConnected (cellTileOf P) := by
  rcases List.mem_append.mp hP with hp | hqP
  · exact p_family_connected w hw P hp
  · exact q_family_connected_of_doubled w hq P hqP
end FLatticePaper.Tiles.EvenFamilyEntryConnectivity
