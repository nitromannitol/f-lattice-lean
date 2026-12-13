import FLatticePaper.Tiles.BaseCellIdentities
import FLatticePaper.Tiles.ThreeTwoEven

/-! The two actual even-parent copies at the second ordinary even three-run exit. -/
namespace FLatticePaper.Tiles.ThreeTwoEvenQPairDisjoint

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue ThreeTwoEven

/-- The indexed even-parent copies have disjoint site sets. -/
theorem q_sites_disjoint (k : ℕ) :
    Disjoint
      (shift (evenTile (evenRun k)) ((evenQ (exitWord k)).getD 0 0))
      (shift (evenTile (evenRun k)) ((evenQ (exitWord k)).getD 1 0)) := by
  have hd : 3 ≤ den k - 1 := by dsimp [den, halfDen]; omega
  have ht : evenTile (evenRun k) = stairF (den k - 1) := by
    rw [evenRun, SiteBase.evenTile_rep_three]
    congr 1
    simp [den, halfDen]
    ring
  apply Finset.disjoint_left.mpr
  rintro ⟨x, y⟩ h0 h1
  rw [Standard.mem_shift, q0, sub_zero, ht, BaseTileProps.mem_stairF_ab _ hd] at h0
  rw [Standard.mem_shift, q1, ht, Prod.mk_sub_mk, BaseTileProps.mem_stairF_ab _ hd] at h1
  omega

/-- The same two placements have disjoint cell sets. -/
theorem q_cells_disjoint (k : ℕ) :
    Disjoint
      (shift (cellTileOf (evenTile (evenRun k))) ((evenQ (exitWord k)).getD 0 0))
      (shift (cellTileOf (evenTile (evenRun k))) ((evenQ (exitWord k)).getD 1 0)) := by
  apply Finset.disjoint_left.mpr
  intro z h0 h1
  have site_of_cell {a : Site}
      (h : z ∈ shift (cellTileOf (evenTile (evenRun k))) a) :
      z ∈ shift (evenTile (evenRun k)) a := by
    rw [Standard.mem_shift] at h ⊢
    exact ((BaseCellIdentities.mem_cellTileOf _ _).1 h).1
  exact Finset.disjoint_left.mp (q_sites_disjoint k) (site_of_cell h0) (site_of_cell h1)

end FLatticePaper.Tiles.ThreeTwoEvenQPairDisjoint
