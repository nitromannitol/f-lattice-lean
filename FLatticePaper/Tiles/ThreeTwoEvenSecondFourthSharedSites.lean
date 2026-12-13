import FLatticePaper.Tiles.ThreeTwoEvenSecondFourthSharedCells

/-! Exact common sites of P[1] and P[3] at the second ordinary even three-run exit. -/
namespace FLatticePaper.Tiles.ThreeTwoEvenSecondFourthSharedSites

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue ThreeTwoEven

/-- The common sites of the two actual indexed copies. -/
theorem second_fourth_shared_site_iff (k : ℕ) (z : Site) :
    (z ∈ shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 1 0) ∧
      z ∈ shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 3 0)) ↔
    (z.2 = 2 * den k + 1 ∧ z.1 = 2 - den k) ∨
    (2 * den k + 2 ≤ z.2 ∧ z.2 ≤ 2 * den k + 3 ∧
      2 - den k ≤ z.1 ∧ z.1 ≤ 3) ∨
    (z.2 = 2 * den k + 4 ∧ z.1 = 3) := by
  have hd : 4 ≤ den k := by dsimp [den, halfDen]; omega
  have ht : oddTile (oddRun k) = ladderF (den k) := by
    rw [oddRun, SiteBase.oddTile_rep_three (k + 1) (by omega)]
    congr 1
  rcases z with ⟨x, y⟩
  rw [Standard.mem_shift, Standard.mem_shift, p1, p3, ht]
  simp only [Prod.mk_sub_mk, sub_zero]
  rw [BaseTileProps.mem_ladderF_ab _ hd, BaseTileProps.mem_ladderF_ab _ hd]
  omega

/-- Every corner of a cell in the checked common row belongs to both site copies. -/
theorem shared_cell_corners_in_sites (k : ℕ) (c z : Site)
    (hc : c ∈ shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 1 0) ∧
      c ∈ shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 3 0))
    (hz : z ∈ cellCorners c) :
    z ∈ shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 1 0) ∧
      z ∈ shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 3 0) := by
  have hrow := (ThreeTwoEvenSecondFourthSharedCells.second_fourth_shared_cell_iff k c).1 hc
  apply (second_fourth_shared_site_iff k z).2
  rcases c with ⟨x, y⟩
  simp only [cellCorners, Finset.mem_insert, Finset.mem_singleton, gOne, gI,
    Prod.mk_add_mk, add_zero, zero_add] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> omega

end FLatticePaper.Tiles.ThreeTwoEvenSecondFourthSharedSites
