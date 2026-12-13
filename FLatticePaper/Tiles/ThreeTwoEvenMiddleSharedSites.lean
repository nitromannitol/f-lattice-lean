import FLatticePaper.Tiles.ThreeTwoEvenMiddleSharedCells

/-! Exact common sites of P[1] and P[2] at the second ordinary even three-run exit. -/
namespace FLatticePaper.Tiles.ThreeTwoEvenMiddleSharedSites

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue ThreeTwoEven

/-- The common sites of the two actual indexed middle copies. -/
theorem middle_shared_site_iff (k : ℕ) (z : Site) :
    (z ∈ shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 1 0) ∧
      z ∈ shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 2 0)) ↔
    (z.2 = den k + 2 ∧ 0 ≤ z.1 ∧ z.1 ≤ den k - 1) ∨
    (den k + 3 ≤ z.2 ∧ z.2 ≤ 2 * den k + 1 ∧
      den k + 3 ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ 2 * den k + 5) ∨
    (z.2 = 2 * den k + 2 ∧ 5 - den k ≤ z.1 ∧ z.1 ≤ 4) := by
  have hd : 4 ≤ den k := by dsimp [den, halfDen]; omega
  have ht : oddTile (oddRun k) = ladderF (den k) := by
    rw [oddRun, SiteBase.oddTile_rep_three (k + 1) (by omega)]
    congr 1
  rcases z with ⟨x, y⟩
  rw [Standard.mem_shift, Standard.mem_shift, p1, p2, ht]
  simp only [Prod.mk_sub_mk, sub_zero]
  rw [BaseTileProps.mem_ladderF_ab _ hd, BaseTileProps.mem_ladderF_ab _ hd]
  omega

/-- Every corner of a cell in the checked middle intersection is a common site. -/
theorem shared_cell_corners_in_sites (k : ℕ) (c z : Site)
    (hc : c ∈ shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 1 0) ∧
      c ∈ shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 2 0))
    (hz : z ∈ cellCorners c) :
    z ∈ shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 1 0) ∧
      z ∈ shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 2 0) := by
  have hd : 4 ≤ den k := by dsimp [den, halfDen]; omega
  have hrow := (ThreeTwoEvenMiddleSharedCells.middle_shared_cell_iff k c).1 hc
  apply (middle_shared_site_iff k z).2
  rcases c with ⟨x, y⟩
  simp only [cellCorners, Finset.mem_insert, Finset.mem_singleton, gOne, gI,
    Prod.mk_add_mk, add_zero, zero_add] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> omega

/-- A literal common site of the middle pair. -/
theorem middle_shared_site_witness (k : ℕ) :
    ((1, den k + 2) : Site) ∈ shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 1 0) ∧
      ((1, den k + 2) : Site) ∈ shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 2 0) := by
  apply (middle_shared_site_iff k _).2
  have hd : 4 ≤ den k := by dsimp [den, halfDen]; omega
  left
  omega

end FLatticePaper.Tiles.ThreeTwoEvenMiddleSharedSites
