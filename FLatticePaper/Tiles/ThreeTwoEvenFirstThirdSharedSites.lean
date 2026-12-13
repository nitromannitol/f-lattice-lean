import FLatticePaper.Tiles.ThreeTwoEvenFirstThirdSharedCells

/-! Exact common sites of P[0] and P[2] at the second ordinary even three-run exit. -/
namespace FLatticePaper.Tiles.ThreeTwoEvenFirstThirdSharedSites

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue ThreeTwoEven

/-- The common sites of the two actual indexed copies. -/
theorem first_third_shared_site_iff (k : ℕ) (z : Site) :
    (z ∈ shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 0 0) ∧
      z ∈ shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 2 0)) ↔
    (z.2 = den k ∧ z.1 = 1) ∨
    (den k + 1 ≤ z.2 ∧ z.2 ≤ den k + 2 ∧ 1 ≤ z.1 ∧ z.1 ≤ den k + 2) ∨
    (z.2 = den k + 3 ∧ z.1 = den k + 2) := by
  have hd : 4 ≤ den k := by dsimp [den, halfDen]; omega
  have ht : oddTile (oddRun k) = ladderF (den k) := by
    rw [oddRun, SiteBase.oddTile_rep_three (k + 1) (by omega)]
    congr 1
  rcases z with ⟨x, y⟩
  rw [Standard.mem_shift, Standard.mem_shift, p0, p2, ht]
  simp only [Prod.mk_sub_mk]
  rw [BaseTileProps.mem_ladderF_ab _ hd, BaseTileProps.mem_ladderF_ab _ hd]
  omega

/-- The established common-cell anchor is also a common site. -/
theorem first_third_shared_site_witness (k : ℕ) :
    ((2, den k + 1) : Site) ∈ shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 0 0) ∧
      ((2, den k + 1) : Site) ∈ shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 2 0) := by
  apply (first_third_shared_site_iff k _).2
  have hd : 4 ≤ den k := by dsimp [den, halfDen]; omega
  right
  left
  omega

end FLatticePaper.Tiles.ThreeTwoEvenFirstThirdSharedSites
