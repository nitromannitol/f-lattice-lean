import FLatticePaper.Tiles.ThreeTwoSwappedSameParentSites

/-! The two shared site rows of the first adjacent pair at the second ordinary even exit. -/
namespace FLatticePaper.Tiles.ThreeTwoEvenFirstSecondSharedSites

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue ThreeTwoEven
open ThreeTwoSwappedSameParentSites

/-- The first two actual ordinary odd-parent copies share two staggered site rows. -/
theorem first_second_shared_site_iff (k : ℕ) (x y : ℤ) :
    (((x, y) : Site) ∈ sourceSites k 0 ∧ ((x, y) : Site) ∈ sourceSites k 1) ↔
      (y = den k + 2 ∧ 1 ≤ x ∧ x ≤ den k - 1) ∨
      (y = den k + 3 ∧ den k + 2 ≤ x ∧ x ≤ 2 * den k) := by
  have hd : 4 ≤ den k := by dsimp [den, halfDen]; omega
  have ht : oddTile (oddRun k) = ladderF (den k) := by
    rw [oddRun, SiteBase.oddTile_rep_three (k + 1) (by omega)]
    congr 1
  change ((x, y) ∈ shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 0 0) ∧
      (x, y) ∈ shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 1 0)) ↔ _
  rw [Standard.mem_shift, Standard.mem_shift, p0, p1, ht]
  simp only [Prod.mk_sub_mk, sub_zero, BaseTileProps.mem_ladderF_ab _ hd]
  omega

end FLatticePaper.Tiles.ThreeTwoEvenFirstSecondSharedSites
