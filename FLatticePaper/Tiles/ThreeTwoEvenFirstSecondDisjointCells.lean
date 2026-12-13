import FLatticePaper.Tiles.BaseCellIdentities
import FLatticePaper.Tiles.SameParentSecondExit

/-! Disjointness of P[0] and P[1] at the second ordinary even three-run exit. -/
namespace FLatticePaper.Tiles.ThreeTwoEvenFirstSecondDisjointCells

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue ThreeTwoEven

/-- The actual first and second indexed odd-parent cell copies are disjoint. -/
theorem first_second_disjoint (k : ℕ) :
    Disjoint
      (shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 0 0))
      (shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 1 0)) := by
  have hd : 4 ≤ den k := by dsimp [den, halfDen]; omega
  have ht : oddTile (oddRun k) = ladderF (den k) := by
    rw [oddRun, SiteBase.oddTile_rep_three (k + 1) (by omega)]
    congr 1
  apply Finset.disjoint_left.mpr
  intro z h0 h1
  rcases z with ⟨x, y⟩
  rw [Standard.mem_shift, p0, ht, BaseCellIdentities.cellTileOf_ladderF _ hd,
    mem_ladderCells _ hd] at h0
  rw [Standard.mem_shift, p1, ht, BaseCellIdentities.cellTileOf_ladderF _ hd,
    mem_ladderCells _ hd] at h1
  simp only [Prod.mk_sub_mk, ladderInT] at h0 h1
  omega

end FLatticePaper.Tiles.ThreeTwoEvenFirstSecondDisjointCells
