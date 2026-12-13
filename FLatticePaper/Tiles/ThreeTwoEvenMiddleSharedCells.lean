import FLatticePaper.Tiles.BaseCellIdentities
import FLatticePaper.Tiles.SameParentSecondExit

/-! Exact common cells of the middle odd-parent copies at the second even exit. -/

namespace FLatticePaper.Tiles.ThreeTwoEvenMiddleSharedCells

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue ThreeTwoEven

/-- The floor, interior, and ceiling rows of the intersection of indexed copies 1 and 2. -/
theorem middle_shared_cell_iff (k : ℕ) (z : Site) :
    (z ∈ shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 1 0) ∧
      z ∈ shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 2 0)) ↔
    (z.2 = den k + 2 ∧ 0 ≤ z.1 ∧ z.1 ≤ den k - 2) ∨
    (den k + 3 ≤ z.2 ∧ z.2 ≤ 2 * den k ∧
      den k + 3 ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ 2 * den k + 3) ∨
    (z.2 = 2 * den k + 1 ∧ 5 - den k ≤ z.1 ∧ z.1 ≤ 3) := by
  have hd : 4 ≤ den k := by dsimp [den, halfDen]; omega
  have ht : oddTile (oddRun k) = ladderF (den k) := by
    rw [oddRun, SiteBase.oddTile_rep_three (k + 1) (by omega)]
    congr 1
  rcases z with ⟨x, y⟩
  simp only [Standard.mem_shift, p1, p2, ht,
    BaseCellIdentities.cellTileOf_ladderF _ hd, mem_ladderCells _ hd,
    Prod.mk_sub_mk, sub_zero, ladderInT]
  omega

end FLatticePaper.Tiles.ThreeTwoEvenMiddleSharedCells
