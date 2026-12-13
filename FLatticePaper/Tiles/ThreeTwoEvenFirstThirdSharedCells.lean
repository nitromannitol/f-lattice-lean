import FLatticePaper.Tiles.BaseCellIdentities
import FLatticePaper.Tiles.SameParentSecondExit

/-! Exact common cells of P[0] and P[2] at the second even three-run exit. -/
namespace FLatticePaper.Tiles.ThreeTwoEvenFirstThirdSharedCells

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue ThreeTwoEven

/-- The common cells of the actual first and third copies form one integer row. -/
theorem first_third_shared_cell_iff (k : ℕ) (z : Site) :
    (z ∈ shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 0 0) ∧
      z ∈ shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 2 0)) ↔
    z.2 = den k + 1 ∧ 1 ≤ z.1 ∧ z.1 ≤ den k + 1 := by
  have hd : 4 ≤ den k := by dsimp [den, halfDen]; omega
  have ht : oddTile (oddRun k) = ladderF (den k) := by
    rw [oddRun, SiteBase.oddTile_rep_three (k + 1) (by omega)]
    congr 1
  rcases z with ⟨x, y⟩
  simp only [Standard.mem_shift, p0, p2, ht,
    BaseCellIdentities.cellTileOf_ladderF _ hd, mem_ladderCells _ hd,
    Prod.mk_sub_mk, ladderInT]
  omega

end FLatticePaper.Tiles.ThreeTwoEvenFirstThirdSharedCells
