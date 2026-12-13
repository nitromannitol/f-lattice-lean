import FLatticePaper.Tiles.ThreeOneEvenGrade
import FLatticePaper.Tiles.BaseCellIdentities
import FLatticePaper.Tiles.SameParentFirstExit

/-! Exact common cells of the two middle odd-parent copies at the first even exit. -/
namespace FLatticePaper.Tiles.ThreeOneEvenMiddleSharedCells

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue ThreeOneHorizontal

/-- The intersection of the actual indexed copies, as three coordinate/row intervals. -/
theorem middle_shared_cell_iff (k : ℕ) (z : Site) :
    (z ∈ shift (cellTileOf (oddTile (run k))) ((evenP (exitWord k)).getD 1 0) ∧
      z ∈ shift (cellTileOf (oddTile (run k))) ((evenP (exitWord k)).getD 2 0)) ↔
    (z.2 = denominator k + 3 ∧ 1 ≤ z.1 ∧ z.1 ≤ denominator k - 1) ∨
    (denominator k + 4 ≤ z.2 ∧ z.2 ≤ 2 * denominator k + 1 ∧
      denominator k + 5 ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ 2 * denominator k + 3) ∨
    (z.2 = 2 * denominator k + 2 ∧ 4 - denominator k ≤ z.1 ∧ z.1 ≤ 2) := by
  have hd : 4 ≤ denominator k := by dsimp [denominator]; omega
  have h1 : (evenP (exitWord k)).getD 1 0 =
      (1 - denominator k, denominator k + 1) := by
    simp [ThreeOneEvenGrade.first_exit_p_offsets]
  have h2 : (evenP (exitWord k)).getD 2 0 = (1, denominator k + 3) := by
    simp [ThreeOneEvenGrade.first_exit_p_offsets]
  have ht : oddTile (run k) = ladderF (denominator k) :=
    SiteBase.oddTile_rep_three (k + 1) (by omega)
  rcases z with ⟨x, y⟩
  simp only [Standard.mem_shift, h1, h2, ht,
    BaseCellIdentities.cellTileOf_ladderF _ hd, mem_ladderCells _ hd,
    Prod.mk_sub_mk, ladderInT]
  omega

end FLatticePaper.Tiles.ThreeOneEvenMiddleSharedCells
