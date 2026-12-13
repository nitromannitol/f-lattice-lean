import FLatticePaper.Tiles.ThreeTwoEvenFirstThirdSharedCells

/-! Translate the first/third shared cell row to the second/fourth actual copies. -/
namespace FLatticePaper.Tiles.ThreeTwoEvenSecondFourthSharedCells

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue ThreeTwoEven

/-- The common displacement of the two actual parent copies. -/
def displacement (k : ℕ) : Site := (1 - den k, den k + 1)

/-- Both indexed target placements are the corresponding source placement plus the displacement. -/
theorem displacement_offsets (k : ℕ) :
    (evenP (exitWord k)).getD 1 0 = (evenP (exitWord k)).getD 0 0 + displacement k ∧
    (evenP (exitWord k)).getD 3 0 = (evenP (exitWord k)).getD 2 0 + displacement k := by
  constructor
  · rw [p1, p0]
    simp only [displacement, Prod.mk_add_mk, Prod.mk.injEq]
    omega
  · rw [p3, p2]
    simp only [displacement, Prod.mk_add_mk, Prod.mk.injEq]
    omega

/-- The exact common cell row of the second and fourth actual copies. -/
theorem second_fourth_shared_cell_iff (k : ℕ) (z : Site) :
    (z ∈ shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 1 0) ∧
      z ∈ shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 3 0)) ↔
    z.2 = 2 * den k + 2 ∧ 2 - den k ≤ z.1 ∧ z.1 ≤ 2 := by
  have h1 : shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 1 0) =
      shift (shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 0 0))
        (displacement k) := by
    rw [shift_shift, ← (displacement_offsets k).1]
  have h3 : shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 3 0) =
      shift (shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 2 0))
        (displacement k) := by
    rw [shift_shift, ← (displacement_offsets k).2]
  rw [h1, h3]
  rw [show z ∈ shift (shift (cellTileOf (oddTile (oddRun k)))
        ((evenP (exitWord k)).getD 0 0)) (displacement k) ↔
      z - displacement k ∈ shift (cellTileOf (oddTile (oddRun k)))
        ((evenP (exitWord k)).getD 0 0) from Standard.mem_shift,
    show z ∈ shift (shift (cellTileOf (oddTile (oddRun k)))
        ((evenP (exitWord k)).getD 2 0)) (displacement k) ↔
      z - displacement k ∈ shift (cellTileOf (oddTile (oddRun k)))
        ((evenP (exitWord k)).getD 2 0) from Standard.mem_shift,
    ThreeTwoEvenFirstThirdSharedCells.first_third_shared_cell_iff]
  rcases z with ⟨x, y⟩
  simp only [displacement, Prod.mk_sub_mk]
  omega

end FLatticePaper.Tiles.ThreeTwoEvenSecondFourthSharedCells
