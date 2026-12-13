import FLatticePaper.Tiles.ThreeTwoEvenFirstSecondDisjointCells

/-! Translate the first/second cell disjointness to the third/fourth copies. -/
namespace FLatticePaper.Tiles.ThreeTwoEvenThirdFourthDisjointCells

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue ThreeTwoEven

/-- Common displacement from P[0]/P[1] to P[2]/P[3]. -/
def displacement (k : ℕ) : Site := (3 - 2 * den k, den k - 1)

/-- Both actual indexed placements use the same displacement. -/
theorem displacement_offsets (k : ℕ) :
    (evenP (exitWord k)).getD 2 0 = (evenP (exitWord k)).getD 0 0 + displacement k ∧
    (evenP (exitWord k)).getD 3 0 = (evenP (exitWord k)).getD 1 0 + displacement k := by
  constructor
  · rw [p2, p0]
    simp only [displacement, Prod.mk_add_mk, Prod.mk.injEq]
    omega
  · rw [p3, p1]
    simp only [displacement, Prod.mk_add_mk, Prod.mk.injEq]
    omega

/-- The actual third and fourth indexed odd-parent cell copies are disjoint. -/
theorem third_fourth_disjoint (k : ℕ) :
    Disjoint
      (shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 2 0))
      (shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 3 0)) := by
  have h2 : shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 2 0) =
      shift (shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 0 0))
        (displacement k) := by
    rw [shift_shift, ← (displacement_offsets k).1]
  have h3 : shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 3 0) =
      shift (shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 1 0))
        (displacement k) := by
    rw [shift_shift, ← (displacement_offsets k).2]
  apply Finset.disjoint_left.mpr
  intro z hz2 hz3
  rw [h2] at hz2
  rw [h3] at hz3
  have outer2 : z ∈ shift (shift (cellTileOf (oddTile (oddRun k)))
        ((evenP (exitWord k)).getD 0 0)) (displacement k) ↔
      z - displacement k ∈ shift (cellTileOf (oddTile (oddRun k)))
        ((evenP (exitWord k)).getD 0 0) := Standard.mem_shift
  have outer3 : z ∈ shift (shift (cellTileOf (oddTile (oddRun k)))
        ((evenP (exitWord k)).getD 1 0)) (displacement k) ↔
      z - displacement k ∈ shift (cellTileOf (oddTile (oddRun k)))
        ((evenP (exitWord k)).getD 1 0) := Standard.mem_shift
  exact Finset.disjoint_left.mp
    (ThreeTwoEvenFirstSecondDisjointCells.first_second_disjoint k) (outer2.mp hz2) (outer3.mp hz3)

end FLatticePaper.Tiles.ThreeTwoEvenThirdFourthDisjointCells
