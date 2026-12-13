import FLatticePaper.Tiles.ThreeTwoEven

/-! # Common cells outside the doubled pairs at the even second three-run exit -/

namespace FLatticePaper.Tiles.SameParentSecondExit

open FLatticePaper.Farey FLatticePaper.Construction
open Standard StandardClause ChildGlue ThreeTwoEven

private theorem ladder_cell (d x y : ℤ) (hd : 4 ≤ d)
    (hx : 2 - d ≤ x) (hx' : x + 1 ≤ 2 * d) (hy : 0 ≤ y) (hy' : y ≤ d)
    (hlo : 1 ≤ x + y) (hhi : x + y + 2 ≤ 2 * d + 3)
    (hbottom : y = 0 → x + 1 < d) : (x, y) ∈ cellTileOf (ladderF d) := by
  refine Finset.mem_filter.mpr ⟨(BaseTileProps.mem_ladderF_ab d hd _ _).mpr (by omega), ?_⟩
  intro z hz
  simp only [cellCorners, gOne, gI, Prod.mk_add_mk, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl
  all_goals apply (BaseTileProps.mem_ladderF_ab d hd _ _).mpr; omega

private theorem parent_tile (k : ℕ) : oddTile (oddRun k) = ladderF (den k) := by
  rw [oddRun, SiteBase.oddTile_rep_three (k + 1) (by omega)]
  congr 1

private abbrev parentCopy (k i : ℕ) : CellTile :=
  shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD i 0)

/-- The first and third odd-parent copies have the indicated cell in common. -/
theorem first_third (k : ℕ) :
    (2, den k + 1) ∈ parentCopy k 0 ∧ (2, den k + 1) ∈ parentCopy k 2 := by
  have hd : 4 ≤ den k := by dsimp [den, halfDen]; omega
  simp only [parentCopy, Standard.mem_shift, parent_tile, p0, p2, Prod.mk_sub_mk]
  have h0 : 2 - (den k - 1) = 3 - den k := by omega
  have h1 : den k + 1 - 1 = den k := by omega
  have h2 : 2 - (2 - den k) = den k := by omega
  have h3 : den k + 1 - den k = 1 := by omega
  rw [h0, h1, h2, h3]
  exact ⟨ladder_cell _ _ _ hd (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega),
    ladder_cell _ _ _ hd (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)⟩

/-- The middle two odd-parent copies have the indicated cell in common. -/
theorem middle (k : ℕ) :
    (1, den k + 2) ∈ parentCopy k 1 ∧ (1, den k + 2) ∈ parentCopy k 2 := by
  have hd : 4 ≤ den k := by dsimp [den, halfDen]; omega
  simp only [parentCopy, Standard.mem_shift, parent_tile, p1, p2, Prod.mk_sub_mk, sub_zero, sub_self]
  have h1 : 1 - (2 - den k) = den k - 1 := by omega
  have h2 : den k + 2 - den k = 2 := by omega
  rw [h1, h2]
  exact ⟨ladder_cell _ _ _ hd (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega),
    ladder_cell _ _ _ hd (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)⟩

/-- The second and fourth odd-parent copies have the translated first-third contact. -/
theorem second_fourth (k : ℕ) :
    (3 - den k, 2 * den k + 2) ∈ parentCopy k 1 ∧
      (3 - den k, 2 * den k + 2) ∈ parentCopy k 3 := by
  have h := first_third k
  simp only [parentCopy, Standard.mem_shift, p0, p1, p2, p3, Prod.mk_sub_mk, sub_zero] at h ⊢
  have h0 : 3 - den k = 2 - (den k - 1) := by omega
  have h1 : 2 * den k + 2 - (den k + 2) = den k + 1 - 1 := by omega
  have h2 : 3 - den k - (3 - 2 * den k) = 2 - (2 - den k) := by omega
  have h3 : 2 * den k + 2 - (2 * den k + 1) = den k + 1 - den k := by omega
  rw [h2, h3, h1, h0]
  exact h

end FLatticePaper.Tiles.SameParentSecondExit
