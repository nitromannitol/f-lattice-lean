import FLatticePaper.Tiles.ThreeOneHorizontal

/-! # A shared cell of the nondoubled even-child copies at the first three-run exit -/

namespace FLatticePaper.Tiles.SameParentFirstExit

open FLatticePaper.Farey FLatticePaper.Construction
open Standard StandardClause MixedPieces ChildGlue ThreeOneHorizontal

private theorem odd_offsets (k : ℕ) :
    (evenP (exitWord k)).getD 1 0 = (1 - denominator k, denominator k + 1) ∧
    (evenP (exitWord k)).getD 2 0 = (1, denominator k + 3) := by
  have hph : phase (exitWord k) = 1 := by simp [phase, exitWord, run, List.count_replicate]
  have hp : (parentsAt (exitWord k)).odd = ⟨1, denominator k⟩ := by
    dsimp [exitWord, run, denominator]
    rw [parentsAt_append_singleton]
    exact BaseTileProps.cur_odd_three (k + 1)
  have hq : (parentsAt (exitWord k)).even = ⟨1, denominator k + 1⟩ := by
    dsimp [exitWord, run, denominator]
    rw [parentsAt_append_singleton]
    change (parentsAt (List.replicate (k + 1) Digit.three)).current .even = _
    rw [BaseTileProps.cur_even_three]
    congr 1
  simp [evenP, pOffsetsEven, hph, hp, hq, texV1Even, texV2, Prod.ext_iff]
  omega

private theorem ladder_cell_left (d : ℤ) (hd : 4 ≤ d) :
    (1, 0) ∈ cellTileOf (ladderF d) := by
  refine Finset.mem_filter.mpr ⟨(BaseTileProps.mem_ladderF_ab d hd _ _).mpr (by omega), ?_⟩
  intro z hz
  simp only [cellCorners, gOne, gI, Prod.mk_add_mk, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl
  all_goals apply (BaseTileProps.mem_ladderF_ab d hd _ _).mpr; omega

private theorem ladder_cell_right (d : ℤ) (hd : 4 ≤ d) :
    (d + 1, 2) ∈ cellTileOf (ladderF d) := by
  refine Finset.mem_filter.mpr ⟨(BaseTileProps.mem_ladderF_ab d hd _ _).mpr (by omega), ?_⟩
  intro z hz
  simp only [cellCorners, gOne, gI, Prod.mk_add_mk, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl
  all_goals apply (BaseTileProps.mem_ladderF_ab d hd _ _).mpr; omega

/-- The middle two odd-parent copies of the even first-exit child overlap in a full cell. -/
theorem even_child_middle_cell (k : ℕ) :
    (2, denominator k + 3) ∈
        shift (cellTileOf (oddTile (run k))) ((evenP (exitWord k)).getD 1 0) ∧
      (2, denominator k + 3) ∈
        shift (cellTileOf (oddTile (run k))) ((evenP (exitWord k)).getD 2 0) := by
  have hd : 4 ≤ denominator k := by dsimp [denominator]; omega
  have ht : oddTile (run k) = ladderF (denominator k) :=
    SiteBase.oddTile_rep_three (k + 1) (by omega)
  rw [Standard.mem_shift, Standard.mem_shift, (odd_offsets k).1, (odd_offsets k).2, ht]
  constructor
  · rw [show ((2, denominator k + 3) : Site) - (1 - denominator k, denominator k + 1) =
        (denominator k + 1, 2) by
          ext <;> simp
          all_goals ring]
    exact ladder_cell_right _ hd
  · simp only [Prod.mk_sub_mk, Int.reduceSub, sub_self]
    exact ladder_cell_left _ hd

end FLatticePaper.Tiles.SameParentFirstExit
