import FLatticePaper.Tiles.ThreeTwoEvenFirstSecondSharedSites
import FLatticePaper.Tiles.ThreeTwoEvenThirdFourthDisjointCells

/-! The translated site contact at the third and fourth ordinary second-exit copies. -/
namespace FLatticePaper.Tiles.ThreeTwoEvenThirdFourthSharedSites

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue ThreeTwoEven
open ThreeTwoSwappedSameParentSites ThreeTwoEvenFirstSecondSharedSites
open ThreeTwoEvenThirdFourthDisjointCells

/-- The actual P[2]/P[3] site intersection is the translated two-row contact. -/
theorem third_fourth_shared_site_iff (k : ℕ) (x y : ℤ) :
    (((x, y) : Site) ∈ sourceSites k 2 ∧ ((x, y) : Site) ∈ sourceSites k 3) ↔
      (y = 2 * den k + 1 ∧ 4 - 2 * den k ≤ x ∧ x ≤ 2 - den k) ∨
      (y = 2 * den k + 2 ∧ 5 - den k ≤ x ∧ x ≤ 3) := by
  have h2 : sourceSites k 2 = shift (sourceSites k 0) (displacement k) := by
    unfold sourceSites
    rw [shift_shift]
    change shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 2 0) =
      shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 0 0 + displacement k)
    rw [(displacement_offsets k).1]
  have h3 : sourceSites k 3 = shift (sourceSites k 1) (displacement k) := by
    unfold sourceSites
    rw [shift_shift]
    change shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 3 0) =
      shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 1 0 + displacement k)
    rw [(displacement_offsets k).2]
  rw [h2, h3, Standard.mem_shift, Standard.mem_shift]
  simp only [displacement, Prod.mk_sub_mk]
  rw [first_second_shared_site_iff]
  omega

end FLatticePaper.Tiles.ThreeTwoEvenThirdFourthSharedSites
