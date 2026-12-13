import FLatticePaper.Tiles.ThreeTwoSwappedSameParentSites
import FLatticePaper.Tiles.ThreeTwoEvenSecondFourthSharedSites

/-! Exact common sites of the actual swapped odd Q[0]/Q[2] copies. -/
namespace FLatticePaper.Tiles.ThreeTwoSwappedSecondFourthSharedSites

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue BoundaryTransport ThreeTwoEven
open ThreeTwoSwappedFirstThirdSharedCells ThreeTwoSwappedSameParentSites

/-- The exact target site intersection, with no cell-anchor correction. -/
theorem swapped_second_fourth_shared_site_iff (k : ℕ) (z : Site) :
    (z ∈ targetSites k 0 ∧ z ∈ targetSites k 2) ↔
    (z.1 = den k + 1 ∧ z.2 = 2 * den k - 3) ∨
    (den k - 1 ≤ z.1 ∧ z.1 ≤ den k ∧
      2 * den k - 3 ≤ z.2 ∧ z.2 ≤ 3 * den k - 2) ∨
    (z.1 = den k - 2 ∧ z.2 = 3 * den k - 2) := by
  have h1 := rotated_sites k (1 : Fin 4)
  have h3 := rotated_sites k (3 : Fin 4)
  change shift (rot (sourceSites k 1)) (turnOffset k) = targetSites k 2 at h1
  change shift (rot (sourceSites k 3)) (turnOffset k) = targetSites k 0 at h3
  rw [← h3, ← h1, Standard.mem_shift, Standard.mem_shift, Standard.mem_rot, Standard.mem_rot, and_comm]
  change (rotIInv (z - turnOffset k) ∈
      shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 1 0) ∧
    rotIInv (z - turnOffset k) ∈
      shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 3 0)) ↔ _
  rw [ThreeTwoEvenSecondFourthSharedSites.second_fourth_shared_site_iff, turn_offset]
  rcases z with ⟨x, y⟩
  simp only [Prod.mk_sub_mk, rotIInv]
  omega

/-- A literal site common to the two actual target copies. -/
theorem swapped_second_fourth_site_witness (k : ℕ) :
    ((den k, 2 * den k - 2) : Site) ∈ targetSites k 0 ∧
    ((den k, 2 * den k - 2) : Site) ∈ targetSites k 2 := by
  apply (swapped_second_fourth_shared_site_iff k _).2
  have hd : 4 ≤ den k := by dsimp [den, halfDen]; omega
  right
  left
  omega

end FLatticePaper.Tiles.ThreeTwoSwappedSecondFourthSharedSites
