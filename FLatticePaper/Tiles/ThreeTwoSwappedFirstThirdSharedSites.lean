import FLatticePaper.Tiles.ThreeTwoSwappedSameParentSites
import FLatticePaper.Tiles.ThreeTwoEvenFirstThirdSharedSites

/-! Exact common sites of the actual swapped odd Q[1]/Q[3] copies. -/
namespace FLatticePaper.Tiles.ThreeTwoSwappedFirstThirdSharedSites

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue BoundaryTransport ThreeTwoEven
open ThreeTwoSwappedFirstThirdSharedCells ThreeTwoSwappedSameParentSites

/-- The phase-zero site turn maps the exact ordinary P[0]/P[2] contact. -/
theorem swapped_first_third_shared_site_iff (k : ℕ) (x y : ℤ) :
    (((x, y) : Site) ∈ targetSites k 1 ∧ ((x, y) : Site) ∈ targetSites k 3) ↔
      (x = 2 * den k + 2 ∧ y = 3 * den k - 4) ∨
      (2 * den k ≤ x ∧ x ≤ 2 * den k + 1 ∧
        3 * den k - 4 ≤ y ∧ y ≤ 4 * den k - 3) ∨
      (x = 2 * den k - 1 ∧ y = 4 * den k - 3) := by
  have h0 := rotated_sites k (0 : Fin 4)
  have h2 := rotated_sites k (2 : Fin 4)
  change shift (rot (sourceSites k 0)) (turnOffset k) = targetSites k 3 at h0
  change shift (rot (sourceSites k 2)) (turnOffset k) = targetSites k 1 at h2
  rw [← h2, ← h0, Standard.mem_shift, Standard.mem_shift, Standard.mem_rot, Standard.mem_rot, and_comm]
  change (rotIInv (((x, y) : Site) - turnOffset k) ∈
      shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 0 0) ∧
    rotIInv (((x, y) : Site) - turnOffset k) ∈
      shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 2 0)) ↔ _
  rw [ThreeTwoEvenFirstThirdSharedSites.first_third_shared_site_iff, turn_offset]
  simp only [Prod.mk_sub_mk, rotIInv]
  omega

/-- A literal site common to these two actual target copies. -/
theorem swapped_first_third_site_witness (k : ℕ) :
    ((2 * den k + 1, 3 * den k - 3) : Site) ∈ targetSites k 1 ∧
    ((2 * den k + 1, 3 * den k - 3) : Site) ∈ targetSites k 3 := by
  apply (swapped_first_third_shared_site_iff k _ _).2
  have hd : 4 ≤ den k := by dsimp [den, halfDen]; omega
  right
  left
  omega

end FLatticePaper.Tiles.ThreeTwoSwappedFirstThirdSharedSites
