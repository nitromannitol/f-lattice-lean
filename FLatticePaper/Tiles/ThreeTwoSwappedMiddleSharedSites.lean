import FLatticePaper.Tiles.ThreeTwoSwappedSameParentSites
import FLatticePaper.Tiles.ThreeTwoEvenMiddleSharedSites

/-! Exact common sites of the actual swapped odd Q[1]/Q[2] copies. -/
namespace FLatticePaper.Tiles.ThreeTwoSwappedMiddleSharedSites

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue BoundaryTransport ThreeTwoEven
open ThreeTwoSwappedFirstThirdSharedCells ThreeTwoSwappedSameParentSites

/-- The exact target site intersection, with the site inverse and no cell-anchor correction. -/
theorem swapped_middle_shared_site_iff (k : ℕ) (z : Site) :
    (z ∈ targetSites k 1 ∧ z ∈ targetSites k 2) ↔
    (z.1 = 2 * den k ∧ 3 * den k - 5 ≤ z.2 ∧ z.2 ≤ 4 * den k - 6) ∨
    (den k + 1 ≤ z.1 ∧ z.1 ≤ 2 * den k - 1 ∧
      den k - 4 ≤ z.2 - z.1 ∧ z.2 - z.1 ≤ 2 * den k - 2) ∨
    (z.1 = den k ∧ 2 * den k ≤ z.2 ∧ z.2 ≤ 3 * den k - 1) := by
  have h1 := rotated_sites k (1 : Fin 4)
  have h2 := rotated_sites k (2 : Fin 4)
  change shift (rot (sourceSites k 1)) (turnOffset k) = targetSites k 2 at h1
  change shift (rot (sourceSites k 2)) (turnOffset k) = targetSites k 1 at h2
  rw [← h2, ← h1, Standard.mem_shift, Standard.mem_shift, Standard.mem_rot, Standard.mem_rot, and_comm]
  change (rotIInv (z - turnOffset k) ∈
      shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 1 0) ∧
    rotIInv (z - turnOffset k) ∈
      shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 2 0)) ↔ _
  rw [ThreeTwoEvenMiddleSharedSites.middle_shared_site_iff, turn_offset]
  rcases z with ⟨x, y⟩
  simp only [Prod.mk_sub_mk, rotIInv]
  omega

/-- The ordinary middle-site witness rotates to this actual target site. -/
theorem swapped_middle_site_witness (k : ℕ) :
    ((2 * den k, 3 * den k - 4) : Site) ∈ targetSites k 1 ∧
    ((2 * den k, 3 * den k - 4) : Site) ∈ targetSites k 2 := by
  have h1 := rotated_sites k (1 : Fin 4)
  have h2 := rotated_sites k (2 : Fin 4)
  change shift (rot (sourceSites k 1)) (turnOffset k) = targetSites k 2 at h1
  change shift (rot (sourceSites k 2)) (turnOffset k) = targetSites k 1 at h2
  have hp : ((2 * den k, 3 * den k - 4) : Site) =
      mulI (1, den k + 2) + turnOffset k := by
    rw [turn_offset]
    simp only [mulI, Prod.mk_add_mk, Prod.mk.injEq]
    omega
  rw [hp, ← h2, ← h1, Standard.mem_shift, Standard.mem_shift,
    add_sub_cancel_right, Standard.mem_rot, Standard.mem_rot, and_comm]
  simpa [sourceSites, mulI] using ThreeTwoEvenMiddleSharedSites.middle_shared_site_witness k

end FLatticePaper.Tiles.ThreeTwoSwappedMiddleSharedSites
