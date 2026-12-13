import FLatticePaper.Tiles.ThreeTwoEvenThirdFourthSharedSites

/-! Shared sites of the two adjacent same-parent pairs at the second swapped odd exit. -/
namespace FLatticePaper.Tiles.ThreeTwoSwappedAdjacentSharedSites

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue ThreeTwoEven
open ThreeTwoSwappedFirstThirdSharedCells ThreeTwoSwappedSameParentSites

/-- The first two actual swapped odd copies share two staggered site columns. -/
theorem first_second_shared_site_iff (k : ℕ) (x y : ℤ) :
    (((x, y) : Site) ∈ targetSites k 0 ∧ ((x, y) : Site) ∈ targetSites k 1) ↔
      (x = den k + 1 ∧ den k - 1 ≤ y ∧ y ≤ 2 * den k - 3) ∨
      (x = den k ∧ 2 * den k ≤ y ∧ y ≤ 3 * den k - 2) := by
  have h2 := rotated_sites k (2 : Fin 4)
  have h3 := rotated_sites k (3 : Fin 4)
  change shift (rot (sourceSites k 2)) (turnOffset k) = targetSites k 1 at h2
  change shift (rot (sourceSites k 3)) (turnOffset k) = targetSites k 0 at h3
  rw [← h3, ← h2, Standard.mem_shift, Standard.mem_shift, Standard.mem_rot, Standard.mem_rot,
    and_comm, ThreeTwoEvenThirdFourthSharedSites.third_fourth_shared_site_iff, turn_offset]
  simp only [Prod.mk_sub_mk]
  omega

/-- The third and fourth actual swapped odd copies share the other two staggered columns. -/
theorem third_fourth_shared_site_iff (k : ℕ) (x y : ℤ) :
    (((x, y) : Site) ∈ targetSites k 2 ∧ ((x, y) : Site) ∈ targetSites k 3) ↔
      (x = 2 * den k ∧ 3 * den k - 4 ≤ y ∧ y ≤ 4 * den k - 6) ∨
      (x = 2 * den k - 1 ∧ 4 * den k - 3 ≤ y ∧ y ≤ 5 * den k - 5) := by
  have h0 := rotated_sites k (0 : Fin 4)
  have h1 := rotated_sites k (1 : Fin 4)
  change shift (rot (sourceSites k 0)) (turnOffset k) = targetSites k 3 at h0
  change shift (rot (sourceSites k 1)) (turnOffset k) = targetSites k 2 at h1
  rw [← h1, ← h0, Standard.mem_shift, Standard.mem_shift, Standard.mem_rot, Standard.mem_rot,
    and_comm, ThreeTwoEvenFirstSecondSharedSites.first_second_shared_site_iff, turn_offset]
  simp only [Prod.mk_sub_mk]
  omega

end FLatticePaper.Tiles.ThreeTwoSwappedAdjacentSharedSites
