import FLatticePaper.Tiles.ThreeTwoSwappedAdjacentSharedSites
import FLatticePaper.Tiles.ThreeTwoSwappedFirstThirdSharedSites
import FLatticePaper.Tiles.ThreeTwoSwappedSecondFourthSharedSites
import FLatticePaper.Tiles.ThreeTwoSwappedMiddleSharedSites

/-! Exact site intersections of all six same-parent Q pairs at the second swapped odd exit. -/
namespace FLatticePaper.Tiles.ThreeTwoSwappedExactSameParentSites

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue ThreeTwoEven
open ThreeTwoSwappedSameParentSites

/-- The six distinct unordered actual Q-copy site pairs, in index order. -/
theorem all_pairs (k : ℕ) :
    let d := den k
    (∀ z : Site, z ∈ targetSites k 0 ∧ z ∈ targetSites k 1 ↔
      (z.1 = d + 1 ∧ d - 1 ≤ z.2 ∧ z.2 ≤ 2 * d - 3) ∨
      (z.1 = d ∧ 2 * d ≤ z.2 ∧ z.2 ≤ 3 * d - 2)) ∧
    (∀ z : Site, z ∈ targetSites k 0 ∧ z ∈ targetSites k 2 ↔
      (z.1 = d + 1 ∧ z.2 = 2 * d - 3) ∨
      (d - 1 ≤ z.1 ∧ z.1 ≤ d ∧ 2 * d - 3 ≤ z.2 ∧ z.2 ≤ 3 * d - 2) ∨
      (z.1 = d - 2 ∧ z.2 = 3 * d - 2)) ∧
    Disjoint (targetSites k 0) (targetSites k 3) ∧
    (∀ z : Site, z ∈ targetSites k 1 ∧ z ∈ targetSites k 2 ↔
      (z.1 = 2 * d ∧ 3 * d - 5 ≤ z.2 ∧ z.2 ≤ 4 * d - 6) ∨
      (d + 1 ≤ z.1 ∧ z.1 ≤ 2 * d - 1 ∧ d - 4 ≤ z.2 - z.1 ∧ z.2 - z.1 ≤ 2 * d - 2) ∨
      (z.1 = d ∧ 2 * d ≤ z.2 ∧ z.2 ≤ 3 * d - 1)) ∧
    (∀ z : Site, z ∈ targetSites k 1 ∧ z ∈ targetSites k 3 ↔
      (z.1 = 2 * d + 2 ∧ z.2 = 3 * d - 4) ∨
      (2 * d ≤ z.1 ∧ z.1 ≤ 2 * d + 1 ∧ 3 * d - 4 ≤ z.2 ∧ z.2 ≤ 4 * d - 3) ∨
      (z.1 = 2 * d - 1 ∧ z.2 = 4 * d - 3)) ∧
    (∀ z : Site, z ∈ targetSites k 2 ∧ z ∈ targetSites k 3 ↔
      (z.1 = 2 * d ∧ 3 * d - 4 ≤ z.2 ∧ z.2 ≤ 4 * d - 6) ∨
      (z.1 = 2 * d - 1 ∧ 4 * d - 3 ≤ z.2 ∧ z.2 ≤ 5 * d - 5)) :=
  ⟨fun ⟨x, y⟩ => ThreeTwoSwappedAdjacentSharedSites.first_second_shared_site_iff k x y,
    ThreeTwoSwappedSecondFourthSharedSites.swapped_second_fourth_shared_site_iff k,
    target_extreme_disjoint k,
    ThreeTwoSwappedMiddleSharedSites.swapped_middle_shared_site_iff k,
    fun ⟨x, y⟩ => ThreeTwoSwappedFirstThirdSharedSites.swapped_first_third_shared_site_iff k x y,
    fun ⟨x, y⟩ => ThreeTwoSwappedAdjacentSharedSites.third_fourth_shared_site_iff k x y⟩

end FLatticePaper.Tiles.ThreeTwoSwappedExactSameParentSites
