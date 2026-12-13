import FLatticePaper.Tiles.ThreeTwoEvenFirstThirdSharedSites
import FLatticePaper.Tiles.ThreeTwoEvenMiddleSharedSites
import FLatticePaper.Tiles.ThreeTwoEvenSecondFourthSharedSites
import FLatticePaper.Tiles.ThreeTwoEvenThirdFourthSharedSites

/-! Exact site intersections of all six ordinary same-parent pairs at the second even exit. -/
namespace FLatticePaper.Tiles.ThreeTwoEvenExactSameParentSites

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue ThreeTwoEven
open ThreeTwoSwappedSameParentSites

/-- The six distinct unordered actual P-copy pairs, in index order. -/
theorem all_pairs (k : ℕ) :
    let d := den k
    (∀ z : Site, z ∈ sourceSites k 0 ∧ z ∈ sourceSites k 1 ↔
      (z.2 = d + 2 ∧ 1 ≤ z.1 ∧ z.1 ≤ d - 1) ∨
      (z.2 = d + 3 ∧ d + 2 ≤ z.1 ∧ z.1 ≤ 2 * d)) ∧
    (∀ z : Site, z ∈ sourceSites k 0 ∧ z ∈ sourceSites k 2 ↔
      (z.2 = d ∧ z.1 = 1) ∨
      (d + 1 ≤ z.2 ∧ z.2 ≤ d + 2 ∧ 1 ≤ z.1 ∧ z.1 ≤ d + 2) ∨
      (z.2 = d + 3 ∧ z.1 = d + 2)) ∧
    Disjoint (sourceSites k 0) (sourceSites k 3) ∧
    (∀ z : Site, z ∈ sourceSites k 1 ∧ z ∈ sourceSites k 2 ↔
      (z.2 = d + 2 ∧ 0 ≤ z.1 ∧ z.1 ≤ d - 1) ∨
      (d + 3 ≤ z.2 ∧ z.2 ≤ 2 * d + 1 ∧ d + 3 ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ 2 * d + 5) ∨
      (z.2 = 2 * d + 2 ∧ 5 - d ≤ z.1 ∧ z.1 ≤ 4)) ∧
    (∀ z : Site, z ∈ sourceSites k 1 ∧ z ∈ sourceSites k 3 ↔
      (z.2 = 2 * d + 1 ∧ z.1 = 2 - d) ∨
      (2 * d + 2 ≤ z.2 ∧ z.2 ≤ 2 * d + 3 ∧ 2 - d ≤ z.1 ∧ z.1 ≤ 3) ∨
      (z.2 = 2 * d + 4 ∧ z.1 = 3)) ∧
    (∀ z : Site, z ∈ sourceSites k 2 ∧ z ∈ sourceSites k 3 ↔
      (z.2 = 2 * d + 1 ∧ 4 - 2 * d ≤ z.1 ∧ z.1 ≤ 2 - d) ∨
      (z.2 = 2 * d + 2 ∧ 5 - d ≤ z.1 ∧ z.1 ≤ 3)) :=
  ⟨fun ⟨x, y⟩ => ThreeTwoEvenFirstSecondSharedSites.first_second_shared_site_iff k x y,
    ThreeTwoEvenFirstThirdSharedSites.first_third_shared_site_iff k,
    source_extreme_disjoint k,
    ThreeTwoEvenMiddleSharedSites.middle_shared_site_iff k,
    ThreeTwoEvenSecondFourthSharedSites.second_fourth_shared_site_iff k,
    fun ⟨x, y⟩ => ThreeTwoEvenThirdFourthSharedSites.third_fourth_shared_site_iff k x y⟩

end FLatticePaper.Tiles.ThreeTwoEvenExactSameParentSites
