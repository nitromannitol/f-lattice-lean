import FLatticePaper.Tiles.Even211BottomCopyChart
import FLatticePaper.Tiles.Even211RowConnectivity

/-! The first three saved row segments are contained in the aperture candidate. -/
namespace FLatticePaper.Tiles.Even211BottomRows
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ConnectedRowSegments Even211RowConnectivity
open AlternateEvenTwoOneOneCoverCondition Even211QPlusRequired Even211BottomCopyChart

/-- The saved segments at cell rows 0, 1 and 2, inclusive. -/
def bottomSegments : List Segment := [⟨0,0,1⟩,⟨1,0,2⟩,⟨2,0,3⟩]

/-- These are literally members of the checked 96-segment certificate. -/
theorem bottom_segments_saved : ∀ s ∈ bottomSegments, s ∈ segments := by
  decide +kernel

/-- Each of these exact three intervals occurs in the checked 96-interval list. -/
theorem bottomSegments_in_saved : ∀ s ∈ bottomSegments, s ∈ segments := by
  decide +kernel

/-- Every corner in the bottom three cell rows lies in the actual required set. -/
theorem bottom_corners_required (x y : ℤ) (hx : 0 ≤ x ∧ x ≤ y + 1)
    (hy : 0 ≤ y ∧ y ≤ 2) : cellCorners (x,y) ⊆ required := by
  intro z hz
  simp only [cellCorners,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl <;>
    apply qPlus_subset_required <;> apply near_stair_in_qPlus
  all_goals try simp only [gOne,gI,Prod.mk_add_mk,zero_add,add_zero]
  all_goals apply near_stair_lower_site <;> omega

/-- The three bottom rows are disjoint from the explicit six-cell aperture. -/
theorem bottom_avoids_aperture (x y : ℤ) (hy : 0 ≤ y ∧ y ≤ 2) : (x,y) ∉ aperture := by
  simp only [aperture,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
  omega

/-- The precise first three row intervals belong to the actual aperture candidate. -/
theorem bottom_rows_subset_candidate : rowUnion bottomSegments ⊆ candidate := by
  rintro ⟨x,y⟩ hc
  have h : (y = 0 ∧ 0 ≤ x ∧ x ≤ 1) ∨ (y = 1 ∧ 0 ≤ x ∧ x ≤ 2) ∨
      (y = 2 ∧ 0 ≤ x ∧ x ≤ 3) := by
    simpa only [bottomSegments,rowUnion,Finset.mem_union,Finset.notMem_empty,or_false,mem_cells] using hc
  have hx : 0 ≤ x ∧ x ≤ y + 1 := by omega
  have hy : 0 ≤ y ∧ y ≤ 2 := by omega
  change (x,y) ∈ cellTileOf required \ aperture
  exact Finset.mem_sdiff.mpr ⟨(SubCriteria.mem_cellTileOf_iff required (x,y)).mpr
    (bottom_corners_required x y hx hy),bottom_avoids_aperture x y hy⟩

end FLatticePaper.Tiles.Even211BottomRows
