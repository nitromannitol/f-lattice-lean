import FLatticePaper.Tiles.Even211BoundaryCornerCoverage

/-! Exact site coverage and alternate-domain intersection at even [two,one,one]. -/
namespace FLatticePaper.Tiles.Even211RequiredCoverage
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause AlternateBoundaryIntersection
open AlternateEvenTwoOneOneCoverCondition Even211OpeningGuardCoverage Even211BoundaryCornerCoverage

/-- Any guarded aperture preserves coverage of a site set with corner cells. -/
theorem coverage_from_guards (S A G : Finset GInt) (hS : HasCornerCell S)
    (hG : G ⊆ cellTileOf S \ A) (hA : CellTile.vertices A ⊆ CellTile.vertices G) :
    S ⊆ CellTile.vertices (cellTileOf S \ A) := by
  intro z hz
  obtain ⟨c,hzc,hcorn⟩ := hS z hz
  have hc : c ∈ cellTileOf S := (SubCriteria.mem_cellTileOf_iff S c).mpr hcorn
  by_cases ha : c ∈ A
  · have hzA : z ∈ CellTile.vertices A := Finset.mem_biUnion.mpr ⟨c,ha,hzc⟩
    obtain ⟨g,hg,hzg⟩ := Finset.mem_biUnion.mp (hA hzA)
    exact Finset.mem_biUnion.mpr ⟨g,hG hg,hzg⟩
  · exact Finset.mem_biUnion.mpr ⟨c,Finset.mem_sdiff.mpr ⟨hc,ha⟩,hzc⟩

/-- Every actual required site is a vertex of the aperture candidate. -/
theorem required_covered : required ⊆ candidate.vertices := by
  exact coverage_from_guards required aperture guards required_has_corner_cell
    guards_subset_candidate aperture_vertices_covered

/-- The literal required boundary piece lies in the actual alternate domain. -/
theorem required_subset_domain : required ⊆ domain := by
  have h := even_boundary_intersection [Digit.two,Digit.one,Digit.one] (by simp [IsBase])
  change required ∩ domain = required at h
  exact Finset.inter_eq_left.mp h

end FLatticePaper.Tiles.Even211RequiredCoverage
