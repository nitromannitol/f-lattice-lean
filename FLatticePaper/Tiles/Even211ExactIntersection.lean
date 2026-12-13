import FLatticePaper.Tiles.Even211RequiredCoverage

/-! The exact alternate-domain intersection for the even [two,one,one] candidate. -/
namespace FLatticePaper.Tiles.Even211ExactIntersection
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open AlternateEvenTwoOneOneCoverCondition Even211RequiredCoverage

/-- A set with the same vertices as S intersects any superset of S in S. -/
theorem intersection_from_bounds (V S D : Finset GInt)
    (hVS : V ⊆ S) (hSV : S ⊆ V) (hSD : S ⊆ D) : V ∩ D = S := by
  have h : V = S := Finset.Subset.antisymm hVS hSV
  rw [h]
  exact Finset.inter_eq_left.mpr hSD

/-- The saved candidate meets the actual alternate domain in exactly the required piece. -/
theorem exact_intersection : candidate.vertices ∩ domain = required :=
  intersection_from_bounds candidate.vertices required domain
    CellReconstructionCornerContainment.even211_vertices required_covered required_subset_domain

end FLatticePaper.Tiles.Even211ExactIntersection
