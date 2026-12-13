import FLatticePaper.Tiles.Even211RightGuardCharts

/-! Actual right guard membership at the even [two,one,one] boundary piece. -/
namespace FLatticePaper.Tiles.Even211RightGuardMembership
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open StandardClause AlternateEvenTwoOneOneCoverCondition Even211QPlusRequired Even211RightGuardCharts

/-- The six named guard cells beside the right side of the aperture. -/
def guard : CellTile := {(-3,12),(-3,13),(-3,14),(-3,15),(-3,16),(-3,17)}

private def corners : Finset GInt := {(-3,12),(-2,12),(-3,13),(-2,13),
  (-3,14),(-2,14),(-3,15),(-2,15),(-3,16),(-2,16),(-3,17),(-2,17),(-3,18),(-2,18)}

/-- The guard has only the fourteen saved corner sites. -/
theorem guard_vertices_subset : guard.vertices ⊆ corners := by
  decide +kernel

/-- Every corner of a right guard cell belongs to the actual required set. -/
theorem guard_corners_required (c : GInt) (hc : c ∈ guard) : cellCorners c ⊆ required := by
  intro z hz
  have h := guard_vertices_subset (Finset.mem_biUnion.mpr ⟨c,hc,hz⟩)
  obtain ⟨x,y⟩ := z
  simp only [corners,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at h
  have hx : x = -3 ∨ x = -2 := by omega
  have hy : 12 ≤ y ∧ y ≤ 18 := by omega
  exact qPlus_subset_required (corner_columns_in_qPlus x y hx hy)

/-- The six guard cells lie outside the explicit aperture. -/
theorem guard_aperture_disjoint : Disjoint guard aperture := by
  decide +kernel

/-- All six right guard cells belong to the reconstructed aperture candidate. -/
theorem guard_subset_candidate : guard ⊆ candidate := by
  intro c hc
  change c ∈ cellTileOf required \ aperture
  exact Finset.mem_sdiff.mpr ⟨(SubCriteria.mem_cellTileOf_iff required c).mpr
    (guard_corners_required c hc), fun ha => Finset.disjoint_left.mp guard_aperture_disjoint hc ha⟩

end FLatticePaper.Tiles.Even211RightGuardMembership
