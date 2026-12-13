import FLatticePaper.Tiles.Even211QPlusRequired

/-! Actual left guard membership at the even [two,one,one] boundary piece. -/
namespace FLatticePaper.Tiles.Even211LeftGuardMembership
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SurgicalAltTiles AlternateBoundaryIntersection
open AlternateEvenTwoOneOneCoverCondition Even211LeftGuardLocal Even211LeftGuardPlacement Even211QPlusRequired

/-- The six named guard cells beside the left side of the aperture. -/
def guard : CellTile := {(-5,12),(-5,13),(-5,14),(-5,15),(-5,16),(-5,17)}

private def corners : Finset GInt := {(-5,12),(-4,12),(-5,13),(-4,13),
  (-5,14),(-4,14),(-5,15),(-4,15),(-5,16),(-4,16),(-5,17),(-4,17),(-5,18),(-4,18)}

/-- The guard has only the fourteen saved corner sites. -/
theorem guard_vertices_subset : guard.vertices ⊆ corners := by
  decide +kernel

/-- Every corner of a left guard cell belongs to the actual required set. -/
theorem guard_corners_required (c : GInt) (hc : c ∈ guard) : cellCorners c ⊆ required := by
  intro z hz
  have h := guard_vertices_subset (Finset.mem_biUnion.mpr ⟨c,hc,hz⟩)
  obtain ⟨x,y⟩ := z
  simp only [corners,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at h
  have hx : x = -5 ∨ x = -4 := by omega
  have hy : 12 ≤ y ∧ y ≤ 18 := by omega
  exact qPlus_subset_required (local_copy_in_qPlus (local_column x y hx hy))

/-- The six guard cells lie outside the explicit aperture. -/
theorem guard_aperture_disjoint : Disjoint guard aperture := by
  decide +kernel

/-- All six left guard cells belong to the actual reconstructed aperture candidate. -/
theorem guard_subset_candidate : guard ⊆ candidate := by
  intro c hc
  change c ∈ cellTileOf required \ aperture
  exact Finset.mem_sdiff.mpr ⟨(SubCriteria.mem_cellTileOf_iff required c).mpr
    (guard_corners_required c hc), fun ha => Finset.disjoint_left.mp guard_aperture_disjoint hc ha⟩

end FLatticePaper.Tiles.Even211LeftGuardMembership
