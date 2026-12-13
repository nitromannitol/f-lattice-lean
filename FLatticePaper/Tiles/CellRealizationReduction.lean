import FLatticePaper.Tiles.CellConnectivity
import FLatticePaper.Tiles.StandardClauseA

/-! Necessary connectivity conditions for cell realizations of a prescribed
vertex set or a prescribed intersection with an alternate tile. -/

namespace FLatticePaper.Tiles.CellRealizationReduction

/-- Every cell of a realization stays away from the excluded alternate vertices. -/
theorem corners_avoid_excluded {T : CellTile} {A S : Finset GInt}
    (h : T.vertices ∩ A = S) {c : GInt} (hc : c ∈ T) :
    Disjoint (cellCorners c) (A \ S) := by
  apply Finset.disjoint_left.mpr
  intro z hz hExcluded
  obtain ⟨hA, hNotS⟩ := Finset.mem_sdiff.mp hExcluded
  have hT : z ∈ T.vertices := Finset.mem_biUnion.mpr ⟨c, hc, hz⟩
  exact hNotS (h ▸ Finset.mem_inter.mpr ⟨hT, hA⟩)

/-- A cell tile has the prescribed intersection precisely when it covers the required vertices
and each cell avoids the excluded vertices. -/
theorem intersection_iff {T : CellTile} {A S : Finset GInt} :
    T.vertices ∩ A = S ↔ S ⊆ A ∧ S ⊆ T.vertices ∧
      ∀ c ∈ T, Disjoint (cellCorners c) (A \ S) := by
  constructor
  · intro h
    refine ⟨?_, ?_, fun c hc => corners_avoid_excluded h hc⟩
    · rw [← h]
      exact Finset.inter_subset_right
    · rw [← h]
      exact Finset.inter_subset_left
  · rintro ⟨hA, hT, havoid⟩
    apply Finset.Subset.antisymm
    · intro z hz
      obtain ⟨hzT, hzA⟩ := Finset.mem_inter.mp hz
      obtain ⟨c, hc, hzc⟩ := Finset.mem_biUnion.mp hzT
      by_contra hzS
      exact Finset.disjoint_left.mp (havoid c hc) hzc (Finset.mem_sdiff.mpr ⟨hzA, hzS⟩)
    · intro z hz
      exact Finset.mem_inter.mpr ⟨hT hz, hA hz⟩

/-- Any two required sites are incident to cells joined in the allowed cell graph. -/
theorem required_sites_joined {T : CellTile} {A S : Finset GInt}
    (h : T.vertices ∩ A = S) (hT : EdgeConnected T) {x y : GInt}
    (hx : x ∈ S) (hy : y ∈ S) :
    ∃ c d : GInt, x ∈ cellCorners c ∧ y ∈ cellCorners d ∧
      Relation.ReflTransGen (fun a b =>
        Disjoint (cellCorners a) (A \ S) ∧ Disjoint (cellCorners b) (A \ S) ∧ CellAdj a b) c d := by
  have hx' : x ∈ T.vertices := (Finset.mem_inter.mp (h.symm ▸ hx)).1
  have hy' : y ∈ T.vertices := (Finset.mem_inter.mp (h.symm ▸ hy)).1
  obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp hx'
  obtain ⟨d, hd, hyd⟩ := Finset.mem_biUnion.mp hy'
  refine ⟨c, d, hxc, hyd, ?_⟩
  exact rtg_mono' (fun _ _ hstep =>
    ⟨corners_avoid_excluded h hstep.1, corners_avoid_excluded h hstep.2.1, hstep.2.2⟩) (hT c hc d hd)

/-- With a prescribed full vertex set, every realized cell belongs to its maximal reconstruction. -/
theorem cells_subset_reconstruction {T : CellTile} {S : Finset GInt}
    (h : T.vertices ⊆ S) : T ⊆ StandardClause.cellTileOf S := by
  intro c hc
  refine Finset.mem_filter.mpr ⟨h (Finset.mem_biUnion.mpr ⟨c, hc, by simp [cellCorners]⟩), ?_⟩
  intro z hz
  exact h (Finset.mem_biUnion.mpr ⟨c, hc, hz⟩)

end FLatticePaper.Tiles.CellRealizationReduction
