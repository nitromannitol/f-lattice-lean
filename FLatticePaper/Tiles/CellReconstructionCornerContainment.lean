import FLatticePaper.Tiles.SubCriteria
import FLatticePaper.Tiles.AlternateEvenTwoOneOneCoverCondition

/-! Abstract corner containment for a reconstruction with an arbitrary aperture. -/
namespace FLatticePaper.Tiles.CellReconstructionCornerContainment
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open StandardClause

/-- Removing any cells from the reconstruction cannot create a corner outside S. -/
theorem corners_subset (S A : Finset GInt) (c : GInt)
    (hc : c ∈ cellTileOf S \ A) : cellCorners c ⊆ S :=
  (SubCriteria.mem_cellTileOf_iff S c).mp (Finset.mem_sdiff.mp hc).1

/-- All vertices of a reconstruction with an arbitrary aperture lie in S. -/
theorem vertices_subset (S A : Finset GInt) : (cellTileOf S \ A).vertices ⊆ S := by
  intro z hz
  change z ∈ (cellTileOf S \ A).biUnion cellCorners at hz
  obtain ⟨c,hc,hz⟩ := Finset.mem_biUnion.mp hz
  exact corners_subset S A c hc hz

/-- Exact application to the saved even [two,one,one] candidate. -/
theorem even211_corners (c : GInt) (hc : c ∈ AlternateEvenTwoOneOneCoverCondition.candidate) :
    cellCorners c ⊆ AlternateEvenTwoOneOneCoverCondition.required := by
  exact corners_subset AlternateEvenTwoOneOneCoverCondition.required
    AlternateEvenTwoOneOneCoverCondition.aperture c hc

/-- The saved candidate has no vertices outside its required site set. -/
theorem even211_vertices : AlternateEvenTwoOneOneCoverCondition.candidate.vertices ⊆
    AlternateEvenTwoOneOneCoverCondition.required :=
  vertices_subset AlternateEvenTwoOneOneCoverCondition.required
    AlternateEvenTwoOneOneCoverCondition.aperture

end FLatticePaper.Tiles.CellReconstructionCornerContainment
