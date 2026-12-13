import FLatticePaper.Tiles.OverlapSides
import FLatticePaper.Tiles.LiteralOneOne.Terra1PhaseZeroP1Q0

namespace FLatticePaper.Tiles.Terra1PhaseZeroEvenTop

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause StandardBoundary SiteStrings SiteInduction SurgicalWeak JointFamily
open ChildGlue ClosedPathAssembly ClosedPathCycle MixedPieces MixedOverlapStrings MixedCompatEdges
open MixedCompatWalks MixedCompatGeneral FixedNonbase Terra1MixedEdgePaths Terra1PhaseZeroP1Q0

/-- The precise extra membership for an actual P[1]/Q[0] shared vertex. -/
def ExtraEvenSite (w v : Word) (z : Site) : Prop :=
  z - (oddP w).getD 1 0 ∈ evenTile v

/-- An actual shared vertex already lies in the unshifted even register at phase zero. -/
theorem shared_even_site (w u v : Word) (hphase : phase w = 0) (z : Site)
    (hz : z ∈ AltItem5.sharedVerts
      (shift (cellTileOf (oddTile u)) ((oddP w).getD 1 0))
      (shift (cellTileOf (evenTile v)) ((oddQ w).getD 0 0))) :
    z ∈ evenTile v := by
  have h := (AltItem5.sharedVerts_mem _ _ _ _ z hz).2
  rw [Standard.mem_shift] at h
  simpa only [(phase_zero_offsets w hphase).2, sub_zero] using h

/-- A global odd-to-even register inclusion would supply the exact extra site. -/
theorem extra_site_of_register_inclusion (w u v : Word) (z : Site)
    (hz : z ∈ AltItem5.sharedVerts
      (shift (cellTileOf (oddTile u)) ((oddP w).getD 1 0))
      (shift (cellTileOf (evenTile v)) ((oddQ w).getD 0 0)))
    (hsub : oddTile u ⊆ evenTile v) : ExtraEvenSite w v z := by
  have h := (AltItem5.sharedVerts_mem _ _ _ _ z hz).1
  rw [Standard.mem_shift] at h
  exact hsub h

/-- The real even top path and the matching normalized compatibility predicate. -/
theorem even_top_of_extra_site (w u v : Word) (hr : regsAt w = (some u,some v))
    (hphase : phase w = 0) (z : Site)
    (hz : z ∈ AltItem5.sharedVerts
      (shift (cellTileOf (oddTile u)) ((oddP w).getD 1 0))
      (shift (cellTileOf (evenTile v)) ((oddQ w).getD 0 0)))
    (hcopy : ExtraEvenSite w v z) :
    z ∈ F2Word.walk ((oddQ w).getD 0 0 + F2Word.sum (evenBottom v) + F2Word.sum (evenRight v))
        ((evenBottom v).map Unit4.neg) ∧
    edge (hWordOf v true) (hWordOf (swapW v) false)
      (texV1Even (curE v)) (texV2 (curE v)) .hMinus (z-(oddQ w).getD 0 0) := by
  have he := (WeakStepAssembly.regsAt_parents w).2 v (by rw [hr])
  have hp : (oddP w).getD 1 0 = texV2 (fracEven v) := by
    rw [(phase_zero_offsets w hphase).1, he]
  have hzv := shared_even_site w u v hphase z hz
  have hzcopy : z + (-texV2 (fracEven v)) ∈ evenTile v := by
    change z - (oddP w).getD 1 0 ∈ evenTile v at hcopy
    rw [hp] at hcopy
    simpa only [sub_eq_add_neg] using hcopy
  have hreflect := OverlapSides.even_top_of_overlap v z hzv hzcopy
  have htop : z ∈ F2Word.walk (F2Word.sum (evenBottom v) + F2Word.sum (evenRight v))
      ((evenBottom v).map Unit4.neg) := by
    rw [WalkDecomp.walk_neg, List.mem_map]
    refine ⟨F2Word.sum (evenBottom v) + F2Word.sum (evenRight v) - z, hreflect, ?_⟩
    abel
  have htop' : z ∈ canonicalPath 0 (evenBottom v) (evenRight v) .hMinus := by
    simpa only [canonicalPath, zero_add] using htop
  have hed := (even_edge_iff v 0 z .hMinus).2 htop'
  constructor
  · simpa only [(phase_zero_offsets w hphase).2, zero_add] using htop
  · simpa only [(phase_zero_offsets w hphase).2, sub_zero] using hed

#print axioms shared_even_site
#print axioms extra_site_of_register_inclusion
#print axioms even_top_of_extra_site

end FLatticePaper.Tiles.Terra1PhaseZeroEvenTop
