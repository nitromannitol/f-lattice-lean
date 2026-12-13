import FLatticePaper.Tiles.FixedNonbase
import FLatticePaper.Tiles.LiteralOneOne.Terra1MixedEdgePaths

namespace FLatticePaper.Tiles.Terra1PhaseZeroP1Q0

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause StandardBoundary SiteStrings SiteInduction SurgicalWeak JointFamily
open ChildGlue ClosedPathAssembly ClosedPathCycle MixedPieces MixedOverlapStrings MixedCompatEdges
open MixedCompatWalks MixedCompatGeneral FixedNonbase Terra1MixedEdgePaths

/-- The actual phase-zero entries are P[1] and Q[0]. -/
theorem phase_zero_offsets (w : Word) (h : phase w = 0) :
    (oddP w).getD 1 0 = texV2 (parentsAt w).even ∧ (oddQ w).getD 0 0 = 0 := by
  simp [oddP, oddQ, pOffsetsOdd, qOffsetsOdd, h]

/-- Shared physical vertices of this pair yield the exact two selected grade strips. -/
theorem shared_selected_strips (w u v : Word) (hw : ¬ IsBase w.dropLast)
    (hr : regsAt w = (some u,some v)) (hphase : phase w = 0) (z : Site)
    (hz : z ∈ AltItem5.sharedVerts
      (shift (cellTileOf (oddTile u)) ((oddP w).getD 1 0))
      (shift (cellTileOf (evenTile v)) ((oddQ w).getD 0 0))) :
    OS u .hPlus (z-(oddP w).getD 1 0) ∧
      ES v .hMinus (z-(oddQ w).getD 0 0) := by
  have hb : ¬ IsBase w := by
    intro h
    apply hw
    rcases h with h | h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact Or.inr (Or.inl fun d hd => h d (List.dropLast_subset w hd))
    · exact Or.inr (Or.inr fun d hd => h d (List.dropLast_subset w hd))
  have hu := (WeakStepPaper.regsAt_tiles w).1 u (by rw [hr])
  have hv := (WeakStepPaper.regsAt_tiles w).2.2.1 v (by rw [hr])
  have hshared := AltItem5.sharedVerts_mem _ _ _ _ z hz
  rw [← Finset.mem_coe, ← Finset.mem_coe, coe_shift, coe_shift] at hshared
  have hp : (oddP w).getD 1 0 ∈ pOffsetsOdd (phase w == 1) (parentsAt w).odd (parentsAt w).even := by
    simp [oddP, pOffsetsOdd, hphase]
  have hq : (oddQ w).getD 0 0 ∈ qOffsetsOdd (phase w == 1) (parentsAt w).odd (parentsAt w).even := by
    simp [oddQ, qOffsetsOdd, hphase]
  have m := MixedFromCells.mixedOdd_all w hb u v hu hv _ hp _ hq z hshared.1 hshared.2
  have S := (MixedCompatGeneral.sides w u v hw hr).1 ⟨1, by decide⟩ ⟨0, by decide⟩ z
    (by simpa only [mOdd, pieceSet, oddP_length, if_pos (by decide : 1 < 2)] using m.1)
    (by simpa only [mOdd, pieceSet, oddP_length, if_neg (by decide : ¬ (0:ℕ)+2 < 2), Nat.add_sub_cancel] using m.2)
  change OS u (stringSide (chooseOdd (phase w == 1) 1 0).1) (z-(oddP w).getD 1 0) ∧
    ES v (opposite (stringSide (chooseOdd (phase w == 1) 1 0).1)) (z-(oddQ w).getD 0 0) at S
  simpa [hphase, chooseOdd, stringSide, opposite] using S

/-- The checked predicate normalization gives precisely the requested path conclusion. -/
theorem paths_of_edge_predicates (u v : Word) (p q z : Site)
    (ho : edge (hWordOf u false) (hWordOf (swapW u) true)
      (texV1Odd (curO u)) (texV2 (curO u)) .hPlus (z-p))
    (he : edge (hWordOf v true) (hWordOf (swapW v) false)
      (texV1Even (curE v)) (texV2 (curE v)) .hMinus (z-q)) :
    z ∈ F2Word.walk p (oddBottom u) ∧
      z ∈ F2Word.walk (q + F2Word.sum (evenBottom v) + F2Word.sum (evenRight v))
        ((evenBottom v).map Unit4.neg) := by
  exact ⟨(odd_edge_iff u p z .hPlus).1 ho, (even_edge_iff v q z .hMinus).1 he⟩

#print axioms phase_zero_offsets
#print axioms shared_selected_strips
#print axioms paths_of_edge_predicates

end FLatticePaper.Tiles.Terra1PhaseZeroP1Q0
