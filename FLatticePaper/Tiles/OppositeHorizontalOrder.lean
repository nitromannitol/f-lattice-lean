import FLatticePaper.Tiles.MonotoneBoundaryEdgeRank
import FLatticePaper.Tiles.ThreeOneOddOrderedDispatch
import Mathlib.Data.List.Sort

/-! Opposite horizontal edge containment preserves reverse sublist order. -/

namespace FLatticePaper.Tiles.OppositeHorizontalOrder

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles
open MonotoneBoundaryEdgeRank ThreeOneOddOrderedDispatch

/-- A common strict rank turns opposite edge containment into a reversed ordered sublist. -/
theorem reverse_sublist_of_rank (xs ys : List (GInt × GInt)) (rank : GInt × GInt → ℤ)
    (hx : (reverseEdges xs).Pairwise (fun a b => rank a < rank b))
    (hy : ys.Pairwise (fun a b => rank a < rank b))
    (hcover : ∀ e : GInt × GInt, (e.2, e.1) ∈ xs → e ∈ ys) :
    (reverseEdges xs).Sublist ys := by
  let r : (GInt × GInt) → (GInt × GInt) → Prop := fun a b => rank a < rank b
  letI : Std.Antisymm r := ⟨fun _ _ hab hba => (lt_asymm hab hba).elim⟩
  letI : Std.Irrefl r := ⟨fun _ h => (lt_irrefl _) h⟩
  have hx' : (reverseEdges xs).Pairwise r := hx
  have hy' : ys.Pairwise r := hy
  have hsubset : reverseEdges xs ⊆ ys := fun e he => hcover e ((mem_reverseEdges xs e).mp he)
  exact List.sublist_of_subperm_of_pairwise (List.subperm_of_subset hx'.nodup hsubset) hx' hy'

/-- Common strict rank on starting vertices of negatively directed horizontal walks. -/
def negativeStartRank (e : GInt × GInt) : ℤ := -(e.1.1 + e.1.2)

/-- The inverse of a forward horizontal word uses exactly the opposite unit directions. -/
theorem horizontalHatNegative (w : F2Word)
    (hw : ∀ s ∈ w, s = Unit4.one ∨ s = Unit4.i) :
    ∀ s ∈ F2Word.hat w, s = Unit4.negOne ∨ s = Unit4.negI := by
  intro s hs
  simp only [F2Word.hat, List.mem_reverse, List.mem_map] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  rcases hw t ht with rfl | rfl <;> decide

/-- The opposite horizontal walk has strict -(x+y) starting-vertex rank. -/
theorem oppositeHorizontalRank (c : GInt) (w : F2Word)
    (hw : ∀ s ∈ w, s = Unit4.negOne ∨ s = Unit4.negI) :
    (edgesFrom c w).Pairwise (fun e e' => negativeStartRank e < negativeStartRank e') := by
  let rank : GInt → ℤ := fun p => -(p.1 + p.2)
  have hs : ∀ s ∈ w, ∀ p : GInt, rank (p + s.vec) = rank p + 1 := by
    intro s hmem p
    rcases hw s hmem with rfl | rfl <;> simp [rank, Unit4.vec] <;> omega
  simpa [negativeStartRank, rank] using edgesFrom_startRankPairwise rank w hs c

/-- Any sublist of a forward horizontal walk has strictly ranked reversed edges. -/
theorem reverseHorizontalSublistRank (c : GInt) (w : F2Word) (xs : List (GInt × GInt))
    (hw : ∀ s ∈ w, s = Unit4.one ∨ s = Unit4.i)
    (hxs : xs.Sublist (edgesFrom c w)) :
    (reverseEdges xs).Pairwise (fun e e' => negativeStartRank e < negativeStartRank e') := by
  have hrev : (reverseEdges xs).Sublist (reverseEdges (edgesFrom c w)) := by
    simpa only [reverseEdges] using hxs.reverse.map edgeRev
  have hfull : (reverseEdges (edgesFrom c w)).Pairwise
      (fun e e' => negativeStartRank e < negativeStartRank e') := by
    rw [reverseEdges_walk]
    exact oppositeHorizontalRank (c + F2Word.sum w) (F2Word.hat w) (horizontalHatNegative w hw)
  exact hfull.sublist hrev

/-- Opposite edge containment upgrades to reversed sublist order for horizontal walks. -/
theorem oppositeHorizontalReverseSublist (c d : GInt) (w v : F2Word) (xs : List (GInt × GInt))
    (hw : ∀ s ∈ w, s = Unit4.one ∨ s = Unit4.i)
    (hv : ∀ s ∈ v, s = Unit4.negOne ∨ s = Unit4.negI)
    (hxs : xs.Sublist (edgesFrom c w))
    (hcover : ∀ e ∈ xs, (e.2,e.1) ∈ edgesFrom d v) :
    (reverseEdges xs).Sublist (edgesFrom d v) := by
  apply reverse_sublist_of_rank xs (edgesFrom d v) negativeStartRank
  · exact reverseHorizontalSublistRank c w xs hw hxs
  · exact oppositeHorizontalRank d v hv
  · intro e he
    simpa using hcover (e.2,e.1) he

end FLatticePaper.Tiles.OppositeHorizontalOrder
