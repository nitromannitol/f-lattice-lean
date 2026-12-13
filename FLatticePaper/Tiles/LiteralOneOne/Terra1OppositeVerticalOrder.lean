import FLatticePaper.Tiles.OppositeHorizontalOrder
import FLatticePaper.Tiles.StandardSimple

namespace FLatticePaper.Tiles.Terra1OppositeVerticalOrder

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles
open Standard StandardBoundary MonotoneBoundaryEdgeRank ThreeOneOddOrderedDispatch
open OppositeHorizontalOrder

/-- The common rank of starting vertices along the negative vertical direction. -/
def verticalStartRank (e : GInt × GInt) : ℤ := e.1.1 - e.1.2

/-- Inverting a right-going word gives the opposite canonical direction class. -/
theorem verticalHatOpposite (w : F2Word)
    (hw : ∀ s ∈ w, s = Unit4.i ∨ s = Unit4.negOne) :
    ∀ s ∈ F2Word.hat w, s = Unit4.negI ∨ s = Unit4.one := by
  intro s hs
  simp only [F2Word.hat, List.mem_reverse, List.mem_map] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  rcases hw t ht with rfl | rfl <;> decide

/-- Opposite vertical walks have strictly increasing x-y starting-vertex rank. -/
theorem oppositeVerticalRank (c : GInt) (w : F2Word)
    (hw : ∀ s ∈ w, s = Unit4.negI ∨ s = Unit4.one) :
    (edgesFrom c w).Pairwise (fun e e' => verticalStartRank e < verticalStartRank e') := by
  let rank : GInt → ℤ := fun p => p.1 - p.2
  have hs : ∀ s ∈ w, ∀ p : GInt, rank (p + s.vec) = rank p + 1 := by
    intro s hmem p
    rcases hw s hmem with rfl | rfl <;> simp [rank, Unit4.vec] <;> omega
  simpa [verticalStartRank, rank] using edgesFrom_startRankPairwise rank w hs c

/-- A reversed sublist of a forward right walk has the same strict rank. -/
theorem reverseVerticalSublistRank (c : GInt) (w : F2Word) (xs : List (GInt × GInt))
    (hw : ∀ s ∈ w, s = Unit4.i ∨ s = Unit4.negOne)
    (hxs : xs.Sublist (edgesFrom c w)) :
    (reverseEdges xs).Pairwise (fun e e' => verticalStartRank e < verticalStartRank e') := by
  have hrev : (reverseEdges xs).Sublist (reverseEdges (edgesFrom c w)) := by
    simpa only [reverseEdges] using hxs.reverse.map edgeRev
  have hfull : (reverseEdges (edgesFrom c w)).Pairwise
      (fun e e' => verticalStartRank e < verticalStartRank e') := by
    rw [reverseEdges_walk]
    exact oppositeVerticalRank (c + F2Word.sum w) (F2Word.hat w) (verticalHatOpposite w hw)
  exact hfull.sublist hrev

/-- Opposite edge containment gives the reversed sublist for right/left direction classes. -/
theorem oppositeVerticalReverseSublist (c d : GInt) (w v : F2Word) (xs : List (GInt × GInt))
    (hw : ∀ s ∈ w, s = Unit4.i ∨ s = Unit4.negOne)
    (hv : ∀ s ∈ v, s = Unit4.negI ∨ s = Unit4.one)
    (hxs : xs.Sublist (edgesFrom c w))
    (hcover : ∀ e ∈ xs, (e.2,e.1) ∈ edgesFrom d v) :
    (reverseEdges xs).Sublist (edgesFrom d v) := by
  apply reverse_sublist_of_rank xs (edgesFrom d v) verticalStartRank
  · exact reverseVerticalSublistRank c w xs hw hxs
  · exact oppositeVerticalRank d v hv
  · intro e he
    simpa using hcover (e.2,e.1) he

/-- The actual standard even left word has the opposite vertical directions. -/
theorem evenLeft_letters (v : Word) :
    ∀ s ∈ (evenRight v).map Unit4.neg, s = Unit4.negI ∨ s = Unit4.one := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
  rcases StandardSimple.evenRight_letters v t ht with rfl | rfl <;> decide

/-- Exact odd-right/even-left use at the actual placed canonical anchors. -/
theorem oddRightEvenLeftReverseSublist (u v : Word) (a b : GInt) (xs : List (GInt × GInt))
    (hxs : xs.Sublist (edgesFrom (a + F2Word.sum (oddBottom u)) (oddRight u)))
    (hcover : ∀ e ∈ xs, (e.2,e.1) ∈ edgesFrom (b + F2Word.sum (evenRight v))
      ((evenRight v).map Unit4.neg)) :
    (reverseEdges xs).Sublist (edgesFrom (b + F2Word.sum (evenRight v))
      ((evenRight v).map Unit4.neg)) :=
  oppositeVerticalReverseSublist _ _ _ _ xs (StandardSimple.oddRight_letters u)
    (evenLeft_letters v) hxs hcover

#print axioms verticalHatOpposite
#print axioms oppositeVerticalRank
#print axioms reverseVerticalSublistRank
#print axioms oppositeVerticalReverseSublist
#print axioms evenLeft_letters
#print axioms oddRightEvenLeftReverseSublist

end FLatticePaper.Tiles.Terra1OppositeVerticalOrder
