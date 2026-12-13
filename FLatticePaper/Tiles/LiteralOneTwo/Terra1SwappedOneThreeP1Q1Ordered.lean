import FLatticePaper.Tiles.LiteralOneTwo.Terra1SwappedOneThreeP1Q1

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace FLatticePaper.Tiles.Terra1SwappedOneThreeP1Q1Ordered
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause StandardBoundary BoundaryWalks SurgicalWeak ChildGlue
open BoundaryTransport ThreeOneOddOrderedDispatch

abbrev node : Word := [Digit.one, Digit.three]
abbrev turnOffset := Terra1SwappedOneThreeP1Q1.turnOffset
abbrev evenTop : List (Site × Site) :=
  edgesFrom (((oddQ node).getD 1 0) + F2Word.sum (evenBottom [Digit.one]) +
    F2Word.sum (evenRight [Digit.one])) ((evenBottom [Digit.one]).map Unit4.neg)
abbrev oddBottomPath : List (Site × Site) :=
  edgesFrom ((oddP node).getD 1 0) (oddBottom [])

/-- The source right and left starting vertices turn into the actual indexed target anchors. -/
theorem side_anchors :
    rotI (Terra1EvenOneTwoP0Q0.p0 + F2Word.sum
      (oddBottom Terra1EvenOneTwoP0Q0.oddParent)) + turnOffset =
      ((oddQ node).getD 1 0) + F2Word.sum (evenBottom [Digit.one]) +
        F2Word.sum (evenRight [Digit.one]) ∧
    rotI (Terra1EvenOneTwoP0Q0.q0 + F2Word.sum
      (evenRight Terra1EvenOneTwoP0Q0.evenParent)) + turnOffset =
      (oddP node).getD 1 0 ∧
    ((oddQ node).getD 1 0) + F2Word.sum (evenBottom [Digit.one]) +
      F2Word.sum (evenRight [Digit.one]) = (15,17) ∧
    (oddP node).getD 1 0 = (10,16) := by
  have hoff : turnOffset = (18,7) := Terra1EvenOneTwoSwapPlacement.literal_placements.2.2.2.2
  have hq : (oddQ node).getD 1 0 = (11,5) := Terra1EvenOneTwoSwapPlacement.literal_placements.2.2.1
  have hp : (oddP node).getD 1 0 = (10,16) := Terra1EvenOneTwoSwapPlacement.literal_placements.2.2.2.1
  refine ⟨?_, ?_, ?_, hp⟩
  · rw [Terra1EvenOneTwoP0Q0.literal_anchors.1, hoff, hq]
    decide +kernel
  · rw [Terra1EvenOneTwoP0Q0.literal_anchors.2, hoff, hp]
    decide +kernel
  · rw [hq]
    decide +kernel

/-- The rotated actual source side words are precisely the target top and bottom words. -/
theorem side_words :
    (oddRight Terra1EvenOneTwoP0Q0.oddParent).map Unit4.mulI =
      (evenBottom [Digit.one]).map Unit4.neg ∧
    ((evenRight Terra1EvenOneTwoP0Q0.evenParent).map Unit4.neg).map Unit4.mulI =
      oddBottom [] := by
  constructor
  · rw [Terra1EvenOneTwoP0Q0.literal_words.2.1]
    decide +kernel
  · rw [Terra1EvenOneTwoP0Q0.literal_words.2.2.2]
    decide +kernel

/-- Both physical edge lists follow the actual indexed canonical sides, including their gap. -/
theorem canonical_sublists :
    Terra1SwappedOneThreeP1Q1.targetEdges.Sublist evenTop ∧
    (reverseEdges Terra1SwappedOneThreeP1Q1.targetEdges).Sublist oddBottomPath := by
  have hf := OrderedContactRotation.sublist turnOffset
    (Terra1EvenOneTwoP0Q0.p0 + F2Word.sum (oddBottom Terra1EvenOneTwoP0Q0.oddParent))
    (oddRight Terra1EvenOneTwoP0Q0.oddParent) Terra1EvenOneTwoP0Q0.sharedOdd
    Terra1EvenOneTwoP0Q0.odd_on_right
  change Terra1SwappedOneThreeP1Q1.targetEdges.Sublist _ at hf
  rw [side_anchors.1, side_words.1] at hf
  have hoff : turnOffset = (18,7) := Terra1EvenOneTwoSwapPlacement.literal_placements.2.2.2.2
  have hmap : (reverseEdges Terra1EvenOneTwoP0Q0.sharedOdd).map (transE turnOffset ∘ rotE) =
      reverseEdges Terra1SwappedOneThreeP1Q1.targetEdges := by
    rw [Terra1EvenOneTwoP0Q0.literal_shared_list,
      Terra1SwappedOneThreeP1Q1.target_reverse_exact, hoff]
    decide +kernel
  have hr := OrderedContactRotation.sublist turnOffset
    (Terra1EvenOneTwoP0Q0.q0 + F2Word.sum (evenRight Terra1EvenOneTwoP0Q0.evenParent))
    ((evenRight Terra1EvenOneTwoP0Q0.evenParent).map Unit4.neg)
    (reverseEdges Terra1EvenOneTwoP0Q0.sharedOdd) Terra1EvenOneTwoP0Q0.even_on_left
  rw [hmap, side_anchors.2.1, side_words.2] at hr
  exact ⟨hf, hr⟩

/-- The explicit lists, in their real target paths. -/
theorem literal_sublists :
    ([((14,17),(13,17)), ((12,16),(11,16))] : List (Site × Site)).Sublist evenTop ∧
    ([((11,16),(12,16)), ((13,17),(14,17))] : List (Site × Site)).Sublist oddBottomPath := by
  constructor
  · rw [← Terra1SwappedOneThreeP1Q1.target_edges_exact]
    exact canonical_sublists.1
  · rw [← Terra1SwappedOneThreeP1Q1.target_reverse_exact]
    exact canonical_sublists.2

end FLatticePaper.Tiles.Terra1SwappedOneThreeP1Q1Ordered
