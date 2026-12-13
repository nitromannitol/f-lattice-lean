import FLatticePaper.Tiles.LiteralOneTwo.Terra1OddOneTwoPhysicalDispatcher

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace FLatticePaper.Tiles.Terra1OddOneTwoOrderedDispatcher
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause StandardBoundary BoundaryWalks SurgicalWeak ChildGlue
open Terra1OddOneTwoPhysicalDispatcher

/-- The actual odd-parent canonical side for each literal physical row. -/
def oddPath (i : Fin 2) (j : Fin 4) : List (Site × Site) :=
  let p := (oddP node).getD i.val 0
  match i.val, j.val with
  | 0, 0 => edgesFrom (p + F2Word.sum (oddBottom [Digit.one])) (oddRight [Digit.one])
  | 0, 2 | 0, 3 => edgesFrom (p + F2Word.sum (oddBottom [Digit.one]) + F2Word.sum (oddRight [Digit.one]))
      ((oddBottom [Digit.one]).map Unit4.neg)
  | 1, 3 => edgesFrom (p + F2Word.sum (oddRight [Digit.one])) ((oddRight [Digit.one]).map Unit4.neg)
  | _, _ => edgesFrom p (oddBottom [Digit.one])

/-- The actual even-parent canonical side for each literal physical row. -/
def evenPath (i : Fin 2) (j : Fin 4) : List (Site × Site) :=
  let q := (oddQ node).getD j.val 0
  match i.val, j.val with
  | 0, 0 => edgesFrom (q + F2Word.sum (evenRight [])) ((evenRight []).map Unit4.neg)
  | 1, 0 | 1, 1 => edgesFrom (q + F2Word.sum (evenBottom []) + F2Word.sum (evenRight []))
      ((evenBottom []).map Unit4.neg)
  | 1, 3 => edgesFrom (q + F2Word.sum (evenBottom [])) (evenRight [])
  | _, _ => edgesFrom q (evenBottom [])

/-- The actual numerical anchors from the indexed offsets and parent boundary words. -/
theorem literal_anchors :
    (oddP node).getD 0 0 + F2Word.sum (oddBottom [Digit.one]) = (10,3) ∧
    (oddQ node).getD 0 0 + F2Word.sum (evenRight []) = (9,8) ∧
    (oddP node).getD 0 0 + F2Word.sum (oddBottom [Digit.one]) + F2Word.sum (oddRight [Digit.one]) = (8,10) ∧
    (oddQ node).getD 2 0 = (-3,7) ∧ (oddQ node).getD 3 0 = (0,8) ∧
    (oddP node).getD 1 0 = (4,6) ∧
    (oddQ node).getD 0 0 + F2Word.sum (evenBottom []) + F2Word.sum (evenRight []) = (12,8) ∧
    (oddQ node).getD 1 0 + F2Word.sum (evenBottom []) + F2Word.sum (evenRight []) = (15,9) ∧
    (oddP node).getD 1 0 + F2Word.sum (oddRight [Digit.one]) = (2,13) ∧
    (oddQ node).getD 3 0 + F2Word.sum (evenBottom []) = (3,8) := by decide +kernel

private theorem translate_sublist (xs : List (Site × Site)) (c v : Site) (w : F2Word)
    (h : xs.Sublist (edgesFrom c w)) :
    (xs.map (transE v)).Sublist (edgesFrom (c + v) w) := by
  rw [edgesFrom_translate]
  exact h.map _

/-- The common translation preserves both source canonical sublists at (0,0). -/
theorem row00 : (oddBlock 0 0).Sublist (oddPath 0 0) ∧
    (evenBlock 0 0).Sublist (evenPath 0 0) := by
  have hp : (oddP node).getD 0 0 = (evenP node).getD 0 0 +
      Terra1OddOneTwoFourTranslations.delta 0 := (Terra1OddOneTwoFourTranslations.placement_offsets 0).1
  have hq : (oddQ node).getD 0 0 = (evenQ node).getD 0 0 +
      Terra1OddOneTwoFourTranslations.delta 0 := (Terra1OddOneTwoFourTranslations.placement_offsets 0).2
  have ha : ((evenP node).getD 0 0 + F2Word.sum (oddBottom [Digit.one])) + Terra1OddOneTwoFourTranslations.delta 0 = ((oddP node).getD 0 0 + F2Word.sum (oddBottom [Digit.one])) := by rw [hp]; abel
  have hb : ((evenQ node).getD 0 0 + F2Word.sum (evenRight [])) + Terra1OddOneTwoFourTranslations.delta 0 = ((oddQ node).getD 0 0 + F2Word.sum (evenRight [])) := by rw [hq]; abel
  have hs : (Terra1EvenOneTwoCompleteDispatcher.oddBlock 0 0).Sublist
      (edgesFrom ((evenP node).getD 0 0 + F2Word.sum (oddBottom [Digit.one])) (oddRight [Digit.one])) := (Terra1EvenOneTwoCompleteDispatcher.canonical_sublists 0 0).1
  have ht : (Terra1EvenOneTwoCompleteDispatcher.evenBlock 0 0).Sublist
      (edgesFrom ((evenQ node).getD 0 0 + F2Word.sum (evenRight [])) ((evenRight []).map Unit4.neg)) := (Terra1EvenOneTwoCompleteDispatcher.canonical_sublists 0 0).2
  have ho := translate_sublist _ _ (Terra1OddOneTwoFourTranslations.delta 0) _ hs
  have he := translate_sublist _ _ (Terra1OddOneTwoFourTranslations.delta 0) _ ht
  rw [ha] at ho
  rw [hb] at he
  constructor
  · exact ho
  · change (ThreeOneOddOrderedDispatch.reverseEdges (Terra1OddOneTwoFourTranslations.oddBlock 0)).Sublist _
    rw [← Terra1OddOneTwoFourTranslations.reverse_order 0]
    exact he

/-- The common translation preserves both source canonical sublists at (0,2). -/
theorem row02 : (oddBlock 0 2).Sublist (oddPath 0 2) ∧
    (evenBlock 0 2).Sublist (evenPath 0 2) := by
  have hp : (oddP node).getD 0 0 = (evenP node).getD 1 0 +
      Terra1OddOneTwoFourTranslations.delta 1 := (Terra1OddOneTwoFourTranslations.placement_offsets 1).1
  have hq : (oddQ node).getD 2 0 = (evenQ node).getD 1 0 +
      Terra1OddOneTwoFourTranslations.delta 1 := (Terra1OddOneTwoFourTranslations.placement_offsets 1).2
  have ha : ((evenP node).getD 1 0 + F2Word.sum (oddBottom [Digit.one]) + F2Word.sum (oddRight [Digit.one])) + Terra1OddOneTwoFourTranslations.delta 1 = ((oddP node).getD 0 0 + F2Word.sum (oddBottom [Digit.one]) + F2Word.sum (oddRight [Digit.one])) := by rw [hp]; abel
  have hb : ((evenQ node).getD 1 0) + Terra1OddOneTwoFourTranslations.delta 1 = ((oddQ node).getD 2 0) := by rw [hq]
  have hs : (Terra1EvenOneTwoCompleteDispatcher.oddBlock 1 1).Sublist
      (edgesFrom ((evenP node).getD 1 0 + F2Word.sum (oddBottom [Digit.one]) + F2Word.sum (oddRight [Digit.one])) ((oddBottom [Digit.one]).map Unit4.neg)) := (Terra1EvenOneTwoCompleteDispatcher.canonical_sublists 1 1).1
  have ht : (Terra1EvenOneTwoCompleteDispatcher.evenBlock 1 1).Sublist
      (edgesFrom ((evenQ node).getD 1 0) (evenBottom [])) := (Terra1EvenOneTwoCompleteDispatcher.canonical_sublists 1 1).2
  have ho := translate_sublist _ _ (Terra1OddOneTwoFourTranslations.delta 1) _ hs
  have he := translate_sublist _ _ (Terra1OddOneTwoFourTranslations.delta 1) _ ht
  rw [ha] at ho
  rw [hb] at he
  constructor
  · exact ho
  · change (ThreeOneOddOrderedDispatch.reverseEdges (Terra1OddOneTwoFourTranslations.oddBlock 1)).Sublist _
    rw [← Terra1OddOneTwoFourTranslations.reverse_order 1]
    exact he

/-- The common translation preserves both source canonical sublists at (1,1). -/
theorem row11 : (oddBlock 1 1).Sublist (oddPath 1 1) ∧
    (evenBlock 1 1).Sublist (evenPath 1 1) := by
  have hp : (oddP node).getD 1 0 = (evenP node).getD 2 0 +
      Terra1OddOneTwoFourTranslations.delta 2 := (Terra1OddOneTwoFourTranslations.placement_offsets 2).1
  have hq : (oddQ node).getD 1 0 = (evenQ node).getD 0 0 +
      Terra1OddOneTwoFourTranslations.delta 2 := (Terra1OddOneTwoFourTranslations.placement_offsets 2).2
  have ha : ((evenP node).getD 2 0) + Terra1OddOneTwoFourTranslations.delta 2 = ((oddP node).getD 1 0) := by rw [hp]
  have hb : ((evenQ node).getD 0 0 + F2Word.sum (evenBottom []) + F2Word.sum (evenRight [])) + Terra1OddOneTwoFourTranslations.delta 2 = ((oddQ node).getD 1 0 + F2Word.sum (evenBottom []) + F2Word.sum (evenRight [])) := by rw [hq]; abel
  have hs : (Terra1EvenOneTwoCompleteDispatcher.oddBlock 2 0).Sublist
      (edgesFrom ((evenP node).getD 2 0) (oddBottom [Digit.one])) := (Terra1EvenOneTwoCompleteDispatcher.canonical_sublists 2 0).1
  have ht : (Terra1EvenOneTwoCompleteDispatcher.evenBlock 2 0).Sublist
      (edgesFrom ((evenQ node).getD 0 0 + F2Word.sum (evenBottom []) + F2Word.sum (evenRight [])) ((evenBottom []).map Unit4.neg)) := (Terra1EvenOneTwoCompleteDispatcher.canonical_sublists 2 0).2
  have ho := translate_sublist _ _ (Terra1OddOneTwoFourTranslations.delta 2) _ hs
  have he := translate_sublist _ _ (Terra1OddOneTwoFourTranslations.delta 2) _ ht
  rw [ha] at ho
  rw [hb] at he
  constructor
  · exact ho
  · change (ThreeOneOddOrderedDispatch.reverseEdges (Terra1OddOneTwoFourTranslations.oddBlock 2)).Sublist _
    rw [← Terra1OddOneTwoFourTranslations.reverse_order 2]
    exact he

/-- The common translation preserves both source canonical sublists at (1,3). -/
theorem row13 : (oddBlock 1 3).Sublist (oddPath 1 3) ∧
    (evenBlock 1 3).Sublist (evenPath 1 3) := by
  have hp : (oddP node).getD 1 0 = (evenP node).getD 3 0 +
      Terra1OddOneTwoFourTranslations.delta 3 := (Terra1OddOneTwoFourTranslations.placement_offsets 3).1
  have hq : (oddQ node).getD 3 0 = (evenQ node).getD 1 0 +
      Terra1OddOneTwoFourTranslations.delta 3 := (Terra1OddOneTwoFourTranslations.placement_offsets 3).2
  have ha : ((evenP node).getD 3 0 + F2Word.sum (oddRight [Digit.one])) + Terra1OddOneTwoFourTranslations.delta 3 = ((oddP node).getD 1 0 + F2Word.sum (oddRight [Digit.one])) := by rw [hp]; abel
  have hb : ((evenQ node).getD 1 0 + F2Word.sum (evenBottom [])) + Terra1OddOneTwoFourTranslations.delta 3 = ((oddQ node).getD 3 0 + F2Word.sum (evenBottom [])) := by rw [hq]; abel
  have hs : (Terra1EvenOneTwoCompleteDispatcher.oddBlock 3 1).Sublist
      (edgesFrom ((evenP node).getD 3 0 + F2Word.sum (oddRight [Digit.one])) ((oddRight [Digit.one]).map Unit4.neg)) := (Terra1EvenOneTwoCompleteDispatcher.canonical_sublists 3 1).1
  have ht : (Terra1EvenOneTwoCompleteDispatcher.evenBlock 3 1).Sublist
      (edgesFrom ((evenQ node).getD 1 0 + F2Word.sum (evenBottom [])) (evenRight [])) := (Terra1EvenOneTwoCompleteDispatcher.canonical_sublists 3 1).2
  have ho := translate_sublist _ _ (Terra1OddOneTwoFourTranslations.delta 3) _ hs
  have he := translate_sublist _ _ (Terra1OddOneTwoFourTranslations.delta 3) _ ht
  rw [ha] at ho
  rw [hb] at he
  constructor
  · exact ho
  · change (ThreeOneOddOrderedDispatch.reverseEdges (Terra1OddOneTwoFourTranslations.oddBlock 3)).Sublist _
    rw [← Terra1OddOneTwoFourTranslations.reverse_order 3]
    exact he

/-- The two newly checked physical edges follow the actual top/bottom paths. -/
theorem row03 : (oddBlock 0 3).Sublist (oddPath 0 3) ∧
    (evenBlock 0 3).Sublist (evenPath 0 3) := by
  change (Terra1OddOneTwoRemainingPhysical.sharedOdd 0 3).Sublist
      (edgesFrom ((oddP node).getD 0 0 + F2Word.sum (oddBottom [Digit.one]) +
        F2Word.sum (oddRight [Digit.one])) ((oddBottom [Digit.one]).map Unit4.neg)) ∧
    (Terra1OddOneTwoRemainingPhysical.sharedEven 0 3).Sublist
      (edgesFrom ((oddQ node).getD 3 0) (evenBottom []))
  rw [Terra1OddOneTwoRemainingPhysical.literal_03, Terra1OddOneTwoRemainingPhysical.reverse_03,
    Terra1OddOneTwoRemainingPhysical.p0, Terra1OddOneTwoRemainingPhysical.q3,
    Terra1EvenOneTwoP0Q0.literal_words.1, Terra1EvenOneTwoP0Q0.literal_words.2.1,
    Terra1EvenOneTwoP0Q0.literal_words.2.2.1]
  decide +kernel

/-- The two newly checked physical edges follow the actual bottom/top paths. -/
theorem row10 : (oddBlock 1 0).Sublist (oddPath 1 0) ∧
    (evenBlock 1 0).Sublist (evenPath 1 0) := by
  change (Terra1OddOneTwoRemainingPhysical.sharedOdd 1 0).Sublist
      (edgesFrom ((oddP node).getD 1 0) (oddBottom [Digit.one])) ∧
    (Terra1OddOneTwoRemainingPhysical.sharedEven 1 0).Sublist
      (edgesFrom ((oddQ node).getD 0 0 + F2Word.sum (evenBottom []) + F2Word.sum (evenRight []))
        ((evenBottom []).map Unit4.neg))
  rw [Terra1OddOneTwoRemainingPhysical.literal_10, Terra1OddOneTwoRemainingPhysical.reverse_10,
    Terra1OddOneTwoRemainingPhysical.p1, Terra1OddOneTwoRemainingPhysical.q0,
    Terra1EvenOneTwoP0Q0.literal_words.1, Terra1EvenOneTwoP0Q0.literal_words.2.2.1,
    Terra1EvenOneTwoP0Q0.literal_words.2.2.2]
  decide +kernel

/-- Both actual canonical sides for all indexed physical lists. -/
theorem canonical_sublists (i : Fin 2) (j : Fin 4) :
    (oddBlock i j).Sublist (oddPath i j) ∧ (evenBlock i j).Sublist (evenPath i j) := by
  fin_cases i <;> fin_cases j
  · exact row00
  · change (oddBlock 0 1).Sublist (oddPath 0 1) ∧ (evenBlock 0 1).Sublist (evenPath 0 1)
    rw [empty_rows.1, empty_rows.2.2.1]
    exact ⟨List.nil_sublist _, List.nil_sublist _⟩
  · exact row02
  · exact row03
  · exact row10
  · exact row11
  · change (oddBlock 1 2).Sublist (oddPath 1 2) ∧ (evenBlock 1 2).Sublist (evenPath 1 2)
    rw [empty_rows.2.1, empty_rows.2.2.2]
    exact ⟨List.nil_sublist _, List.nil_sublist _⟩
  · exact row13

/-- Both canonical paths, exact reversal and the two actual physical predicates. -/
theorem ordered_physical_dispatch (i : Fin 2) (j : Fin 4) :
    (oddBlock i j).Sublist (oddPath i j) ∧ (evenBlock i j).Sublist (evenPath i j) ∧
    evenBlock i j = ThreeOneOddOrderedDispatch.reverseEdges (oddBlock i j) ∧
    (∀ e, e ∈ oddBlock i j ↔ e ∈ CellTile.boundaryEdges (oddCells i) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (evenCells j)) ∧
    (∀ e, e ∈ evenBlock i j ↔ e ∈ CellTile.boundaryEdges (evenCells j) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (oddCells i)) :=
  ⟨(canonical_sublists i j).1, (canonical_sublists i j).2, physical_dispatch i j⟩

end FLatticePaper.Tiles.Terra1OddOneTwoOrderedDispatcher
