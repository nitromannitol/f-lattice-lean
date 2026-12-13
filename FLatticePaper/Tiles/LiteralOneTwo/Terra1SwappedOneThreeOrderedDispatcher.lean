import FLatticePaper.Tiles.LiteralOneTwo.Terra1SwappedOneThreePhysicalDispatcher
import FLatticePaper.Tiles.LiteralOneTwo.Terra1SwappedOneThreeP1Q1Ordered

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace FLatticePaper.Tiles.Terra1SwappedOneThreeOrderedDispatcher
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause StandardBoundary BoundaryWalks SurgicalWeak ChildGlue
open BoundaryTransport ThreeOneOddOrderedDispatch
open Terra1EvenOneTwoSwapPlacement Terra1SwappedOneThreePhysicalDispatcher

/-- The actual target even-parent side selected for each source-indexed pair. -/
def targetQPath (i : Fin 4) (j : Fin 2) : List (Site × Site) :=
  let q := (oddQ target).getD (RotationOffsets.evenPToOddQ true i).val 0
  match i.val, j.val with
  | 0, 0 => edgesFrom (q + F2Word.sum (evenBottom [Digit.one]) + F2Word.sum (evenRight [Digit.one]))
      ((evenBottom [Digit.one]).map Unit4.neg)
  | 1, 1 => edgesFrom (q + F2Word.sum (evenRight [Digit.one])) ((evenRight [Digit.one]).map Unit4.neg)
  | 2, 0 => edgesFrom (q + F2Word.sum (evenBottom [Digit.one])) (evenRight [Digit.one])
  | _, _ => edgesFrom q (evenBottom [Digit.one])

/-- The actual target odd-parent side selected for each source-indexed pair. -/
def targetPPath (i : Fin 4) (j : Fin 2) : List (Site × Site) :=
  let p := (oddP target).getD (RotationOffsets.evenQToOddP true j).val 0
  match i.val, j.val with
  | 1, 1 => edgesFrom (p + F2Word.sum (oddBottom [])) (oddRight [])
  | 2, 0 => edgesFrom (p + F2Word.sum (oddRight [])) ((oddRight []).map Unit4.neg)
  | 3, 1 => edgesFrom (p + F2Word.sum (oddBottom []) + F2Word.sum (oddRight []))
      ((oddBottom []).map Unit4.neg)
  | _, _ => edgesFrom p (oddBottom [])

private theorem turn_sublist (xs : List (Site × Site)) (c c' : Site) (w w' : F2Word)
    (h : xs.Sublist (edgesFrom c w)) (ha : rotI c + turnOffset = c')
    (hw : w.map Unit4.mulI = w') :
    (xs.map (transE turnOffset ∘ rotE)).Sublist (edgesFrom c' w') := by
  have h' := OrderedContactRotation.sublist turnOffset c w xs h
  simpa only [ha, hw] using h'

/-- The retained representative target side chart and physical lists. -/
theorem row00 : (targetQBlock 0 0).Sublist (targetQPath 0 0) ∧
    (targetPBlock 0 0).Sublist (targetPPath 0 0) := by
  constructor
  · rw [representative_q]
    exact Terra1SwappedOneThreeP1Q1Ordered.canonical_sublists.1
  · rw [representative_p]
    exact Terra1SwappedOneThreeP1Q1Ordered.canonical_sublists.2

/-- Rotated source-side words and anchors for source index pair (1,1). -/
theorem row11 : (targetQBlock 1 1).Sublist (targetQPath 1 1) ∧
    (targetPBlock 1 1).Sublist (targetPPath 1 1) := by
  have hq : (Terra1EvenOneTwoCompleteDispatcher.oddBlock 1 1).Sublist
      (edgesFrom ((evenP source).getD 1 0 + F2Word.sum (oddBottom [Digit.one]) + F2Word.sum (oddRight [Digit.one])) ((oddBottom [Digit.one]).map Unit4.neg)) :=
    (Terra1EvenOneTwoCompleteDispatcher.canonical_sublists 1 1).1
  have hp : (Terra1EvenOneTwoCompleteDispatcher.evenBlock 1 1).Sublist
      (edgesFrom ((evenQ source).getD 1 0) (evenBottom [])) :=
    (Terra1EvenOneTwoCompleteDispatcher.canonical_sublists 1 1).2
  have hqa : rotI ((evenP source).getD 1 0 + F2Word.sum (oddBottom [Digit.one]) + F2Word.sum (oddRight [Digit.one])) + turnOffset = ((oddQ target).getD (RotationOffsets.evenPToOddQ true (1 : Fin 4)).val 0 + F2Word.sum (evenRight [Digit.one])) := by decide +kernel
  have hqw : ((oddBottom [Digit.one]).map Unit4.neg).map Unit4.mulI = ((evenRight [Digit.one]).map Unit4.neg) := by decide +kernel
  have hpa : rotI ((evenQ source).getD 1 0) + turnOffset = ((oddP target).getD (RotationOffsets.evenQToOddP true (1 : Fin 2)).val 0 + F2Word.sum (oddBottom [])) := by decide +kernel
  have hpw : (evenBottom []).map Unit4.mulI = (oddRight []) := by decide +kernel
  exact ⟨turn_sublist _ _ _ _ _ hq hqa hqw, turn_sublist _ _ _ _ _ hp hpa hpw⟩

/-- Rotated source-side words and anchors for source index pair (2,0). -/
theorem row20 : (targetQBlock 2 0).Sublist (targetQPath 2 0) ∧
    (targetPBlock 2 0).Sublist (targetPPath 2 0) := by
  have hq : (Terra1EvenOneTwoCompleteDispatcher.oddBlock 2 0).Sublist
      (edgesFrom ((evenP source).getD 2 0) (oddBottom [Digit.one])) :=
    (Terra1EvenOneTwoCompleteDispatcher.canonical_sublists 2 0).1
  have hp : (Terra1EvenOneTwoCompleteDispatcher.evenBlock 2 0).Sublist
      (edgesFrom ((evenQ source).getD 0 0 + F2Word.sum (evenBottom []) + F2Word.sum (evenRight [])) ((evenBottom []).map Unit4.neg)) :=
    (Terra1EvenOneTwoCompleteDispatcher.canonical_sublists 2 0).2
  have hqa : rotI ((evenP source).getD 2 0) + turnOffset = ((oddQ target).getD (RotationOffsets.evenPToOddQ true (2 : Fin 4)).val 0 + F2Word.sum (evenBottom [Digit.one])) := by decide +kernel
  have hqw : (oddBottom [Digit.one]).map Unit4.mulI = (evenRight [Digit.one]) := by decide +kernel
  have hpa : rotI ((evenQ source).getD 0 0 + F2Word.sum (evenBottom []) + F2Word.sum (evenRight [])) + turnOffset = ((oddP target).getD (RotationOffsets.evenQToOddP true (0 : Fin 2)).val 0 + F2Word.sum (oddRight [])) := by decide +kernel
  have hpw : ((evenBottom []).map Unit4.neg).map Unit4.mulI = ((oddRight []).map Unit4.neg) := by decide +kernel
  exact ⟨turn_sublist _ _ _ _ _ hq hqa hqw, turn_sublist _ _ _ _ _ hp hpa hpw⟩

/-- Rotated source-side words and anchors for source index pair (3,1). -/
theorem row31 : (targetQBlock 3 1).Sublist (targetQPath 3 1) ∧
    (targetPBlock 3 1).Sublist (targetPPath 3 1) := by
  have hq : (Terra1EvenOneTwoCompleteDispatcher.oddBlock 3 1).Sublist
      (edgesFrom ((evenP source).getD 3 0 + F2Word.sum (oddRight [Digit.one])) ((oddRight [Digit.one]).map Unit4.neg)) :=
    (Terra1EvenOneTwoCompleteDispatcher.canonical_sublists 3 1).1
  have hp : (Terra1EvenOneTwoCompleteDispatcher.evenBlock 3 1).Sublist
      (edgesFrom ((evenQ source).getD 1 0 + F2Word.sum (evenBottom [])) (evenRight [])) :=
    (Terra1EvenOneTwoCompleteDispatcher.canonical_sublists 3 1).2
  have hqa : rotI ((evenP source).getD 3 0 + F2Word.sum (oddRight [Digit.one])) + turnOffset = ((oddQ target).getD (RotationOffsets.evenPToOddQ true (3 : Fin 4)).val 0) := by decide +kernel
  have hqw : ((oddRight [Digit.one]).map Unit4.neg).map Unit4.mulI = (evenBottom [Digit.one]) := by decide +kernel
  have hpa : rotI ((evenQ source).getD 1 0 + F2Word.sum (evenBottom [])) + turnOffset = ((oddP target).getD (RotationOffsets.evenQToOddP true (1 : Fin 2)).val 0 + F2Word.sum (oddBottom []) + F2Word.sum (oddRight [])) := by decide +kernel
  have hpw : (evenRight []).map Unit4.mulI = ((oddBottom []).map Unit4.neg) := by decide +kernel
  exact ⟨turn_sublist _ _ _ _ _ hq hqa hqw, turn_sublist _ _ _ _ _ hp hpa hpw⟩

/-- Every source-indexed target pair has both physical lists on the actual target sides. -/
theorem canonical_sublists (i : Fin 4) (j : Fin 2) :
    (targetQBlock i j).Sublist (targetQPath i j) ∧
    (targetPBlock i j).Sublist (targetPPath i j) := by
  fin_cases i <;> fin_cases j
  · exact row00
  · simp [targetQBlock, targetPBlock, Terra1EvenOneTwoCompleteDispatcher.oddBlock,
      Terra1EvenOneTwoCompleteDispatcher.evenBlock, reverseEdges]
  · simp [targetQBlock, targetPBlock, Terra1EvenOneTwoCompleteDispatcher.oddBlock,
      Terra1EvenOneTwoCompleteDispatcher.evenBlock, reverseEdges]
  · exact row11
  · exact row20
  · simp [targetQBlock, targetPBlock, Terra1EvenOneTwoCompleteDispatcher.oddBlock,
      Terra1EvenOneTwoCompleteDispatcher.evenBlock, reverseEdges]
  · simp [targetQBlock, targetPBlock, Terra1EvenOneTwoCompleteDispatcher.oddBlock,
      Terra1EvenOneTwoCompleteDispatcher.evenBlock, reverseEdges]
  · exact row31

/-- Both canonical sides, reversal and both actual physical membership predicates. -/
theorem ordered_physical_dispatch (i : Fin 4) (j : Fin 2) :
    (targetQBlock i j).Sublist (targetQPath i j) ∧
    (targetPBlock i j).Sublist (targetPPath i j) ∧
    targetPBlock i j = reverseEdges (targetQBlock i j) ∧
    (∀ e, e ∈ targetQBlock i j ↔ e ∈ (targetQCells i).boundaryEdges ∧
      (e.2,e.1) ∈ (targetPCells j).boundaryEdges) ∧
    (∀ e, e ∈ targetPBlock i j ↔ e ∈ (targetPCells j).boundaryEdges ∧
      (e.2,e.1) ∈ (targetQCells i).boundaryEdges) :=
  ⟨(canonical_sublists i j).1, (canonical_sublists i j).2, physical_dispatch i j⟩

end FLatticePaper.Tiles.Terra1SwappedOneThreeOrderedDispatcher
