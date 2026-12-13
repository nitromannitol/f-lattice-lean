import FLatticePaper.Tiles.LiteralOneOne.Terra1EvenOneOnePhysicalDispatcher

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace FLatticePaper.Tiles.Terra1EvenOneOneOrderedDispatcher
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause StandardBoundary BoundaryWalks SurgicalWeak ChildGlue
open BoundaryTransport ThreeOneOddOrderedDispatch
open Terra1OneOneSwapAllPlacements Terra1EvenOneOnePhysicalDispatcher

/-- Actual target even-parent Q side for each source-indexed pair. -/
def targetQPath (i : Fin 2) (j : Fin 4) : List (Site × Site) :=
  let q := (evenQ source).getD (RotationOffsets.oddPToEvenQ false i).val 0
  match i.val, j.val with
  | 0, 2 | 0, 3 => edgesFrom (q + F2Word.sum (evenRight parent)) ((evenRight parent).map Unit4.neg)
  | 1, 0 | 1, 1 => edgesFrom (q + F2Word.sum (evenBottom parent)) (evenRight parent)
  | 1, 2 => edgesFrom (q + F2Word.sum (evenBottom parent) + F2Word.sum (evenRight parent))
      ((evenBottom parent).map Unit4.neg)
  | _, _ => edgesFrom q (evenBottom parent)

/-- Actual target odd-parent P side for each source-indexed pair. -/
def targetPPath (i : Fin 2) (j : Fin 4) : List (Site × Site) :=
  let p := (evenP source).getD (RotationOffsets.oddQToEvenP false j).val 0
  match i.val, j.val with
  | 0, 1 => edgesFrom (p + F2Word.sum (oddBottom parent) + F2Word.sum (oddRight parent))
      ((oddBottom parent).map Unit4.neg)
  | 0, 2 | 0, 3 => edgesFrom (p + F2Word.sum (oddBottom parent)) (oddRight parent)
  | 1, 0 | 1, 1 => edgesFrom (p + F2Word.sum (oddRight parent)) ((oddRight parent).map Unit4.neg)
  | _, _ => edgesFrom p (oddBottom parent)

private theorem turn_sublist (xs : List (Site × Site)) (c c' : Site) (w w' : F2Word)
    (h : xs.Sublist (edgesFrom c w)) (ha : rotI c + turnOffset = c')
    (hw : w.map Unit4.mulI = w') :
    (xs.map (transE turnOffset ∘ rotE)).Sublist (edgesFrom c' w') := by
  have h' := OrderedContactRotation.sublist turnOffset c w xs h
  simpa only [ha, hw] using h'

/-- Actual turned source sides for source index pair (0,1). -/
theorem row01 : (targetQBlock 0 1).Sublist (targetQPath 0 1) ∧
    (targetPBlock 0 1).Sublist (targetPPath 0 1) := by
  have hq : (Terra1OneOneCompleteDispatcher.oddBlock 0 1).Sublist
      (edgesFrom ((oddP source).getD 0 0 + F2Word.sum (oddRight parent)) ((oddRight parent).map Unit4.neg)) :=
    (Terra1OneOneCompleteDispatcher.canonical_sublists 0 1).1
  have hp : (Terra1OneOneCompleteDispatcher.evenBlock 0 1).Sublist
      (edgesFrom ((oddQ source).getD 1 0 + F2Word.sum (evenBottom parent)) (evenRight parent)) :=
    (Terra1OneOneCompleteDispatcher.canonical_sublists 0 1).2
  have hqa : rotI ((oddP source).getD 0 0 + F2Word.sum (oddRight parent)) + turnOffset = ((evenQ source).getD (RotationOffsets.oddPToEvenQ false (0 : Fin 2)).val 0) := by decide +kernel
  have hqw : ((oddRight parent).map Unit4.neg).map Unit4.mulI = (evenBottom parent) := by decide +kernel
  have hpa : rotI ((oddQ source).getD 1 0 + F2Word.sum (evenBottom parent)) + turnOffset = ((evenP source).getD (RotationOffsets.oddQToEvenP false (1 : Fin 4)).val 0 + F2Word.sum (oddBottom parent) + F2Word.sum (oddRight parent)) := by decide +kernel
  have hpw : (evenRight parent).map Unit4.mulI = ((oddBottom parent).map Unit4.neg) := by decide +kernel
  exact ⟨turn_sublist _ _ _ _ _ hq hqa hqw, turn_sublist _ _ _ _ _ hp hpa hpw⟩

/-- Actual turned source sides for source index pair (0,2). -/
theorem row02 : (targetQBlock 0 2).Sublist (targetQPath 0 2) ∧
    (targetPBlock 0 2).Sublist (targetPPath 0 2) := by
  have hq : (Terra1OneOneCompleteDispatcher.oddBlock 0 2).Sublist
      (edgesFrom ((oddP source).getD 0 0 + F2Word.sum (oddBottom parent) + F2Word.sum (oddRight parent)) ((oddBottom parent).map Unit4.neg)) :=
    (Terra1OneOneCompleteDispatcher.canonical_sublists 0 2).1
  have hp : (Terra1OneOneCompleteDispatcher.evenBlock 0 2).Sublist
      (edgesFrom ((oddQ source).getD 2 0) (evenBottom parent)) :=
    (Terra1OneOneCompleteDispatcher.canonical_sublists 0 2).2
  have hqa : rotI ((oddP source).getD 0 0 + F2Word.sum (oddBottom parent) + F2Word.sum (oddRight parent)) + turnOffset = ((evenQ source).getD (RotationOffsets.oddPToEvenQ false (0 : Fin 2)).val 0 + F2Word.sum (evenRight parent)) := by decide +kernel
  have hqw : ((oddBottom parent).map Unit4.neg).map Unit4.mulI = ((evenRight parent).map Unit4.neg) := by decide +kernel
  have hpa : rotI ((oddQ source).getD 2 0) + turnOffset = ((evenP source).getD (RotationOffsets.oddQToEvenP false (2 : Fin 4)).val 0 + F2Word.sum (oddBottom parent)) := by decide +kernel
  have hpw : (evenBottom parent).map Unit4.mulI = (oddRight parent) := by decide +kernel
  exact ⟨turn_sublist _ _ _ _ _ hq hqa hqw, turn_sublist _ _ _ _ _ hp hpa hpw⟩

/-- Actual turned source sides for source index pair (0,3). -/
theorem row03 : (targetQBlock 0 3).Sublist (targetQPath 0 3) ∧
    (targetPBlock 0 3).Sublist (targetPPath 0 3) := by
  have hq : (Terra1OneOneCompleteDispatcher.oddBlock 0 3).Sublist
      (edgesFrom ((oddP source).getD 0 0 + F2Word.sum (oddBottom parent) + F2Word.sum (oddRight parent)) ((oddBottom parent).map Unit4.neg)) :=
    (Terra1OneOneCompleteDispatcher.canonical_sublists 0 3).1
  have hp : (Terra1OneOneCompleteDispatcher.evenBlock 0 3).Sublist
      (edgesFrom ((oddQ source).getD 3 0) (evenBottom parent)) :=
    (Terra1OneOneCompleteDispatcher.canonical_sublists 0 3).2
  have hqa : rotI ((oddP source).getD 0 0 + F2Word.sum (oddBottom parent) + F2Word.sum (oddRight parent)) + turnOffset = ((evenQ source).getD (RotationOffsets.oddPToEvenQ false (0 : Fin 2)).val 0 + F2Word.sum (evenRight parent)) := by decide +kernel
  have hqw : ((oddBottom parent).map Unit4.neg).map Unit4.mulI = ((evenRight parent).map Unit4.neg) := by decide +kernel
  have hpa : rotI ((oddQ source).getD 3 0) + turnOffset = ((evenP source).getD (RotationOffsets.oddQToEvenP false (3 : Fin 4)).val 0 + F2Word.sum (oddBottom parent)) := by decide +kernel
  have hpw : (evenBottom parent).map Unit4.mulI = (oddRight parent) := by decide +kernel
  exact ⟨turn_sublist _ _ _ _ _ hq hqa hqw, turn_sublist _ _ _ _ _ hp hpa hpw⟩

/-- Actual turned source sides for source index pair (1,0). -/
theorem row10 : (targetQBlock 1 0).Sublist (targetQPath 1 0) ∧
    (targetPBlock 1 0).Sublist (targetPPath 1 0) := by
  have hq : (Terra1OneOneCompleteDispatcher.oddBlock 1 0).Sublist
      (edgesFrom ((oddP source).getD 1 0) (oddBottom parent)) :=
    (Terra1OneOneCompleteDispatcher.canonical_sublists 1 0).1
  have hp : (Terra1OneOneCompleteDispatcher.evenBlock 1 0).Sublist
      (edgesFrom ((oddQ source).getD 0 0 + F2Word.sum (evenBottom parent) + F2Word.sum (evenRight parent)) ((evenBottom parent).map Unit4.neg)) :=
    (Terra1OneOneCompleteDispatcher.canonical_sublists 1 0).2
  have hqa : rotI ((oddP source).getD 1 0) + turnOffset = ((evenQ source).getD (RotationOffsets.oddPToEvenQ false (1 : Fin 2)).val 0 + F2Word.sum (evenBottom parent)) := by decide +kernel
  have hqw : (oddBottom parent).map Unit4.mulI = (evenRight parent) := by decide +kernel
  have hpa : rotI ((oddQ source).getD 0 0 + F2Word.sum (evenBottom parent) + F2Word.sum (evenRight parent)) + turnOffset = ((evenP source).getD (RotationOffsets.oddQToEvenP false (0 : Fin 4)).val 0 + F2Word.sum (oddRight parent)) := by decide +kernel
  have hpw : ((evenBottom parent).map Unit4.neg).map Unit4.mulI = ((oddRight parent).map Unit4.neg) := by decide +kernel
  exact ⟨turn_sublist _ _ _ _ _ hq hqa hqw, turn_sublist _ _ _ _ _ hp hpa hpw⟩

/-- Actual turned source sides for source index pair (1,1). -/
theorem row11 : (targetQBlock 1 1).Sublist (targetQPath 1 1) ∧
    (targetPBlock 1 1).Sublist (targetPPath 1 1) := by
  have hq : (Terra1OneOneCompleteDispatcher.oddBlock 1 1).Sublist
      (edgesFrom ((oddP source).getD 1 0) (oddBottom parent)) :=
    (Terra1OneOneCompleteDispatcher.canonical_sublists 1 1).1
  have hp : (Terra1OneOneCompleteDispatcher.evenBlock 1 1).Sublist
      (edgesFrom ((oddQ source).getD 1 0 + F2Word.sum (evenBottom parent) + F2Word.sum (evenRight parent)) ((evenBottom parent).map Unit4.neg)) :=
    (Terra1OneOneCompleteDispatcher.canonical_sublists 1 1).2
  have hqa : rotI ((oddP source).getD 1 0) + turnOffset = ((evenQ source).getD (RotationOffsets.oddPToEvenQ false (1 : Fin 2)).val 0 + F2Word.sum (evenBottom parent)) := by decide +kernel
  have hqw : (oddBottom parent).map Unit4.mulI = (evenRight parent) := by decide +kernel
  have hpa : rotI ((oddQ source).getD 1 0 + F2Word.sum (evenBottom parent) + F2Word.sum (evenRight parent)) + turnOffset = ((evenP source).getD (RotationOffsets.oddQToEvenP false (1 : Fin 4)).val 0 + F2Word.sum (oddRight parent)) := by decide +kernel
  have hpw : ((evenBottom parent).map Unit4.neg).map Unit4.mulI = ((oddRight parent).map Unit4.neg) := by decide +kernel
  exact ⟨turn_sublist _ _ _ _ _ hq hqa hqw, turn_sublist _ _ _ _ _ hp hpa hpw⟩

/-- Actual turned source sides for source index pair (1,2). -/
theorem row12 : (targetQBlock 1 2).Sublist (targetQPath 1 2) ∧
    (targetPBlock 1 2).Sublist (targetPPath 1 2) := by
  have hq : (Terra1OneOneCompleteDispatcher.oddBlock 1 2).Sublist
      (edgesFrom ((oddP source).getD 1 0 + F2Word.sum (oddBottom parent)) (oddRight parent)) :=
    (Terra1OneOneCompleteDispatcher.canonical_sublists 1 2).1
  have hp : (Terra1OneOneCompleteDispatcher.evenBlock 1 2).Sublist
      (edgesFrom ((oddQ source).getD 2 0 + F2Word.sum (evenRight parent)) ((evenRight parent).map Unit4.neg)) :=
    (Terra1OneOneCompleteDispatcher.canonical_sublists 1 2).2
  have hqa : rotI ((oddP source).getD 1 0 + F2Word.sum (oddBottom parent)) + turnOffset = ((evenQ source).getD (RotationOffsets.oddPToEvenQ false (1 : Fin 2)).val 0 + F2Word.sum (evenBottom parent) + F2Word.sum (evenRight parent)) := by decide +kernel
  have hqw : (oddRight parent).map Unit4.mulI = ((evenBottom parent).map Unit4.neg) := by decide +kernel
  have hpa : rotI ((oddQ source).getD 2 0 + F2Word.sum (evenRight parent)) + turnOffset = ((evenP source).getD (RotationOffsets.oddQToEvenP false (2 : Fin 4)).val 0) := by decide +kernel
  have hpw : ((evenRight parent).map Unit4.neg).map Unit4.mulI = (oddBottom parent) := by decide +kernel
  exact ⟨turn_sublist _ _ _ _ _ hq hqa hqw, turn_sublist _ _ _ _ _ hp hpa hpw⟩

/-- All eight physical lists lie on their actual indexed canonical sides. -/
theorem canonical_sublists (i : Fin 2) (j : Fin 4) :
    (targetQBlock i j).Sublist (targetQPath i j) ∧
    (targetPBlock i j).Sublist (targetPPath i j) := by
  fin_cases i <;> fin_cases j
  · simp [targetQBlock, targetPBlock, Terra1OneOneCompleteDispatcher.oddBlock,
      Terra1OneOneCompleteDispatcher.evenBlock, reverseEdges]
  · exact row01
  · exact row02
  · exact row03
  · exact row10
  · exact row11
  · exact row12
  · simp [targetQBlock, targetPBlock, Terra1OneOneCompleteDispatcher.oddBlock,
      Terra1OneOneCompleteDispatcher.evenBlock, reverseEdges]

/-- Both actual sides, exact reversal and both target physical membership predicates. -/
theorem ordered_physical_dispatch (i : Fin 2) (j : Fin 4) :
    (targetQBlock i j).Sublist (targetQPath i j) ∧
    (targetPBlock i j).Sublist (targetPPath i j) ∧
    targetPBlock i j = reverseEdges (targetQBlock i j) ∧
    (∀ e, e ∈ targetQBlock i j ↔ e ∈ (targetQCells i).boundaryEdges ∧
      (e.2,e.1) ∈ (targetPCells j).boundaryEdges) ∧
    (∀ e, e ∈ targetPBlock i j ↔ e ∈ (targetPCells j).boundaryEdges ∧
      (e.2,e.1) ∈ (targetQCells i).boundaryEdges) :=
  ⟨(canonical_sublists i j).1, (canonical_sublists i j).2, physical_dispatch i j⟩

end FLatticePaper.Tiles.Terra1EvenOneOneOrderedDispatcher
