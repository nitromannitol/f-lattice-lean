import FLatticePaper.Tiles.LiteralOneTwo.Terra1OddOneTwoOrderedDispatcher
import FLatticePaper.Tiles.LiteralOneTwo.Terra1EvenOneThreePhysicalDispatcher

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace FLatticePaper.Tiles.Terra1EvenOneThreeOrderedDispatcher
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause StandardBoundary BoundaryWalks SurgicalWeak ChildGlue
open BoundaryTransport ThreeOneOddOrderedDispatch Terra1OddOneTwoSwapAllPlacements
open Terra1EvenOneThreePhysicalDispatcher

def targetPPath (p : Fin 4) (q : Fin 2) : List (Site × Site) :=
  let x := (evenP target).getD p.val 0
  match p.val, q.val with
  | 0, 0 | 1, 0 => edgesFrom (x + F2Word.sum (oddBottom [])) (oddRight [])
  | 1, 1 => edgesFrom (x + F2Word.sum (oddBottom []) + F2Word.sum (oddRight [])) ((oddBottom []).map Unit4.neg)
  | 2, 1 | 3, 1 => edgesFrom (x + F2Word.sum (oddRight [])) ((oddRight []).map Unit4.neg)
  | _, _ => edgesFrom x (oddBottom [])

def targetQPath (p : Fin 4) (q : Fin 2) : List (Site × Site) :=
  let x := (evenQ target).getD q.val 0
  match p.val, q.val with
  | 0, 0 | 1, 0 => edgesFrom (x + F2Word.sum (evenRight [Digit.one])) ((evenRight [Digit.one]).map Unit4.neg)
  | 2, 0 => edgesFrom (x + F2Word.sum (evenBottom [Digit.one]) + F2Word.sum (evenRight [Digit.one])) ((evenBottom [Digit.one]).map Unit4.neg)
  | 2, 1 | 3, 1 => edgesFrom (x + F2Word.sum (evenBottom [Digit.one])) (evenRight [Digit.one])
  | _, _ => edgesFrom x (evenBottom [Digit.one])

private theorem turn_sublist (xs : List (Site × Site)) (c c' : Site) (w w' : F2Word)
    (h : xs.Sublist (edgesFrom c w)) (ha : rotI c + turnOffset = c')
    (hw : w.map Unit4.mulI = w') :
    (xs.map (transE turnOffset ∘ rotE)).Sublist (edgesFrom c' w') := by
  have h' := OrderedContactRotation.sublist turnOffset c w xs h
  simpa only [ha, hw] using h'

theorem literal_anchors :
    (evenP target).getD 0 0 + F2Word.sum (oddBottom []) = (4,1) ∧
    (evenP target).getD 1 0 + F2Word.sum (oddBottom []) = (3,4) ∧
    (evenP target).getD 1 0 + F2Word.sum (oddBottom []) + F2Word.sum (oddRight []) = (3,7) ∧
    (evenP target).getD 2 0 = (3,13) ∧
    (evenP target).getD 2 0 + F2Word.sum (oddRight []) = (3,16) ∧
    (evenP target).getD 3 0 + F2Word.sum (oddRight []) = (2,19) ∧
    (evenQ target).getD 0 0 + F2Word.sum (evenRight [Digit.one]) = (1,12) ∧
    (evenQ target).getD 1 0 = (-2,6) ∧
    (evenQ target).getD 0 0 + F2Word.sum (evenBottom [Digit.one]) + F2Word.sum (evenRight [Digit.one]) = (8,14) ∧
    (evenQ target).getD 1 0 + F2Word.sum (evenBottom [Digit.one]) = (5,8) := by decide +kernel

theorem row00 : (targetPBlock 0 0).Sublist (targetPPath 0 0) ∧
    (targetQBlock 0 0).Sublist (targetQPath 0 0) := by
  have hp : (Terra1OddOneTwoPhysicalDispatcher.evenBlock 0 2).Sublist (edgesFrom ((oddQ source).getD 2 0) (evenBottom [])) :=
    (Terra1OddOneTwoOrderedDispatcher.canonical_sublists 0 2).2
  have hq : (Terra1OddOneTwoPhysicalDispatcher.oddBlock 0 2).Sublist (edgesFrom ((oddP source).getD 0 0 + F2Word.sum (oddBottom [Digit.one]) + F2Word.sum (oddRight [Digit.one])) ((oddBottom [Digit.one]).map Unit4.neg)) :=
    (Terra1OddOneTwoOrderedDispatcher.canonical_sublists 0 2).1
  have hpa : rotI ((oddQ source).getD 2 0) + turnOffset = ((evenP target).getD 0 0 + F2Word.sum (oddBottom [])) := by decide +kernel
  have hpw : (evenBottom []).map Unit4.mulI = (oddRight []) := by decide +kernel
  have hqa : rotI ((oddP source).getD 0 0 + F2Word.sum (oddBottom [Digit.one]) + F2Word.sum (oddRight [Digit.one])) + turnOffset = ((evenQ target).getD 0 0 + F2Word.sum (evenRight [Digit.one])) := by decide +kernel
  have hqw : ((oddBottom [Digit.one]).map Unit4.neg).map Unit4.mulI = ((evenRight [Digit.one]).map Unit4.neg) := by decide +kernel
  exact ⟨turn_sublist _ _ _ _ _ hp hpa hpw, turn_sublist _ _ _ _ _ hq hqa hqw⟩

theorem row10 : (targetPBlock 1 0).Sublist (targetPPath 1 0) ∧
    (targetQBlock 1 0).Sublist (targetQPath 1 0) := by
  have hp : (Terra1OddOneTwoPhysicalDispatcher.evenBlock 0 3).Sublist (edgesFrom ((oddQ source).getD 3 0) (evenBottom [])) :=
    (Terra1OddOneTwoOrderedDispatcher.canonical_sublists 0 3).2
  have hq : (Terra1OddOneTwoPhysicalDispatcher.oddBlock 0 3).Sublist (edgesFrom ((oddP source).getD 0 0 + F2Word.sum (oddBottom [Digit.one]) + F2Word.sum (oddRight [Digit.one])) ((oddBottom [Digit.one]).map Unit4.neg)) :=
    (Terra1OddOneTwoOrderedDispatcher.canonical_sublists 0 3).1
  have hpa : rotI ((oddQ source).getD 3 0) + turnOffset = ((evenP target).getD 1 0 + F2Word.sum (oddBottom [])) := by decide +kernel
  have hpw : (evenBottom []).map Unit4.mulI = (oddRight []) := by decide +kernel
  have hqa : rotI ((oddP source).getD 0 0 + F2Word.sum (oddBottom [Digit.one]) + F2Word.sum (oddRight [Digit.one])) + turnOffset = ((evenQ target).getD 0 0 + F2Word.sum (evenRight [Digit.one])) := by decide +kernel
  have hqw : ((oddBottom [Digit.one]).map Unit4.neg).map Unit4.mulI = ((evenRight [Digit.one]).map Unit4.neg) := by decide +kernel
  exact ⟨turn_sublist _ _ _ _ _ hp hpa hpw, turn_sublist _ _ _ _ _ hq hqa hqw⟩

theorem row11 : (targetPBlock 1 1).Sublist (targetPPath 1 1) ∧
    (targetQBlock 1 1).Sublist (targetQPath 1 1) := by
  have hp : (Terra1OddOneTwoPhysicalDispatcher.evenBlock 1 3).Sublist (edgesFrom ((oddQ source).getD 3 0 + F2Word.sum (evenBottom [])) (evenRight [])) :=
    (Terra1OddOneTwoOrderedDispatcher.canonical_sublists 1 3).2
  have hq : (Terra1OddOneTwoPhysicalDispatcher.oddBlock 1 3).Sublist (edgesFrom ((oddP source).getD 1 0 + F2Word.sum (oddRight [Digit.one])) ((oddRight [Digit.one]).map Unit4.neg)) :=
    (Terra1OddOneTwoOrderedDispatcher.canonical_sublists 1 3).1
  have hpa : rotI ((oddQ source).getD 3 0 + F2Word.sum (evenBottom [])) + turnOffset = ((evenP target).getD 1 0 + F2Word.sum (oddBottom []) + F2Word.sum (oddRight [])) := by decide +kernel
  have hpw : (evenRight []).map Unit4.mulI = ((oddBottom []).map Unit4.neg) := by decide +kernel
  have hqa : rotI ((oddP source).getD 1 0 + F2Word.sum (oddRight [Digit.one])) + turnOffset = ((evenQ target).getD 1 0) := by decide +kernel
  have hqw : ((oddRight [Digit.one]).map Unit4.neg).map Unit4.mulI = (evenBottom [Digit.one]) := by decide +kernel
  exact ⟨turn_sublist _ _ _ _ _ hp hpa hpw, turn_sublist _ _ _ _ _ hq hqa hqw⟩

theorem row20 : (targetPBlock 2 0).Sublist (targetPPath 2 0) ∧
    (targetQBlock 2 0).Sublist (targetQPath 2 0) := by
  have hp : (Terra1OddOneTwoPhysicalDispatcher.evenBlock 0 0).Sublist (edgesFrom ((oddQ source).getD 0 0 + F2Word.sum (evenRight [])) ((evenRight []).map Unit4.neg)) :=
    (Terra1OddOneTwoOrderedDispatcher.canonical_sublists 0 0).2
  have hq : (Terra1OddOneTwoPhysicalDispatcher.oddBlock 0 0).Sublist (edgesFrom ((oddP source).getD 0 0 + F2Word.sum (oddBottom [Digit.one])) (oddRight [Digit.one])) :=
    (Terra1OddOneTwoOrderedDispatcher.canonical_sublists 0 0).1
  have hpa : rotI ((oddQ source).getD 0 0 + F2Word.sum (evenRight [])) + turnOffset = ((evenP target).getD 2 0) := by decide +kernel
  have hpw : ((evenRight []).map Unit4.neg).map Unit4.mulI = (oddBottom []) := by decide +kernel
  have hqa : rotI ((oddP source).getD 0 0 + F2Word.sum (oddBottom [Digit.one])) + turnOffset = ((evenQ target).getD 0 0 + F2Word.sum (evenBottom [Digit.one]) + F2Word.sum (evenRight [Digit.one])) := by decide +kernel
  have hqw : (oddRight [Digit.one]).map Unit4.mulI = ((evenBottom [Digit.one]).map Unit4.neg) := by decide +kernel
  exact ⟨turn_sublist _ _ _ _ _ hp hpa hpw, turn_sublist _ _ _ _ _ hq hqa hqw⟩

theorem row21 : (targetPBlock 2 1).Sublist (targetPPath 2 1) ∧
    (targetQBlock 2 1).Sublist (targetQPath 2 1) := by
  have hp : (Terra1OddOneTwoPhysicalDispatcher.evenBlock 1 0).Sublist (edgesFrom ((oddQ source).getD 0 0 + F2Word.sum (evenBottom []) + F2Word.sum (evenRight [])) ((evenBottom []).map Unit4.neg)) :=
    (Terra1OddOneTwoOrderedDispatcher.canonical_sublists 1 0).2
  have hq : (Terra1OddOneTwoPhysicalDispatcher.oddBlock 1 0).Sublist (edgesFrom ((oddP source).getD 1 0) (oddBottom [Digit.one])) :=
    (Terra1OddOneTwoOrderedDispatcher.canonical_sublists 1 0).1
  have hpa : rotI ((oddQ source).getD 0 0 + F2Word.sum (evenBottom []) + F2Word.sum (evenRight [])) + turnOffset = ((evenP target).getD 2 0 + F2Word.sum (oddRight [])) := by decide +kernel
  have hpw : ((evenBottom []).map Unit4.neg).map Unit4.mulI = ((oddRight []).map Unit4.neg) := by decide +kernel
  have hqa : rotI ((oddP source).getD 1 0) + turnOffset = ((evenQ target).getD 1 0 + F2Word.sum (evenBottom [Digit.one])) := by decide +kernel
  have hqw : (oddBottom [Digit.one]).map Unit4.mulI = (evenRight [Digit.one]) := by decide +kernel
  exact ⟨turn_sublist _ _ _ _ _ hp hpa hpw, turn_sublist _ _ _ _ _ hq hqa hqw⟩

theorem row31 : (targetPBlock 3 1).Sublist (targetPPath 3 1) ∧
    (targetQBlock 3 1).Sublist (targetQPath 3 1) := by
  have hp : (Terra1OddOneTwoPhysicalDispatcher.evenBlock 1 1).Sublist (edgesFrom ((oddQ source).getD 1 0 + F2Word.sum (evenBottom []) + F2Word.sum (evenRight [])) ((evenBottom []).map Unit4.neg)) :=
    (Terra1OddOneTwoOrderedDispatcher.canonical_sublists 1 1).2
  have hq : (Terra1OddOneTwoPhysicalDispatcher.oddBlock 1 1).Sublist (edgesFrom ((oddP source).getD 1 0) (oddBottom [Digit.one])) :=
    (Terra1OddOneTwoOrderedDispatcher.canonical_sublists 1 1).1
  have hpa : rotI ((oddQ source).getD 1 0 + F2Word.sum (evenBottom []) + F2Word.sum (evenRight [])) + turnOffset = ((evenP target).getD 3 0 + F2Word.sum (oddRight [])) := by decide +kernel
  have hpw : ((evenBottom []).map Unit4.neg).map Unit4.mulI = ((oddRight []).map Unit4.neg) := by decide +kernel
  have hqa : rotI ((oddP source).getD 1 0) + turnOffset = ((evenQ target).getD 1 0 + F2Word.sum (evenBottom [Digit.one])) := by decide +kernel
  have hqw : (oddBottom [Digit.one]).map Unit4.mulI = (evenRight [Digit.one]) := by decide +kernel
  exact ⟨turn_sublist _ _ _ _ _ hp hpa hpw, turn_sublist _ _ _ _ _ hq hqa hqw⟩

theorem canonical_sublists (p : Fin 4) (q : Fin 2) :
    (targetPBlock p q).Sublist (targetPPath p q) ∧
    (targetQBlock p q).Sublist (targetQPath p q) := by
  fin_cases p <;> fin_cases q
  · exact row00
  · change (targetPBlock 0 1).Sublist _ ∧ (targetQBlock 0 1).Sublist _
    rw [Terra1EvenOneThreePhysicalDispatcher.empty_rows.2.2.1,
      Terra1EvenOneThreePhysicalDispatcher.empty_rows.2.2.2]
    exact ⟨List.nil_sublist _, List.nil_sublist _⟩
  · exact row10
  · exact row11
  · exact row20
  · exact row21
  · change (targetPBlock 3 0).Sublist _ ∧ (targetQBlock 3 0).Sublist _
    rw [Terra1EvenOneThreePhysicalDispatcher.empty_rows.1,
      Terra1EvenOneThreePhysicalDispatcher.empty_rows.2.1]
    exact ⟨List.nil_sublist _, List.nil_sublist _⟩
  · exact row31

theorem ordered_physical_dispatch (p : Fin 4) (q : Fin 2) :
    (targetPBlock p q).Sublist (targetPPath p q) ∧
    (targetQBlock p q).Sublist (targetQPath p q) ∧
    targetPBlock p q = reverseEdges (targetQBlock p q) ∧
    (∀ e, e ∈ targetPBlock p q ↔ e ∈ (targetPCells p).boundaryEdges ∧
      (e.2,e.1) ∈ (targetQCells q).boundaryEdges) ∧
    (∀ e, e ∈ targetQBlock p q ↔ e ∈ (targetQCells q).boundaryEdges ∧
      (e.2,e.1) ∈ (targetPCells p).boundaryEdges) :=
  ⟨(canonical_sublists p q).1, (canonical_sublists p q).2, physical_dispatch p q⟩
end FLatticePaper.Tiles.Terra1EvenOneThreeOrderedDispatcher
