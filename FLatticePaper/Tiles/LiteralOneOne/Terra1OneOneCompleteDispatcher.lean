import FLatticePaper.Tiles.LiteralOneOne.Terra1P0Q0P0Q2Classification
import FLatticePaper.Tiles.LiteralOneOne.Terra1P0Q1SelectedOrdered
import FLatticePaper.Tiles.LiteralOneOne.Terra1P0Q1ReflectedOrdered
import FLatticePaper.Tiles.LiteralOneOne.Terra1P0Q2PhysicalOrdered
import FLatticePaper.Tiles.LiteralOneOne.Terra1LiteralOrderedInterface
import FLatticePaper.Tiles.LiteralOneOne.Terra1P1Q0ReflectedP0Q3
import FLatticePaper.Tiles.LiteralOneOne.Terra1P1Q1Unconditional

set_option maxRecDepth 4096

namespace FLatticePaper.Tiles.Terra1OneOneCompleteDispatcher

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles
open Standard StandardClause StandardBoundary ChildGlue ThreeOneOddOrderedDispatch
open Terra1PhaseZeroLiteral

abbrev oddCells (i : Fin 2) : CellTile :=
  shift (cellTileOf (oddTile parent)) ((oddP node).getD i.val 0)
abbrev evenCells (j : Fin 4) : CellTile :=
  shift (cellTileOf (evenTile parent)) ((oddQ node).getD j.val 0)

/-- Each row is the saved physical interface in odd direction. -/
def oddBlock (i : Fin 2) (j : Fin 4) : List (GInt × GInt) :=
  match i.val, j.val with
  | 0, 0 => []
  | 0, 1 => reverseEdges Terra1P0Q1SelectedOrdered.sharedEvenEdges
  | 0, 2 => Terra1P0Q2PhysicalOrdered.sharedList
  | 0, 3 => Terra1P1Q0ReflectedP0Q3.turnedOddEdges
  | 1, 0 => Terra1LiteralOrderedInterface.sharedOddEdges
  | 1, 1 => Terra1P0Q2ReflectedP1Q1.turnedOddEdges
  | 1, 2 => reverseEdges Terra1P0Q1ReflectedOrdered.turnedEvenEdges
  | 1, 3 => []
  | _, _ => []

def evenBlock (i : Fin 2) (j : Fin 4) : List (GInt × GInt) :=
  reverseEdges (oddBlock i j)

/-- The actual placed odd canonical path selected by the corresponding checked row. -/
def oddPath (i : Fin 2) (j : Fin 4) : List (GInt × GInt) :=
  let p := (oddP node).getD i.val 0
  match i.val, j.val with
  | 0, 1 => edgesFrom (p + F2Word.sum (oddRight parent)) ((oddRight parent).map Unit4.neg)
  | 0, 2 | 0, 3 => edgesFrom (p + F2Word.sum (oddBottom parent) + F2Word.sum (oddRight parent))
      ((oddBottom parent).map Unit4.neg)
  | 1, 2 => edgesFrom (p + F2Word.sum (oddBottom parent)) (oddRight parent)
  | _, _ => edgesFrom p (oddBottom parent)

/-- The actual placed even canonical path selected by the corresponding checked row. -/
def evenPath (i : Fin 2) (j : Fin 4) : List (GInt × GInt) :=
  let q := (oddQ node).getD j.val 0
  match i.val, j.val with
  | 0, 1 => edgesFrom (q + F2Word.sum (evenBottom parent)) (evenRight parent)
  | 1, 2 => edgesFrom (q + F2Word.sum (evenRight parent)) ((evenRight parent).map Unit4.neg)
  | 1, 0 | 1, 1 => edgesFrom (q + F2Word.sum (evenBottom parent) + F2Word.sum (evenRight parent))
      ((evenBottom parent).map Unit4.neg)
  | _, _ => edgesFrom q (evenBottom parent)

/-- The odd-oriented list is exactly the physical shared edge predicate. -/
theorem odd_physical_iff (i : Fin 2) (j : Fin 4) (e : GInt × GInt) :
    e ∈ oddBlock i j ↔ e ∈ (oddCells i).boundaryEdges ∧
      (e.2,e.1) ∈ (evenCells j).boundaryEdges := by
  fin_cases i <;> fin_cases j
  · simp only [oddBlock, List.not_mem_nil, false_iff]
    intro h
    have hs : e ∈ FixedInterfaceExact.sharedEdges
        (Terra1P0Q0P0Q2Classification.oddCells 0) (Terra1P0Q0P0Q2Classification.evenCells 0) := h
    rw [Terra1P0Q0P0Q2Classification.p0q0_shared_edges_empty] at hs
    exact hs
  · simpa only [oddBlock, mem_reverseEdges, Prod.mk.eta, and_comm, oddCells, evenCells,
      Terra1P0Q1EndpointCounterexample.p0, Terra1P0Q1EndpointCounterexample.q1] using
      (Terra1P0Q1SelectedOrdered.mem_sharedEvenEdges (e.2,e.1))
  · exact Terra1P0Q2PhysicalOrdered.mem_sharedList e
  · exact Terra1P1Q0ReflectedP0Q3.mem_turnedOddEdges e
  · exact Terra1LiteralOrderedInterface.mem_sharedOddEdges e
  · exact (Terra1P1Q1Unconditional.literal_p1q1_physical_ordered.2.1 e)
  · simpa only [oddBlock, mem_reverseEdges, Prod.mk.eta, and_comm, oddCells, evenCells,
      Terra1P0Q1ReflectedOrdered.targetOddCells, Terra1P0Q1ReflectedOrdered.targetEvenCells,
      Terra1P0Q1ReflectedOrdered.targetOddAnchor, Terra1P0Q1ReflectedOrdered.targetEvenAnchor] using
      (Terra1P0Q1ReflectedOrdered.mem_turnedEvenEdges (e.2,e.1))
  · simp only [oddBlock, List.not_mem_nil, false_iff]
    intro h
    have hs : e ∈ FixedInterfaceExact.sharedEdges
        (Terra1P0Q0P0Q2Classification.oddCells 1) (Terra1P0Q0P0Q2Classification.evenCells 3) := h
    rw [Terra1P0Q0P0Q2Classification.p1q3_shared_edges_empty] at hs
    exact hs

/-- The even-oriented list is exactly the opposite physical predicate. -/
theorem even_physical_iff (i : Fin 2) (j : Fin 4) (e : GInt × GInt) :
    e ∈ evenBlock i j ↔ e ∈ (evenCells j).boundaryEdges ∧
      (e.2,e.1) ∈ (oddCells i).boundaryEdges := by
  rw [evenBlock, mem_reverseEdges, odd_physical_iff]
  simp only [Prod.mk.eta, and_comm]

/-- Both selected lists retain the actual canonical order and anchors. -/
theorem canonical_sublists (i : Fin 2) (j : Fin 4) :
    (oddBlock i j).Sublist (oddPath i j) ∧ (evenBlock i j).Sublist (evenPath i j) := by
  fin_cases i <;> fin_cases j
  · simp [oddBlock, evenBlock, oddPath, evenPath, reverseEdges]
  · constructor
    · exact Terra1P0Q1SelectedOrdered.selected_reversed_sublist
    · change (reverseEdges (reverseEdges Terra1P0Q1SelectedOrdered.sharedEvenEdges)).Sublist _
      rw [reverseEdges_involutive]
      exact List.filter_sublist
  · exact ⟨Terra1P0Q2PhysicalOrdered.on_odd_top, Terra1P0Q2PhysicalOrdered.reversed_on_even_bottom⟩
  · exact ⟨Terra1P1Q0ReflectedP0Q3.turned_on_odd_top,
      Terra1P1Q0ReflectedP0Q3.turned_reverse_on_even_bottom⟩
  · exact ⟨List.filter_sublist, Terra1LiteralOrderedInterface.shared_reversed_sublist⟩
  · exact ⟨Terra1P1Q1Unconditional.literal_p1q1_physical_ordered.2.2.1,
      Terra1P1Q1Unconditional.literal_p1q1_physical_ordered.2.2.2⟩
  · constructor
    · exact Terra1P0Q1ReflectedOrdered.turned_reverse_on_odd_right
    · change (reverseEdges (reverseEdges Terra1P0Q1ReflectedOrdered.turnedEvenEdges)).Sublist _
      rw [reverseEdges_involutive]
      exact Terra1P0Q1ReflectedOrdered.turned_on_even_left
  · simp [oddBlock, evenBlock, oddPath, evenPath, reverseEdges]

/-- Complete exact physical and ordered dispatcher for the literal odd child. -/
theorem ordered_interface (i : Fin 2) (j : Fin 4) :
    (oddBlock i j).Sublist (oddPath i j) ∧
    (evenBlock i j).Sublist (evenPath i j) ∧
    evenBlock i j = reverseEdges (oddBlock i j) ∧
    (∀ e, e ∈ oddBlock i j ↔ e ∈ (oddCells i).boundaryEdges ∧
      (e.2,e.1) ∈ (evenCells j).boundaryEdges) ∧
    (∀ e, e ∈ evenBlock i j ↔ e ∈ (evenCells j).boundaryEdges ∧
      (e.2,e.1) ∈ (oddCells i).boundaryEdges) :=
  ⟨(canonical_sublists i j).1, (canonical_sublists i j).2, rfl,
    odd_physical_iff i j, even_physical_iff i j⟩

theorem empty_rows : oddBlock 0 0 = [] ∧ evenBlock 0 0 = [] ∧
    oddBlock 1 3 = [] ∧ evenBlock 1 3 = [] := by
  simp [oddBlock, evenBlock, reverseEdges]

end FLatticePaper.Tiles.Terra1OneOneCompleteDispatcher
