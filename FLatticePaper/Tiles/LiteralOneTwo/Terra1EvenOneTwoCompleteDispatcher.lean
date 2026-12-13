import FLatticePaper.Tiles.LiteralOneTwo.Terra1EvenOneTwoP0Q0
import FLatticePaper.Tiles.LiteralOneTwo.Terra1EvenOneTwoP0Q1
import FLatticePaper.Tiles.LiteralOneTwo.Terra1EvenOneTwoP1Q0
import FLatticePaper.Tiles.LiteralOneTwo.Terra1EvenOneTwoP1Q1
import FLatticePaper.Tiles.LiteralOneTwo.Terra1EvenOneTwoP2Q0
import FLatticePaper.Tiles.LiteralOneTwo.Terra1EvenOneTwoP2Q1
import FLatticePaper.Tiles.LiteralOneTwo.Terra1EvenOneTwoP3Q0
import FLatticePaper.Tiles.LiteralOneTwo.Terra1EvenOneTwoP3Q1

set_option maxRecDepth 4096

namespace FLatticePaper.Tiles.Terra1EvenOneTwoCompleteDispatcher

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause StandardBoundary ChildGlue ThreeOneOddOrderedDispatch
open Terra1EvenOneTwoP0Q0

abbrev oddCells (i : Fin 4) : CellTile :=
  shift (cellTileOf (oddTile [Digit.one])) ((evenP [Digit.one,Digit.two]).getD i.val 0)
abbrev evenCells (j : Fin 2) : CellTile :=
  shift (cellTileOf (evenTile [])) ((evenQ [Digit.one,Digit.two]).getD j.val 0)

/-- The exact staged physical lists in odd direction; the four other rows are empty. -/
def oddBlock (i : Fin 4) (j : Fin 2) : List (GInt × GInt) :=
  match i.val, j.val with
  | 0, 0 => Terra1EvenOneTwoP0Q0.sharedOdd
  | 1, 1 => Terra1EvenOneTwoP1Q1.sharedOdd
  | 2, 0 => Terra1EvenOneTwoP2Q0.turnedOdd
  | 3, 1 => Terra1EvenOneTwoP3Q1.turnedOdd
  | _, _ => []

def evenBlock (i : Fin 4) (j : Fin 2) : List (GInt × GInt) := reverseEdges (oddBlock i j)

/-- The actual placed odd canonical path for each nonempty row. -/
def oddPath (i : Fin 4) (j : Fin 2) : List (GInt × GInt) :=
  let p := (evenP node).getD i.val 0
  match i.val, j.val with
  | 0, 0 => edgesFrom (p + F2Word.sum (oddBottom oddParent)) (oddRight oddParent)
  | 1, 1 => edgesFrom (p + F2Word.sum (oddBottom oddParent) + F2Word.sum (oddRight oddParent))
      ((oddBottom oddParent).map Unit4.neg)
  | 3, 1 => edgesFrom (p + F2Word.sum (oddRight oddParent)) ((oddRight oddParent).map Unit4.neg)
  | _, _ => edgesFrom p (oddBottom oddParent)

/-- The actual placed even canonical path for each nonempty row. -/
def evenPath (i : Fin 4) (j : Fin 2) : List (GInt × GInt) :=
  let q := (evenQ node).getD j.val 0
  match i.val, j.val with
  | 0, 0 => edgesFrom (q + F2Word.sum (evenRight evenParent)) ((evenRight evenParent).map Unit4.neg)
  | 2, 0 => edgesFrom (q + F2Word.sum (evenBottom evenParent) + F2Word.sum (evenRight evenParent))
      ((evenBottom evenParent).map Unit4.neg)
  | 3, 1 => edgesFrom (q + F2Word.sum (evenBottom evenParent)) (evenRight evenParent)
  | _, _ => edgesFrom q (evenBottom evenParent)

private theorem empty_case (A B : CellTile) (e : GInt × GInt)
    (h : FixedInterfaceExact.sharedEdges A B = ∅) :
    e ∈ ([] : List (GInt × GInt)) ↔ e ∈ A.boundaryEdges ∧ (e.2,e.1) ∈ B.boundaryEdges := by
  simp only [List.not_mem_nil, false_iff]
  intro he
  have hs : e ∈ FixedInterfaceExact.sharedEdges A B := he
  rw [h] at hs
  exact hs

/-- Exact odd-directed physical membership for every literal indexed pair. -/
theorem odd_physical_iff (i : Fin 4) (j : Fin 2) (e : GInt × GInt) :
    e ∈ oddBlock i j ↔ e ∈ (oddCells i).boundaryEdges ∧ (e.2,e.1) ∈ (evenCells j).boundaryEdges := by
  fin_cases i <;> fin_cases j
  · exact Terra1EvenOneTwoP0Q0.odd_physical_iff e
  · exact empty_case _ _ e Terra1EvenOneTwoP0Q1.odd_physical_empty
  · exact empty_case _ _ e Terra1EvenOneTwoP1Q0.odd_physical_empty
  · exact Terra1EvenOneTwoP1Q1.odd_physical_iff e
  · exact Terra1EvenOneTwoP2Q0.odd_physical_iff e
  · exact empty_case _ _ e Terra1EvenOneTwoP2Q1.odd_physical_empty
  · exact empty_case _ _ e Terra1EvenOneTwoP3Q0.odd_physical_empty
  · exact Terra1EvenOneTwoP3Q1.odd_physical_iff e

/-- Exact even-directed physical membership for every literal indexed pair. -/
theorem even_physical_iff (i : Fin 4) (j : Fin 2) (e : GInt × GInt) :
    e ∈ evenBlock i j ↔ e ∈ (evenCells j).boundaryEdges ∧ (e.2,e.1) ∈ (oddCells i).boundaryEdges := by
  rw [evenBlock, mem_reverseEdges, odd_physical_iff]
  simp only [Prod.mk.eta, and_comm]

/-- Every row keeps both actual placed canonical path orders. -/
theorem canonical_sublists (i : Fin 4) (j : Fin 2) :
    (oddBlock i j).Sublist (oddPath i j) ∧ (evenBlock i j).Sublist (evenPath i j) := by
  fin_cases i <;> fin_cases j
  · exact ⟨Terra1EvenOneTwoP0Q0.odd_on_right, Terra1EvenOneTwoP0Q0.even_on_left⟩
  · simp [oddBlock, evenBlock, oddPath, evenPath, reverseEdges]
  · simp [oddBlock, evenBlock, oddPath, evenPath, reverseEdges]
  · exact ⟨Terra1EvenOneTwoP1Q1.odd_on_top, Terra1EvenOneTwoP1Q1.even_on_bottom⟩
  · exact ⟨Terra1EvenOneTwoP2Q0.odd_on_bottom, Terra1EvenOneTwoP2Q0.even_on_top⟩
  · simp [oddBlock, evenBlock, oddPath, evenPath, reverseEdges]
  · simp [oddBlock, evenBlock, oddPath, evenPath, reverseEdges]
  · exact ⟨Terra1EvenOneTwoP3Q1.odd_on_left, Terra1EvenOneTwoP3Q1.even_on_right⟩

/-- Exact odd-directed edge table, including all empty rows. -/
theorem odd_edge_table :
    oddBlock 0 0 = [((10,4),(10,5)), ((9,6),(9,7))] ∧ oddBlock 0 1 = [] ∧
    oddBlock 1 0 = [] ∧ oddBlock 1 1 = [((-3,14),(-4,14)), ((-4,14),(-5,14))] ∧
    oddBlock 2 0 = [((9,8),(10,8)), ((10,8),(11,8))] ∧ oddBlock 2 1 = [] ∧
    oddBlock 3 0 = [] ∧ oddBlock 3 1 = [((-4,18),(-4,17)), ((-3,16),(-3,15))] :=
  ⟨Terra1EvenOneTwoP0Q0.literal_shared_list, rfl, rfl,
    Terra1EvenOneTwoP1Q1.literal_shared_list, Terra1EvenOneTwoP2Q0.literal_odd_list, rfl, rfl,
    Terra1EvenOneTwoP3Q1.literal_turned_list⟩

/-- Exact even-directed edge table, with the source order and directions reversed. -/
theorem even_edge_table :
    evenBlock 0 0 = [((9,7),(9,6)), ((10,5),(10,4))] ∧ evenBlock 0 1 = [] ∧
    evenBlock 1 0 = [] ∧ evenBlock 1 1 = [((-5,14),(-4,14)), ((-4,14),(-3,14))] ∧
    evenBlock 2 0 = [((11,8),(10,8)), ((10,8),(9,8))] ∧ evenBlock 2 1 = [] ∧
    evenBlock 3 0 = [] ∧ evenBlock 3 1 = [((-3,15),(-3,16)), ((-4,17),(-4,18))] := by
  refine ⟨?_, rfl, rfl, ?_, ?_, rfl, rfl, ?_⟩
  · change reverseEdges Terra1EvenOneTwoP0Q0.sharedOdd = _
    rw [Terra1EvenOneTwoP0Q0.literal_shared_list]
    rfl
  · exact Terra1EvenOneTwoP1Q1.literal_even_list
  · exact Terra1EvenOneTwoP2Q0.literal_even_list
  · change reverseEdges Terra1EvenOneTwoP3Q1.turnedOdd = _
    rw [Terra1EvenOneTwoP3Q1.literal_turned_list]
    rfl

/-- Complete literal physical and anchored ordered interface. -/
theorem ordered_interface (i : Fin 4) (j : Fin 2) :
    (oddBlock i j).Sublist (oddPath i j) ∧
    (evenBlock i j).Sublist (evenPath i j) ∧
    evenBlock i j = reverseEdges (oddBlock i j) ∧
    (∀ e, e ∈ oddBlock i j ↔ e ∈ (oddCells i).boundaryEdges ∧
      (e.2,e.1) ∈ (evenCells j).boundaryEdges) ∧
    (∀ e, e ∈ evenBlock i j ↔ e ∈ (evenCells j).boundaryEdges ∧
      (e.2,e.1) ∈ (oddCells i).boundaryEdges) :=
  ⟨(canonical_sublists i j).1, (canonical_sublists i j).2, rfl,
    odd_physical_iff i j, even_physical_iff i j⟩

end FLatticePaper.Tiles.Terra1EvenOneTwoCompleteDispatcher
