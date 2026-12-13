import FLatticePaper.Tiles.LiteralOneTwo.Terra1EvenOneTwoP2Q1
import FLatticePaper.Tiles.LiteralOneTwo.Terra1EvenOneTwoP0Q1

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace FLatticePaper.Tiles.Terra1EvenOneTwoP1Q1

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause StandardBoundary BoundaryWalks SurgicalWeak ChildGlue
open ThreeOneOddOrderedDispatch Terra1EvenOneTwoP0Q0

abbrev p1 : Site := Terra1EvenOneTwoP1Q0.p1
abbrev q1 : Site := Terra1EvenOneTwoP0Q1.q1
def oddCells : CellTile := shift (cellTileOf (oddTile oddParent)) p1
def evenCells : CellTile := shift (cellTileOf (evenTile evenParent)) q1

/-- Actual phase-one P[1]/Q[1] offsets, from the checked row and mate chart. -/
theorem actual_offsets : p1 = (-3,7) ∧ q1 = (-6,14) :=
  ⟨Terra1EvenOneTwoP1Q0.actual_offsets.1, Terra1EvenOneTwoP2Q1.mate_chart.2.2.2.1⟩

/-- The actual placed odd-top and even-bottom starts. -/
theorem actual_anchors :
    p1 + F2Word.sum (oddBottom oddParent) + F2Word.sum (oddRight oddParent) = (5,17) ∧
    q1 = (-6,14) := by
  constructor
  · rw [actual_offsets.1, literal_words.1, literal_words.2.1]
    decide +kernel
  · exact actual_offsets.2

def oddBoundary : List (Site × Site) :=
  edgesFrom p1 (boundaryWordOf (oddBottom oddParent) (oddRight oddParent))
def evenBoundary : List (Site × Site) :=
  edgesFrom q1 (boundaryWordOf (evenBottom evenParent) (evenRight evenParent))
def sharedOdd : List (Site × Site) :=
  oddBoundary.filter (fun e => decide ((e.2,e.1) ∈ evenBoundary))

/-- Exact odd-directed physical list in actual boundary order. -/
theorem literal_shared_list :
    sharedOdd = [((-3,14),(-4,14)), ((-4,14),(-5,14))] := by
  simp only [sharedOdd, oddBoundary, evenBoundary, actual_offsets.1, actual_offsets.2,
    literal_words.1, literal_words.2.1, literal_words.2.2.1, literal_words.2.2.2]
  decide +kernel

/-- The exact opposite-directed list, with endpoints and order reversed. -/
theorem literal_even_list :
    reverseEdges sharedOdd = [((-5,14),(-4,14)), ((-4,14),(-3,14))] := by
  rw [literal_shared_list]
  decide +kernel

/-- Membership in the list is exactly the actual odd-directed physical predicate. -/
theorem odd_physical_iff (e : Site × Site) :
    e ∈ sharedOdd ↔ e ∈ oddCells.boundaryEdges ∧ (e.2,e.1) ∈ evenCells.boundaryEdges := by
  simp only [sharedOdd, List.mem_filter, decide_eq_true_eq]
  exact and_congr
    (Terra1PhaseZeroLiteral.placed_edges_iff (cellTileOf (oddTile oddParent)) p1
      (oddBottom oddParent) (oddRight oddParent) (OverlapSides.boundary_odd oddParent) e).symm
    (Terra1PhaseZeroLiteral.placed_edges_iff (cellTileOf (evenTile evenParent)) q1
      (evenBottom evenParent) (evenRight evenParent) (OverlapSides.boundary_even evenParent)
      (e.2,e.1)).symm

/-- The reverse list is exactly the even-directed physical predicate. -/
theorem even_physical_iff (e : Site × Site) :
    e ∈ reverseEdges sharedOdd ↔
      e ∈ evenCells.boundaryEdges ∧ (e.2,e.1) ∈ oddCells.boundaryEdges := by
  rw [mem_reverseEdges, odd_physical_iff]
  simp only [Prod.mk.eta, and_comm]

/-- The actual odd-directed interface follows the placed odd top walk. -/
theorem odd_on_top :
    sharedOdd.Sublist (edgesFrom
      (p1 + F2Word.sum (oddBottom oddParent) + F2Word.sum (oddRight oddParent))
      ((oddBottom oddParent).map Unit4.neg)) := by
  rw [literal_shared_list, actual_anchors.1, literal_words.1]
  decide +kernel

/-- The reversed even-directed interface follows the placed even bottom walk. -/
theorem even_on_bottom :
    (reverseEdges sharedOdd).Sublist (edgesFrom q1 (evenBottom evenParent)) := by
  rw [literal_even_list, actual_offsets.2, literal_words.2.2.1]
  decide +kernel

/-- An arbitrary edge belongs to either physical predicate exactly at these literal edges. -/
theorem exact_physical_edges (e : Site × Site) :
    (e ∈ oddCells.boundaryEdges ∧ (e.2,e.1) ∈ evenCells.boundaryEdges ↔
      e = ((-3,14),(-4,14)) ∨ e = ((-4,14),(-5,14))) ∧
    (e ∈ evenCells.boundaryEdges ∧ (e.2,e.1) ∈ oddCells.boundaryEdges ↔
      e = ((-5,14),(-4,14)) ∨ e = ((-4,14),(-3,14))) := by
  constructor
  · rw [← odd_physical_iff, literal_shared_list]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
  · rw [← even_physical_iff, literal_even_list]
    simp only [List.mem_cons, List.not_mem_nil, or_false]

/-- Exact phase, placements, lists, physical membership and both anchored orders. -/
theorem actual_interface :
    phase node = 1 ∧ ¬ IsBase node.dropLast ∧
    regsAt node = (some [Digit.one], some []) ∧
    (evenP node).getD 1 0 = (-3,7) ∧ (evenQ node).getD 1 0 = (-6,14) ∧
    sharedOdd = [((-3,14),(-4,14)), ((-4,14),(-5,14))] ∧
    reverseEdges sharedOdd = [((-5,14),(-4,14)), ((-4,14),(-3,14))] ∧
    (∀ e, e ∈ sharedOdd ↔ e ∈ oddCells.boundaryEdges ∧ (e.2,e.1) ∈ evenCells.boundaryEdges) ∧
    (∀ e, e ∈ reverseEdges sharedOdd ↔
      e ∈ evenCells.boundaryEdges ∧ (e.2,e.1) ∈ oddCells.boundaryEdges) ∧
    sharedOdd.Sublist (edgesFrom
      (p1 + F2Word.sum (oddBottom oddParent) + F2Word.sum (oddRight oddParent))
      ((oddBottom oddParent).map Unit4.neg)) ∧
    (reverseEdges sharedOdd).Sublist (edgesFrom q1 (evenBottom evenParent)) :=
  ⟨literal_guards.1, literal_guards.2.1, literal_guards.2.2.1, actual_offsets.1, actual_offsets.2,
    literal_shared_list, literal_even_list, odd_physical_iff, even_physical_iff, odd_on_top, even_on_bottom⟩

#print axioms actual_offsets
#print axioms actual_anchors
#print axioms literal_shared_list
#print axioms literal_even_list
#print axioms odd_physical_iff
#print axioms even_physical_iff
#print axioms odd_on_top
#print axioms even_on_bottom
#print axioms exact_physical_edges
#print axioms actual_interface

end FLatticePaper.Tiles.Terra1EvenOneTwoP1Q1
