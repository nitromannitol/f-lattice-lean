import FLatticePaper.Tiles.LiteralOneOne.Terra1PhaseZeroLiteral
import FLatticePaper.Tiles.ThreeOneOddOrderedDispatch

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace FLatticePaper.Tiles.Terra1EvenOneTwoP0Q0

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause StandardBoundary BoundaryWalks SurgicalWeak ChildGlue
open MixedOverlapStrings ThreeOneOddOrderedDispatch

abbrev node : Word := [Digit.one, Digit.two]
abbrev oddParent : Word := [Digit.one]
abbrev evenParent : Word := []
def p0 : Site := (evenP node).getD 0 0
def q0 : Site := (evenQ node).getD 0 0
def oddCells : CellTile := shift (cellTileOf (oddTile oddParent)) p0
def evenCells : CellTile := shift (cellTileOf (evenTile evenParent)) q0

/-- The actual phase, nonbase predecessor, registers and selected sides. -/
theorem literal_guards : phase node = 1 ∧ ¬ IsBase node.dropLast ∧
    regsAt node = (some oddParent, some evenParent) ∧
    chooseEven true 0 0 = (3,1) := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  simp [node, IsBase]

/-- P[0] and Q[0] from the actual phase-one placement table. -/
theorem literal_offsets : p0 = (0,0) ∧ q0 = (10,4) := by
  constructor <;> decide +kernel

/-- The two actual parent bottom/right boundary-word pairs. -/
theorem literal_words :
    oddBottom oddParent = [.one,.one,.i,.one,.one,.i,.one,.one,.one,.i,.one,.one,.one] ∧
    oddRight oddParent = [.i,.i,.negOne,.i,.i,.negOne,.i,.i,.i] ∧
    evenBottom evenParent = [.one,.one,.one] ∧
    evenRight evenParent = [.i,.i,.negOne,.i,.i] := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The actual right and left canonical walks start at these two vertices. -/
theorem literal_anchors :
    p0 + F2Word.sum (oddBottom oddParent) = (10,3) ∧
    q0 + F2Word.sum (evenRight evenParent) = (9,8) := by
  constructor <;> decide +kernel

def oddBoundary : List (Site × Site) :=
  edgesFrom p0 (boundaryWordOf (oddBottom oddParent) (oddRight oddParent))
def evenBoundary : List (Site × Site) :=
  edgesFrom q0 (boundaryWordOf (evenBottom evenParent) (evenRight evenParent))
def sharedOdd : List (Site × Site) :=
  oddBoundary.filter (fun e => decide ((e.2,e.1) ∈ evenBoundary))

/-- Exact shared odd-directed physical list, in boundary order. -/
theorem literal_shared_list :
    sharedOdd = [((10,4),(10,5)), ((9,6),(9,7))] := by
  simp only [sharedOdd, oddBoundary, evenBoundary, literal_offsets.1, literal_offsets.2,
    literal_words.1, literal_words.2.1, literal_words.2.2.1, literal_words.2.2.2]
  decide +kernel

/-- The executable list is exactly the physical shared edge predicate. -/
theorem odd_physical_iff (e : Site × Site) :
    e ∈ sharedOdd ↔ e ∈ oddCells.boundaryEdges ∧ (e.2,e.1) ∈ evenCells.boundaryEdges := by
  simp only [sharedOdd, List.mem_filter, decide_eq_true_eq]
  exact and_congr
    (Terra1PhaseZeroLiteral.placed_edges_iff (cellTileOf (oddTile oddParent)) p0
      (oddBottom oddParent) (oddRight oddParent) (OverlapSides.boundary_odd oddParent) e).symm
    (Terra1PhaseZeroLiteral.placed_edges_iff (cellTileOf (evenTile evenParent)) q0
      (evenBottom evenParent) (evenRight evenParent) (OverlapSides.boundary_even evenParent)
      (e.2,e.1)).symm

/-- Reversing the list gives the exact even-directed physical predicate. -/
theorem even_physical_iff (e : Site × Site) :
    e ∈ reverseEdges sharedOdd ↔
      e ∈ evenCells.boundaryEdges ∧ (e.2,e.1) ∈ oddCells.boundaryEdges := by
  rw [mem_reverseEdges, odd_physical_iff]
  simp only [Prod.mk.eta, and_comm]

/-- The odd-directed physical list follows the actual placed right path. -/
theorem odd_on_right :
    sharedOdd.Sublist (edgesFrom (p0 + F2Word.sum (oddBottom oddParent)) (oddRight oddParent)) := by
  rw [literal_shared_list, literal_anchors.1, literal_words.2.1]
  decide +kernel

/-- The opposite list follows the actual placed negated even-right path. -/
theorem even_on_left :
    (reverseEdges sharedOdd).Sublist
      (edgesFrom (q0 + F2Word.sum (evenRight evenParent)) ((evenRight evenParent).map Unit4.neg)) := by
  rw [literal_shared_list, literal_anchors.2, literal_words.2.2.2]
  decide +kernel

/-- Exact literal physical membership in both directions and both anchored orders. -/
theorem actual_interface :
    phase node = 1 ∧ ¬ IsBase node.dropLast ∧
    regsAt node = (some oddParent, some evenParent) ∧
    p0 = (0,0) ∧ q0 = (10,4) ∧
    sharedOdd = [((10,4),(10,5)), ((9,6),(9,7))] ∧
    (∀ e, e ∈ sharedOdd ↔ e ∈ oddCells.boundaryEdges ∧ (e.2,e.1) ∈ evenCells.boundaryEdges) ∧
    (∀ e, e ∈ reverseEdges sharedOdd ↔
      e ∈ evenCells.boundaryEdges ∧ (e.2,e.1) ∈ oddCells.boundaryEdges) ∧
    sharedOdd.Sublist (edgesFrom (p0 + F2Word.sum (oddBottom oddParent)) (oddRight oddParent)) ∧
    (reverseEdges sharedOdd).Sublist
      (edgesFrom (q0 + F2Word.sum (evenRight evenParent)) ((evenRight evenParent).map Unit4.neg)) :=
  ⟨literal_guards.1, literal_guards.2.1, literal_guards.2.2.1,
    literal_offsets.1, literal_offsets.2, literal_shared_list,
    odd_physical_iff, even_physical_iff, odd_on_right, even_on_left⟩

#print axioms literal_guards
#print axioms literal_offsets
#print axioms literal_words
#print axioms literal_anchors
#print axioms literal_shared_list
#print axioms odd_physical_iff
#print axioms even_physical_iff
#print axioms odd_on_right
#print axioms even_on_left
#print axioms actual_interface

end FLatticePaper.Tiles.Terra1EvenOneTwoP0Q0
