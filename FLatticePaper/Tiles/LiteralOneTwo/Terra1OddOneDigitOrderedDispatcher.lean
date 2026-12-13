import FLatticePaper.Tiles.LiteralOneTwo.Terra1OddOneDigitPhysicalDispatcher
import FLatticePaper.Tiles.LiteralOneOne.Terra1OneOneCompleteDispatcher
import FLatticePaper.Tiles.LiteralOneTwo.Terra1OddOneTwoOrderedDispatcher
import FLatticePaper.Tiles.LiteralOneTwo.Terra1SwappedOneThreeOrderedDispatcher

set_option maxRecDepth 4096
namespace FLatticePaper.Tiles.Terra1OddOneDigitOrderedDispatcher
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause StandardBoundary BoundaryWalks SurgicalWeak ChildGlue
open ThreeOneOddOrderedDispatch Terra1OddOneDigitPhysicalDispatcher

def oddPath (d : Digit) (i : Fin 2) (j : Fin 4) : List (Site × Site) :=
  match d with
  | .one => Terra1OneOneCompleteDispatcher.oddPath i j
  | .two => Terra1OddOneTwoOrderedDispatcher.oddPath i j
  | .three => Terra1SwappedOneThreeOrderedDispatcher.targetPPath (sourceI j) (sourceJ i)
def evenPath (d : Digit) (i : Fin 2) (j : Fin 4) : List (Site × Site) :=
  match d with
  | .one => Terra1OneOneCompleteDispatcher.evenPath i j
  | .two => Terra1OddOneTwoOrderedDispatcher.evenPath i j
  | .three => Terra1SwappedOneThreeOrderedDispatcher.targetQPath (sourceI j) (sourceJ i)

theorem canonical_sublists (d : Digit) (i : Fin 2) (j : Fin 4) :
    (oddBlock d i j).Sublist (oddPath d i j) ∧
    (evenBlock d i j).Sublist (evenPath d i j) := by
  cases d with
  | one => exact Terra1OneOneCompleteDispatcher.canonical_sublists i j
  | two => exact Terra1OddOneTwoOrderedDispatcher.canonical_sublists i j
  | three =>
    exact ⟨(Terra1SwappedOneThreeOrderedDispatcher.canonical_sublists (sourceI j) (sourceJ i)).2,
      (Terra1SwappedOneThreeOrderedDispatcher.canonical_sublists (sourceI j) (sourceJ i)).1⟩

theorem ordered_physical_dispatch (d : Digit) (i : Fin 2) (j : Fin 4) :
    (oddBlock d i j).Sublist (oddPath d i j) ∧
    (evenBlock d i j).Sublist (evenPath d i j) ∧
    evenBlock d i j = reverseEdges (oddBlock d i j) ∧
    (∀ e, e ∈ oddBlock d i j ↔ e ∈ CellTile.boundaryEdges (oddCells d i) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (evenCells d j)) ∧
    (∀ e, e ∈ evenBlock d i j ↔ e ∈ CellTile.boundaryEdges (evenCells d j) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (oddCells d i)) :=
  ⟨(canonical_sublists d i j).1, (canonical_sublists d i j).2, physical_dispatch d i j⟩
end FLatticePaper.Tiles.Terra1OddOneDigitOrderedDispatcher
