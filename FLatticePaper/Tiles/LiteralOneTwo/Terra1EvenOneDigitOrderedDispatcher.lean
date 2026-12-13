import FLatticePaper.Tiles.LiteralOneTwo.Terra1EvenOneDigitPhysicalDispatcher
import FLatticePaper.Tiles.LiteralOneOne.Terra1EvenOneOneOrderedDispatcher
import FLatticePaper.Tiles.LiteralOneTwo.Terra1EvenOneTwoCompleteDispatcher
import FLatticePaper.Tiles.LiteralOneTwo.Terra1EvenOneThreeOrderedDispatcher

set_option maxRecDepth 4096
namespace FLatticePaper.Tiles.Terra1EvenOneDigitOrderedDispatcher
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause StandardBoundary BoundaryWalks SurgicalWeak ChildGlue
open ThreeOneOddOrderedDispatch Terra1EvenOneDigitPhysicalDispatcher

def oddPath (d : Digit) (i : Fin 4) (j : Fin 2) : List (Site × Site) :=
  match d with
  | .one => Terra1EvenOneOneOrderedDispatcher.targetPPath (sourceI j) (sourceJ i)
  | .two => Terra1EvenOneTwoCompleteDispatcher.oddPath i j
  | .three => Terra1EvenOneThreeOrderedDispatcher.targetPPath i j
def evenPath (d : Digit) (i : Fin 4) (j : Fin 2) : List (Site × Site) :=
  match d with
  | .one => Terra1EvenOneOneOrderedDispatcher.targetQPath (sourceI j) (sourceJ i)
  | .two => Terra1EvenOneTwoCompleteDispatcher.evenPath i j
  | .three => Terra1EvenOneThreeOrderedDispatcher.targetQPath i j

theorem canonical_sublists (d : Digit) (i : Fin 4) (j : Fin 2) :
    (oddBlock d i j).Sublist (oddPath d i j) ∧
    (evenBlock d i j).Sublist (evenPath d i j) := by
  cases d with
  | one =>
    exact ⟨(Terra1EvenOneOneOrderedDispatcher.canonical_sublists (sourceI j) (sourceJ i)).2,
      (Terra1EvenOneOneOrderedDispatcher.canonical_sublists (sourceI j) (sourceJ i)).1⟩
  | two => exact Terra1EvenOneTwoCompleteDispatcher.canonical_sublists i j
  | three => exact Terra1EvenOneThreeOrderedDispatcher.canonical_sublists i j

theorem ordered_physical_dispatch (d : Digit) (i : Fin 4) (j : Fin 2) :
    (oddBlock d i j).Sublist (oddPath d i j) ∧
    (evenBlock d i j).Sublist (evenPath d i j) ∧
    evenBlock d i j = reverseEdges (oddBlock d i j) ∧
    (∀ e, e ∈ oddBlock d i j ↔ e ∈ CellTile.boundaryEdges (oddCells d i) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (evenCells d j)) ∧
    (∀ e, e ∈ evenBlock d i j ↔ e ∈ CellTile.boundaryEdges (evenCells d j) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (oddCells d i)) :=
  ⟨(canonical_sublists d i j).1, (canonical_sublists d i j).2, physical_dispatch d i j⟩
end FLatticePaper.Tiles.Terra1EvenOneDigitOrderedDispatcher
