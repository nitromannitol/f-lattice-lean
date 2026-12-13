import FLatticePaper.Tiles.LiteralOneOne.Terra1OneOneCompleteDispatcher

namespace FLatticePaper.Tiles.Terra1OneOneCompleteDispatcherCaller
open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles
open Standard StandardClause StandardBoundary ChildGlue ThreeOneOddOrderedDispatch
open Terra1PhaseZeroLiteral Terra1OneOneCompleteDispatcher

/-- The exact two physical predicates, opposite orientation, and anchored walks. -/
def ActualInterface (i : Fin 2) (j : Fin 4) : Prop :=
    (oddBlock i j).Sublist (oddPath i j) ∧
    (evenBlock i j).Sublist (evenPath i j) ∧
    evenBlock i j = reverseEdges (oddBlock i j) ∧
    (∀ e, e ∈ oddBlock i j ↔
      e ∈ CellTile.boundaryEdges (shift (cellTileOf (oddTile [Digit.one]))
        ((oddP [Digit.one,Digit.one]).getD i.val 0)) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (shift (cellTileOf (evenTile [Digit.one]))
        ((oddQ [Digit.one,Digit.one]).getD j.val 0))) ∧
    (∀ e, e ∈ evenBlock i j ↔
      e ∈ CellTile.boundaryEdges (shift (cellTileOf (evenTile [Digit.one]))
        ((oddQ [Digit.one,Digit.one]).getD j.val 0)) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (shift (cellTileOf (oddTile [Digit.one]))
        ((oddP [Digit.one,Digit.one]).getD i.val 0)))

theorem typed_all (i : Fin 2) (j : Fin 4) : ActualInterface i j := ordered_interface i j

theorem row00 : ActualInterface 0 0 := typed_all 0 0
theorem row01 : ActualInterface 0 1 := typed_all 0 1
theorem row02 : ActualInterface 0 2 := typed_all 0 2
theorem row03 : ActualInterface 0 3 := typed_all 0 3
theorem row10 : ActualInterface 1 0 := typed_all 1 0
theorem row11 : ActualInterface 1 1 := typed_all 1 1
theorem row12 : ActualInterface 1 2 := typed_all 1 2
theorem row13 : ActualInterface 1 3 := typed_all 1 3

#print axioms Terra1OneOneCompleteDispatcher.odd_physical_iff
#print axioms Terra1OneOneCompleteDispatcher.even_physical_iff
#print axioms Terra1OneOneCompleteDispatcher.canonical_sublists
#print axioms Terra1OneOneCompleteDispatcher.ordered_interface
#print axioms Terra1OneOneCompleteDispatcher.empty_rows
#print axioms typed_all
#print axioms row00
#print axioms row01
#print axioms row02
#print axioms row03
#print axioms row10
#print axioms row11
#print axioms row12
#print axioms row13

end FLatticePaper.Tiles.Terra1OneOneCompleteDispatcherCaller
