import FLatticePaper.Tiles.LiteralOneOne.Terra1P0Q2PhysicalOrdered
import FLatticePaper.Tiles.LiteralOneOne.Terra1P0Q2ReflectedP1Q1

namespace FLatticePaper.Tiles.Terra1P1Q1Unconditional

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles
open Standard StandardClause StandardBoundary ChildGlue ThreeOneOddOrderedDispatch
open Terra1P0Q2ReflectedP1Q1

/-- The exact checked P[0]/Q[2] theorem supplies the transport premise. -/
theorem checked_source_interface : SourceInterface :=
  Terra1P0Q2PhysicalOrdered.actual_interface

/-- The unconditional literal physical list and both actual placed canonical orders. -/
theorem literal_p1q1_physical_ordered :
    turnedOddEdges = [((4,13),(5,13)), ((5,13),(6,13))] ∧
    (∀ e, e ∈ turnedOddEdges ↔ e ∈ FixedInterfaceExact.sharedEdges
      (shift (cellTileOf (oddTile [Digit.one])) ((oddP [Digit.one,Digit.one]).getD 1 0))
      (shift (cellTileOf (evenTile [Digit.one])) ((oddQ [Digit.one,Digit.one]).getD 1 0))) ∧
    turnedOddEdges.Sublist (edgesFrom ((oddP [Digit.one,Digit.one]).getD 1 0)
      (oddBottom [Digit.one])) ∧
    (reverseEdges turnedOddEdges).Sublist (edgesFrom
      (((oddQ [Digit.one,Digit.one]).getD 1 0) + F2Word.sum (evenBottom [Digit.one]) +
        F2Word.sum (evenRight [Digit.one])) ((evenBottom [Digit.one]).map Unit4.neg)) :=
  actual_target_interface checked_source_interface

#print axioms checked_source_interface
#print axioms literal_p1q1_physical_ordered

end FLatticePaper.Tiles.Terra1P1Q1Unconditional
