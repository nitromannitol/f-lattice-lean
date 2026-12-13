import FLatticePaper.Tiles.LiteralOneOne.Terra1LiteralOrderedInterface
import FLatticePaper.Tiles.LiteralOneOne.Terra1P0Q1ReflectedOrdered

set_option maxRecDepth 4096

namespace FLatticePaper.Tiles.Terra1P1Q0ReflectedP0Q3

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles
open Standard StandardClause StandardBoundary SiteStrings ChildGlue FourWalks
open ThreeOneOddOrderedDispatch Terra1PhaseZeroLiteral Terra1LiteralOrderedInterface
open Terra1P0Q1EndpointCounterexample Terra1P0Q1HalfTurnPlacement

def targetOddAnchor : GInt := (oddP node).getD 0 0
def targetEvenAnchor : GInt := (oddQ node).getD 3 0
def targetOddCells : CellTile := shift (cellTileOf (oddTile parent)) targetOddAnchor
def targetEvenCells : CellTile := shift (cellTileOf (evenTile parent)) targetEvenAnchor

/-- The actual target indices in the frozen phase-zero offset table. -/
theorem target_offsets : targetOddAnchor = (14,6) ∧ targetEvenAnchor = (14,14) :=
  ⟨literal_offsets.1, by decide +kernel⟩

/-- The common actual child turn sends source P[1]/Q[0] to target P[0]/Q[3]. -/
theorem target_placement_chart :
    childCentre - targetOddAnchor = halfTurnCentre (oddTile parent) + p ∧
    childCentre - targetEvenAnchor = halfTurnCentre (evenTile parent) + q := by
  rw [parent_centres.1, parent_centres.2]
  decide +kernel

/-- The mapped source list retains its odd-directed orientation. -/
def turnedOddEdges : List (GInt × GInt) := sharedOddEdges.map (halfE childCentre)

/-- The common half-turn identifies both actual physical interfaces. -/
theorem reflected_shared_iff (e : GInt × GInt) :
    (halfE childCentre e ∈ targetOddCells.boundaryEdges ∧
      ((halfE childCentre e).2,(halfE childCentre e).1) ∈ targetEvenCells.boundaryEdges) ↔
    (e ∈ CellTile.boundaryEdges (shift (cellTileOf (oddTile parent)) p) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (shift (cellTileOf (evenTile parent)) q)) := by
  have ho := Terra1P0Q1ReflectedOrdered.reflected_boundary_iff
    (cellTileOf (oddTile parent)) p targetOddAnchor childCentre _
    target_placement_chart.1 parent_boundary_halfturns.1 e
  have he := Terra1P0Q1ReflectedOrdered.reflected_boundary_iff
    (cellTileOf (evenTile parent)) q targetEvenAnchor childCentre _
    target_placement_chart.2 parent_boundary_halfturns.2 (e.2,e.1)
  change halfE childCentre e ∈ targetOddCells.boundaryEdges ↔
    e ∈ CellTile.boundaryEdges (shift (cellTileOf (oddTile parent)) p) at ho
  change halfE childCentre (e.2,e.1) ∈ targetEvenCells.boundaryEdges ↔
    (e.2,e.1) ∈ CellTile.boundaryEdges (shift (cellTileOf (evenTile parent)) q) at he
  rw [show ((halfE childCentre e).2,(halfE childCentre e).1) =
      halfE childCentre (e.2,e.1) from rfl, ho, he]

/-- The turned odd-directed list is exactly the target physical shared interface. -/
theorem mem_turnedOddEdges (e : GInt × GInt) :
    e ∈ turnedOddEdges ↔
      e ∈ targetOddCells.boundaryEdges ∧ (e.2,e.1) ∈ targetEvenCells.boundaryEdges := by
  unfold turnedOddEdges
  rw [List.mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact (reflected_shared_iff f).2 ((mem_sharedOddEdges f).1 hf)
  · intro he
    refine ⟨halfE childCentre e, ?_, by simp [halfE]⟩
    apply (mem_sharedOddEdges _).2
    apply (reflected_shared_iff _).1
    simpa [halfE] using he

/-- The target odd-top and even-bottom starts are the turned source starts. -/
theorem turned_side_anchors :
    childCentre - p = targetOddAnchor + F2Word.sum (oddBottom parent) + F2Word.sum (oddRight parent) ∧
    childCentre - (q + F2Word.sum (evenBottom parent) + F2Word.sum (evenRight parent)) =
      targetEvenAnchor := by
  have ho := target_placement_chart.1
  have he := target_placement_chart.2
  rw [parent_centres_eq_boundary_sums.1] at ho
  rw [parent_centres_eq_boundary_sums.2] at he
  have ho' := sub_eq_iff_eq_add.mp ho
  have he' := sub_eq_iff_eq_add.mp he
  constructor
  · rw [ho']
    abel
  · rw [he']
    abel

/-- The odd-directed image lies on the actual target P[0] odd-top path. -/
theorem turned_on_odd_top :
    turnedOddEdges.Sublist (edgesFrom
      (targetOddAnchor + F2Word.sum (oddBottom parent) + F2Word.sum (oddRight parent))
      ((oddBottom parent).map Unit4.neg)) := by
  have hs : sharedOddEdges.Sublist (edgesFrom p (oddBottom parent)) := List.filter_sublist
  have hm := hs.map (halfE childCentre)
  change turnedOddEdges.Sublist ((edgesFrom p (oddBottom parent)).map (halfE childCentre)) at hm
  rw [← edgesFrom_neg_half, turned_side_anchors.1] at hm
  exact hm

/-- The reversed even-directed image lies on the actual target Q[3] even-bottom path. -/
theorem turned_reverse_on_even_bottom :
    (reverseEdges turnedOddEdges).Sublist (edgesFrom targetEvenAnchor (evenBottom parent)) := by
  have hm := shared_reversed_sublist.map (halfE childCentre)
  change ((reverseEdges sharedOddEdges).map (halfE childCentre)).Sublist
    ((edgesFrom (q + F2Word.sum (evenBottom parent) + F2Word.sum (evenRight parent))
      ((evenBottom parent).map Unit4.neg)).map (halfE childCentre)) at hm
  rw [Terra1P0Q1ReflectedOrdered.half_reverse, ← edgesFrom_neg_half, turned_side_anchors.2] at hm
  simp only [List.map_map, Function.comp_def, Unit4.neg_neg'] at hm
  exact hm

/-- Exact physical membership and both directed ordered paths at P[0]/Q[3]. -/
theorem actual_reflected_interface :
    (∀ e, e ∈ turnedOddEdges ↔
      e ∈ CellTile.boundaryEdges (shift (cellTileOf (oddTile parent)) ((oddP node).getD 0 0)) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (shift (cellTileOf (evenTile parent)) ((oddQ node).getD 3 0))) ∧
    turnedOddEdges.Sublist (edgesFrom
      (((oddP node).getD 0 0) + F2Word.sum (oddBottom parent) + F2Word.sum (oddRight parent))
      ((oddBottom parent).map Unit4.neg)) ∧
    (reverseEdges turnedOddEdges).Sublist (edgesFrom ((oddQ node).getD 3 0) (evenBottom parent)) :=
  ⟨mem_turnedOddEdges, turned_on_odd_top, turned_reverse_on_even_bottom⟩

#print axioms target_offsets
#print axioms target_placement_chart
#print axioms reflected_shared_iff
#print axioms mem_turnedOddEdges
#print axioms turned_side_anchors
#print axioms turned_on_odd_top
#print axioms turned_reverse_on_even_bottom
#print axioms actual_reflected_interface

end FLatticePaper.Tiles.Terra1P1Q0ReflectedP0Q3
