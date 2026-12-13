import FLatticePaper.Tiles.LiteralOneOne.Terra1P0Q0P0Q2Classification
import FLatticePaper.Tiles.OppositeHorizontalOrder

set_option maxRecDepth 4096

namespace FLatticePaper.Tiles.Terra1P0Q2ReflectedP1Q1

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles
open Standard StandardClause StandardBoundary SiteStrings ChildGlue FourWalks
open ThreeOneOddOrderedDispatch Terra1PhaseZeroLiteral Terra1P0Q1EndpointCounterexample
open Terra1P0Q1HalfTurnPlacement Terra1P0Q0P0Q2Classification

def sourceEvenAnchor : GInt := (oddQ node).getD 2 0
def targetOddAnchor : GInt := (oddP node).getD 1 0
def targetEvenAnchor : GInt := (oddQ node).getD 1 0

/-- The exact P[0]/Q[2] source list definition from the checked source interface. -/
def sourceEdges : List (GInt × GInt) :=
  (edgesFrom p0 (boundaryWordOf (oddBottom parent) (oddRight parent))).filter (fun e =>
    decide ((e.2,e.1) ∈ edgesFrom sourceEvenAnchor
      (boundaryWordOf (evenBottom parent) (evenRight parent))))

/-- The exact previously checked source-interface theorem, exposed as a premise. -/
def SourceInterface : Prop :=
  sourceEdges = [((14,13),(13,13)), ((13,13),(12,13))] ∧
  (∀ e, e ∈ sourceEdges ↔ e ∈ FixedInterfaceExact.sharedEdges (oddCells 0) (evenCells 2)) ∧
  sourceEdges.Sublist (edgesFrom (p0 + F2Word.sum (oddBottom parent) + F2Word.sum (oddRight parent))
    ((oddBottom parent).map Unit4.neg)) ∧
  (reverseEdges sourceEdges).Sublist (edgesFrom sourceEvenAnchor (evenBottom parent))

/-- The actual P[1]/Q[1] target offsets and P[0]/Q[2] source offset. -/
theorem target_offsets : targetOddAnchor = (-4,10) ∧ targetEvenAnchor = (7,3) ∧
    sourceEvenAnchor = (7,11) :=
  ⟨pair_offsets.2.1, pair_offsets.2.2.2.1, pair_offsets.2.2.2.2.1⟩

/-- The checked common turn sends the two source placements to P[1]/Q[1]. -/
theorem target_placement_chart :
    childCentre - targetOddAnchor = halfTurnCentre (oddTile parent) + p0 ∧
    childCentre - targetEvenAnchor = halfTurnCentre (evenTile parent) + sourceEvenAnchor :=
  ⟨mate_charts.1, mate_charts.2.2⟩

/-- The odd-directed target list is the half-turn of the source list. -/
def turnedOddEdges : List (GInt × GInt) := sourceEdges.map (halfE childCentre)

/-- The exact two-edge image follows solely from the saved source-list equality. -/
theorem turned_list_exact (hsrc : SourceInterface) :
    turnedOddEdges = [((4,13),(5,13)), ((5,13),(6,13))] := by
  unfold turnedOddEdges
  rw [hsrc.1]
  rfl

/-- Actual source and target physical edge predicates correspond under the child turn. -/
theorem physical_turn_iff (e : GInt × GInt) :
    halfE childCentre e ∈ FixedInterfaceExact.sharedEdges (oddCells 1) (evenCells 1) ↔
      e ∈ FixedInterfaceExact.sharedEdges (oddCells 0) (evenCells 2) :=
  mate_edge_iff ((oddP node).getD 0 0) ((oddP node).getD 1 0)
    ((oddQ node).getD 2 0) ((oddQ node).getD 1 0) mate_charts.1 mate_charts.2.2 e

/-- The turned list is exactly the actual target physical odd-directed interface. -/
theorem mem_turnedOddEdges (hsrc : SourceInterface) (e : GInt × GInt) :
    e ∈ turnedOddEdges ↔ e ∈ FixedInterfaceExact.sharedEdges (oddCells 1) (evenCells 1) := by
  unfold turnedOddEdges
  rw [List.mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact (physical_turn_iff f).2 ((hsrc.2.1 f).1 hf)
  · intro he
    refine ⟨halfE childCentre e, ?_, by simp [halfE]⟩
    apply (hsrc.2.1 _).2
    apply (physical_turn_iff _).1
    simpa [halfE] using he

/-- The source odd-top and even-bottom starts turn to the target bottom and top. -/
theorem turned_side_anchors :
    childCentre - (p0 + F2Word.sum (oddBottom parent) + F2Word.sum (oddRight parent)) =
      targetOddAnchor ∧
    childCentre - sourceEvenAnchor =
      targetEvenAnchor + F2Word.sum (evenBottom parent) + F2Word.sum (evenRight parent) := by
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

/-- The turned odd-directed list is ordered on the actual target odd bottom. -/
theorem turned_on_odd_bottom (hsrc : SourceInterface) :
    turnedOddEdges.Sublist (edgesFrom targetOddAnchor (oddBottom parent)) := by
  have hm := hsrc.2.2.1.map (halfE childCentre)
  change turnedOddEdges.Sublist
    ((edgesFrom (p0 + F2Word.sum (oddBottom parent) + F2Word.sum (oddRight parent))
      ((oddBottom parent).map Unit4.neg)).map (halfE childCentre)) at hm
  rw [← edgesFrom_neg_half, turned_side_anchors.1] at hm
  simp only [List.map_map, Function.comp_def, Unit4.neg_neg'] at hm
  exact hm

/-- Its reversed even-directed list is ordered on the actual target even top. -/
theorem turned_reverse_on_even_top (hsrc : SourceInterface) :
    (reverseEdges turnedOddEdges).Sublist (edgesFrom
      (targetEvenAnchor + F2Word.sum (evenBottom parent) + F2Word.sum (evenRight parent))
      ((evenBottom parent).map Unit4.neg)) := by
  have hm := hsrc.2.2.2.map (halfE childCentre)
  change ((reverseEdges sourceEdges).map (halfE childCentre)).Sublist
    ((edgesFrom sourceEvenAnchor (evenBottom parent)).map (halfE childCentre)) at hm
  rw [Terra1P0Q1ReflectedOrdered.half_reverse, ← edgesFrom_neg_half, turned_side_anchors.2] at hm
  exact hm

/-- Exact target list, actual physical membership, and both canonical sublists. -/
theorem actual_target_interface (hsrc : SourceInterface) :
    turnedOddEdges = [((4,13),(5,13)), ((5,13),(6,13))] ∧
    (∀ e, e ∈ turnedOddEdges ↔ e ∈ FixedInterfaceExact.sharedEdges (oddCells 1) (evenCells 1)) ∧
    turnedOddEdges.Sublist (edgesFrom ((oddP node).getD 1 0) (oddBottom parent)) ∧
    (reverseEdges turnedOddEdges).Sublist (edgesFrom
      (((oddQ node).getD 1 0) + F2Word.sum (evenBottom parent) + F2Word.sum (evenRight parent))
      ((evenBottom parent).map Unit4.neg)) :=
  ⟨turned_list_exact hsrc, mem_turnedOddEdges hsrc,
    turned_on_odd_bottom hsrc, turned_reverse_on_even_top hsrc⟩

#print axioms target_offsets
#print axioms target_placement_chart
#print axioms turned_list_exact
#print axioms physical_turn_iff
#print axioms mem_turnedOddEdges
#print axioms turned_side_anchors
#print axioms turned_on_odd_bottom
#print axioms turned_reverse_on_even_top
#print axioms actual_target_interface

end FLatticePaper.Tiles.Terra1P0Q2ReflectedP1Q1
