import FLatticePaper.Tiles.LiteralOneOne.Terra1P0Q1HalfTurnPlacement
import FLatticePaper.Tiles.LiteralOneOne.Terra1P0Q1SelectedOrdered

set_option maxRecDepth 4096

namespace FLatticePaper.Tiles.Terra1P0Q1ReflectedOrdered

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles
open Standard StandardClause StandardBoundary SiteStrings ChildGlue FourWalks
open ThreeOneOddOrderedDispatch Terra1PhaseZeroLiteral Terra1P0Q1EndpointCounterexample
open Terra1P0Q1HalfTurnPlacement Terra1P0Q1SelectedOrdered

def targetOddAnchor : GInt := (oddP node).getD 1 0
def targetEvenAnchor : GInt := (oddQ node).getD 2 0
def targetOddCells : CellTile := shift (cellTileOf (oddTile parent)) targetOddAnchor
def targetEvenCells : CellTile := shift (cellTileOf (evenTile parent)) targetEvenAnchor

/-- The half-turn preserves each directed edge's direction as an affine image. -/
def turnedEvenEdges : List (GInt × GInt) := sharedEvenEdges.map (halfE childCentre)

/-- A placed physical boundary is transported by an exact half-turn placement chart. -/
theorem reflected_boundary_iff (T : CellTile) (a b c z : GInt)
    (hchart : c - b = z + a)
    (hsym : ∀ e ∈ T.boundaryEdges, halfE z e ∈ T.boundaryEdges) (e : GInt × GInt) :
    halfE c e ∈ CellTile.boundaryEdges (shift T b) ↔ e ∈ CellTile.boundaryEdges (shift T a) := by
  rw [AltItem5.mem_boundaryEdges_shift, AltItem5.mem_boundaryEdges_shift]
  have hz : z = c - b - a := by rw [hchart]; abel
  have hmap : ((halfE c e).1 - b, (halfE c e).2 - b) =
      halfE z (e.1 - a, e.2 - a) := by
    rw [hz]
    apply Prod.ext <;> simp only [halfE] <;> abel
  rw [hmap]
  constructor
  · intro h
    have hh := hsym _ h
    simpa [halfE] using hh
  · intro h
    exact hsym _ h

/-- The common half-turn identifies both even-directed physical interfaces. -/
theorem reflected_shared_iff (e : GInt × GInt) :
    (halfE childCentre e ∈ targetEvenCells.boundaryEdges ∧
      ((halfE childCentre e).2,(halfE childCentre e).1) ∈ targetOddCells.boundaryEdges) ↔
    (e ∈ CellTile.boundaryEdges (shift (cellTileOf (evenTile parent)) q1) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (shift (cellTileOf (oddTile parent)) p0)) := by
  have hp : childCentre - targetOddAnchor = halfTurnCentre (oddTile parent) + p0 :=
    actual_reflected_placements.1
  have hq : childCentre - targetEvenAnchor = halfTurnCentre (evenTile parent) + q1 :=
    actual_reflected_placements.2
  have he := reflected_boundary_iff (cellTileOf (evenTile parent)) q1 targetEvenAnchor
    childCentre _ hq parent_boundary_halfturns.2 e
  have ho := reflected_boundary_iff (cellTileOf (oddTile parent)) p0 targetOddAnchor
    childCentre _ hp parent_boundary_halfturns.1 (e.2,e.1)
  change halfE childCentre e ∈ targetEvenCells.boundaryEdges ↔
    e ∈ CellTile.boundaryEdges (shift (cellTileOf (evenTile parent)) q1) at he
  change halfE childCentre (e.2,e.1) ∈ targetOddCells.boundaryEdges ↔
    (e.2,e.1) ∈ CellTile.boundaryEdges (shift (cellTileOf (oddTile parent)) p0) at ho
  rw [show ((halfE childCentre e).2,(halfE childCentre e).1) =
      halfE childCentre (e.2,e.1) from rfl, he, ho]

/-- The turned even-directed list is exactly the target physical shared interface. -/
theorem mem_turnedEvenEdges (e : GInt × GInt) :
    e ∈ turnedEvenEdges ↔
      e ∈ targetEvenCells.boundaryEdges ∧ (e.2,e.1) ∈ targetOddCells.boundaryEdges := by
  unfold turnedEvenEdges
  rw [List.mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact (reflected_shared_iff f).2 ((mem_sharedEvenEdges f).1 hf)
  · intro he
    refine ⟨halfE childCentre e, ?_, by simp [halfE]⟩
    apply (mem_sharedEvenEdges _).2
    apply (reflected_shared_iff _).1
    simpa [halfE] using he

/-- Half-turn commutes with reversing list order and edge direction. -/
theorem half_reverse (xs : List (GInt × GInt)) :
    (reverseEdges xs).map (halfE childCentre) = reverseEdges (xs.map (halfE childCentre)) := by
  simp [reverseEdges, List.map_reverse, List.map_map, Function.comp_def, halfE, edgeRev]

/-- The target side anchors are the half-turns of the source starts. -/
theorem turned_side_anchors :
    childCentre - (q1 + F2Word.sum (evenBottom parent)) =
      targetEvenAnchor + F2Word.sum (evenRight parent) ∧
    childCentre - (p0 + F2Word.sum (oddRight parent)) =
      targetOddAnchor + F2Word.sum (oddBottom parent) := by
  have hp : childCentre - targetOddAnchor = halfTurnCentre (oddTile parent) + p0 :=
    actual_reflected_placements.1
  have hq : childCentre - targetEvenAnchor = halfTurnCentre (evenTile parent) + q1 :=
    actual_reflected_placements.2
  rw [parent_centres_eq_boundary_sums.1] at hp
  rw [parent_centres_eq_boundary_sums.2] at hq
  have hp' := sub_eq_iff_eq_add.mp hp
  have hq' := sub_eq_iff_eq_add.mp hq
  constructor
  · rw [hq']
    abel
  · rw [hp']
    abel

/-- The even-directed image is on the actual Q[2] even-left path. -/
theorem turned_on_even_left :
    turnedEvenEdges.Sublist (edgesFrom (targetEvenAnchor + F2Word.sum (evenRight parent))
      ((evenRight parent).map Unit4.neg)) := by
  have hs : sharedEvenEdges.Sublist (edgesFrom (q1 + F2Word.sum (evenBottom parent)) (evenRight parent)) :=
    List.filter_sublist
  have hm := hs.map (halfE childCentre)
  change turnedEvenEdges.Sublist ((edgesFrom (q1 + F2Word.sum (evenBottom parent))
    (evenRight parent)).map (halfE childCentre)) at hm
  rw [← edgesFrom_neg_half, turned_side_anchors.1] at hm
  exact hm

/-- Its reversed odd-directed list is on the actual P[1] odd-right path. -/
theorem turned_reverse_on_odd_right :
    (reverseEdges turnedEvenEdges).Sublist
      (edgesFrom (targetOddAnchor + F2Word.sum (oddBottom parent)) (oddRight parent)) := by
  have hm := selected_reversed_sublist.map (halfE childCentre)
  change ((reverseEdges sharedEvenEdges).map (halfE childCentre)).Sublist
    ((edgesFrom (p0 + F2Word.sum (oddRight parent))
      ((oddRight parent).map Unit4.neg)).map (halfE childCentre)) at hm
  rw [half_reverse, ← edgesFrom_neg_half, turned_side_anchors.2] at hm
  simp only [List.map_map, Function.comp_def, Unit4.neg_neg'] at hm
  exact hm

/-- Exact physical membership and both directed ordered paths at P[1]/Q[2]. -/
theorem actual_reflected_interface :
    (∀ e, e ∈ turnedEvenEdges ↔
      e ∈ CellTile.boundaryEdges (shift (cellTileOf (evenTile parent)) ((oddQ node).getD 2 0)) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (shift (cellTileOf (oddTile parent)) ((oddP node).getD 1 0))) ∧
    turnedEvenEdges.Sublist (edgesFrom (((oddQ node).getD 2 0) + F2Word.sum (evenRight parent))
      ((evenRight parent).map Unit4.neg)) ∧
    (reverseEdges turnedEvenEdges).Sublist
      (edgesFrom (((oddP node).getD 1 0) + F2Word.sum (oddBottom parent)) (oddRight parent)) := by
  exact ⟨mem_turnedEvenEdges, turned_on_even_left, turned_reverse_on_odd_right⟩

#print axioms reflected_boundary_iff
#print axioms reflected_shared_iff
#print axioms mem_turnedEvenEdges
#print axioms half_reverse
#print axioms turned_side_anchors
#print axioms turned_on_even_left
#print axioms turned_reverse_on_odd_right
#print axioms actual_reflected_interface

end FLatticePaper.Tiles.Terra1P0Q1ReflectedOrdered
