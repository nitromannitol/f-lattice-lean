import FLatticePaper.Tiles.LiteralOneTwo.Terra1EvenOneTwoP1Q1
import FLatticePaper.Tiles.LiteralOneTwo.Terra1EvenOneTwoP3Q0

set_option maxRecDepth 4096

namespace FLatticePaper.Tiles.Terra1EvenOneTwoP2Q0

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause StandardBoundary BoundaryWalks SiteStrings SurgicalWeak ChildGlue FourWalks
open ThreeOneOddOrderedDispatch Terra1EvenOneTwoP0Q0 Terra1EvenOneTwoP1Q1
open Terra1EvenOneTwoP3Q1

abbrev targetP : Site := Terra1EvenOneTwoP2Q1.p2
abbrev targetQ : Site := q0
def targetOddCells : CellTile := shift (cellTileOf (oddTile oddParent)) targetP
def targetEvenCells : CellTile := shift (cellTileOf (evenTile evenParent)) targetQ

/-- The actual P[1]/Q[1] to P[2]/Q[0] placement chart. -/
theorem placement_chart :
    pMate 1 = 2 ∧ qMate 1 = 0 ∧ centre = (6,22) ∧
    targetP = (1,5) ∧ targetQ = (10,4) ∧
    centre - targetP = halfTurnCentre (oddTile oddParent) + p1 ∧
    centre - targetQ = halfTurnCentre (evenTile evenParent) + q1 := by
  obtain ⟨hpidx, _, hp, _, hc, _, hpchart, _⟩ := Terra1EvenOneTwoP2Q1.mate_chart
  obtain ⟨_, hqidx, _, hq, _, hqchart⟩ := Terra1EvenOneTwoP3Q0.mate_chart
  exact ⟨hpidx, hqidx, hc, hp, hq, hpchart, hqchart⟩

/-- Turn the checked source list about the actual even-child centre. -/
def turnedOdd : List (Site × Site) := Terra1EvenOneTwoP1Q1.sharedOdd.map (halfE centre)

theorem reflected_physical_iff (e : Site × Site) :
    (halfE centre e ∈ targetOddCells.boundaryEdges ∧
      ((halfE centre e).2,(halfE centre e).1) ∈ targetEvenCells.boundaryEdges) ↔
    (e ∈ Terra1EvenOneTwoP1Q1.oddCells.boundaryEdges ∧
      (e.2,e.1) ∈ Terra1EvenOneTwoP1Q1.evenCells.boundaryEdges) := by
  have ho := Terra1P0Q1ReflectedOrdered.reflected_boundary_iff
    (cellTileOf (oddTile oddParent)) p1 targetP centre _
    placement_chart.2.2.2.2.2.1 parent_boundary_halfturns.1 e
  have he := Terra1P0Q1ReflectedOrdered.reflected_boundary_iff
    (cellTileOf (evenTile evenParent)) q1 targetQ centre _
    placement_chart.2.2.2.2.2.2 parent_boundary_halfturns.2 (e.2,e.1)
  change halfE centre e ∈ targetOddCells.boundaryEdges ↔
    e ∈ Terra1EvenOneTwoP1Q1.oddCells.boundaryEdges at ho
  change halfE centre (e.2,e.1) ∈ targetEvenCells.boundaryEdges ↔
    (e.2,e.1) ∈ Terra1EvenOneTwoP1Q1.evenCells.boundaryEdges at he
  rw [show ((halfE centre e).2,(halfE centre e).1) = halfE centre (e.2,e.1) from rfl, ho, he]

theorem odd_physical_iff (e : Site × Site) :
    e ∈ turnedOdd ↔ e ∈ targetOddCells.boundaryEdges ∧ (e.2,e.1) ∈ targetEvenCells.boundaryEdges := by
  unfold turnedOdd
  rw [List.mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact (reflected_physical_iff f).2 ((Terra1EvenOneTwoP1Q1.odd_physical_iff f).1 hf)
  · intro he
    refine ⟨halfE centre e, ?_, by simp [halfE]⟩
    apply (Terra1EvenOneTwoP1Q1.odd_physical_iff _).2
    apply (reflected_physical_iff _).1
    simpa [halfE] using he

theorem even_physical_iff (e : Site × Site) :
    e ∈ reverseEdges turnedOdd ↔
      e ∈ targetEvenCells.boundaryEdges ∧ (e.2,e.1) ∈ targetOddCells.boundaryEdges := by
  rw [mem_reverseEdges, odd_physical_iff]
  simp only [Prod.mk.eta, and_comm]

/-- The actual directed mate lists. -/
theorem literal_odd_list :
    turnedOdd = [((9,8),(10,8)), ((10,8),(11,8))] := by
  rw [turnedOdd, Terra1EvenOneTwoP1Q1.literal_shared_list]
  decide +kernel

theorem literal_even_list :
    reverseEdges turnedOdd = [((11,8),(10,8)), ((10,8),(9,8))] := by
  rw [literal_odd_list]
  decide +kernel

/-- The actual target bottom and top anchors are the turned source anchors. -/
theorem target_anchors :
    centre - (p1 + F2Word.sum (oddBottom oddParent) + F2Word.sum (oddRight oddParent)) = targetP ∧
    centre - q1 = targetQ + F2Word.sum (evenBottom evenParent) + F2Word.sum (evenRight evenParent) ∧
    targetP = (1,5) ∧
    targetQ + F2Word.sum (evenBottom evenParent) + F2Word.sum (evenRight evenParent) = (12,8) := by
  rw [actual_anchors.1, actual_offsets.2, placement_chart.2.2.2.1, placement_chart.2.2.2.2.1,
    literal_words.2.2.1, literal_words.2.2.2]
  decide +kernel

/-- The turned odd list is an ordered sublist of the actual placed odd bottom. -/
theorem odd_on_bottom :
    turnedOdd.Sublist (edgesFrom targetP (oddBottom oddParent)) := by
  have hm := odd_on_top.map (halfE centre)
  change turnedOdd.Sublist ((edgesFrom
    (p1 + F2Word.sum (oddBottom oddParent) + F2Word.sum (oddRight oddParent))
    ((oddBottom oddParent).map Unit4.neg)).map (halfE centre)) at hm
  rw [← edgesFrom_neg_half, target_anchors.1] at hm
  simp only [List.map_map, Function.comp_def, Unit4.neg_neg'] at hm
  exact hm

/-- The reversed mate list is an ordered sublist of the actual placed even top. -/
theorem even_on_top :
    (reverseEdges turnedOdd).Sublist
      (edgesFrom (targetQ + F2Word.sum (evenBottom evenParent) + F2Word.sum (evenRight evenParent))
        ((evenBottom evenParent).map Unit4.neg)) := by
  have hm := even_on_bottom.map (halfE centre)
  change ((reverseEdges Terra1EvenOneTwoP1Q1.sharedOdd).map (halfE centre)).Sublist
    ((edgesFrom q1 (evenBottom evenParent)).map (halfE centre)) at hm
  rw [Terra1EvenOneTwoP3Q1.half_reverse, ← edgesFrom_neg_half, target_anchors.2.1] at hm
  exact hm

/-- Exact arbitrary-edge physical membership in both directions. -/
theorem exact_physical_edges (e : Site × Site) :
    (e ∈ targetOddCells.boundaryEdges ∧ (e.2,e.1) ∈ targetEvenCells.boundaryEdges ↔
      e = ((9,8),(10,8)) ∨ e = ((10,8),(11,8))) ∧
    (e ∈ targetEvenCells.boundaryEdges ∧ (e.2,e.1) ∈ targetOddCells.boundaryEdges ↔
      e = ((11,8),(10,8)) ∨ e = ((10,8),(9,8))) := by
  constructor
  · rw [← odd_physical_iff, literal_odd_list]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
  · rw [← even_physical_iff, literal_even_list]
    simp only [List.mem_cons, List.not_mem_nil, or_false]

/-- Exact literal placements, directed physical lists, predicates and anchored sublists. -/
theorem actual_interface :
    phase node = 1 ∧ ¬ IsBase node.dropLast ∧
    regsAt node = (some [Digit.one], some []) ∧
    (evenP node).getD 2 0 = (1,5) ∧ (evenQ node).getD 0 0 = (10,4) ∧
    turnedOdd = [((9,8),(10,8)), ((10,8),(11,8))] ∧
    reverseEdges turnedOdd = [((11,8),(10,8)), ((10,8),(9,8))] ∧
    (∀ e, e ∈ turnedOdd ↔ e ∈ targetOddCells.boundaryEdges ∧ (e.2,e.1) ∈ targetEvenCells.boundaryEdges) ∧
    (∀ e, e ∈ reverseEdges turnedOdd ↔
      e ∈ targetEvenCells.boundaryEdges ∧ (e.2,e.1) ∈ targetOddCells.boundaryEdges) ∧
    turnedOdd.Sublist (edgesFrom targetP (oddBottom oddParent)) ∧
    (reverseEdges turnedOdd).Sublist
      (edgesFrom (targetQ + F2Word.sum (evenBottom evenParent) + F2Word.sum (evenRight evenParent))
        ((evenBottom evenParent).map Unit4.neg)) :=
  ⟨literal_guards.1, literal_guards.2.1, literal_guards.2.2.1,
    placement_chart.2.2.2.1, placement_chart.2.2.2.2.1, literal_odd_list, literal_even_list,
    odd_physical_iff, even_physical_iff, odd_on_bottom, even_on_top⟩

#print axioms placement_chart
#print axioms reflected_physical_iff
#print axioms odd_physical_iff
#print axioms even_physical_iff
#print axioms literal_odd_list
#print axioms literal_even_list
#print axioms target_anchors
#print axioms odd_on_bottom
#print axioms even_on_top
#print axioms exact_physical_edges
#print axioms actual_interface

end FLatticePaper.Tiles.Terra1EvenOneTwoP2Q0
