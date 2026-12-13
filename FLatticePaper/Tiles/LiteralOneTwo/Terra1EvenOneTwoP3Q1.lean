import FLatticePaper.Tiles.LiteralOneTwo.Terra1EvenOneTwoP0Q0
import FLatticePaper.Tiles.LiteralOneOne.Terra1P0Q1ReflectedOrdered

set_option maxRecDepth 4096

namespace FLatticePaper.Tiles.Terra1EvenOneTwoP3Q1

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause StandardBoundary BoundaryWalks SiteStrings ChildGlue FourWalks
open ThreeOneOddOrderedDispatch Terra1EvenOneTwoP0Q0

def centre : GInt := (6,22)
def targetP : Site := (evenP node).getD 3 0
def targetQ : Site := (evenQ node).getD 1 0
def targetOddCells : CellTile := shift (cellTileOf (oddTile oddParent)) targetP
def targetEvenCells : CellTile := shift (cellTileOf (evenTile evenParent)) targetQ

def pMate (i : Fin 4) : Fin 4 := ![3,2,1,0] i
def qMate (i : Fin 2) : Fin 2 := ![1,0] i

/-- The full actual phase-one placement tables, before selecting a mate. -/
theorem offset_tables :
    evenP node = [(0,0),(-3,7),(1,5),(-2,12)] ∧
    evenQ node = [(10,4),(-6,14)] := by
  constructor <;> decide +kernel

/-- The two actual parent centres and the child centre. -/
theorem actual_centres :
    halfTurnCentre (oddTile oddParent) = (8,10) ∧
    halfTurnCentre (evenTile evenParent) = (2,4) ∧
    halfTurnCentre (evenTile node) = centre := by
  constructor
  · rw [SiteHullOdd.centre_odd]
    decide +kernel
  constructor
  · rw [SiteHullEven.centre_even]
    decide +kernel
  · rw [SiteHullEven.centre_even]
    decide +kernel

/-- Exact phase-one P and Q index involutions around the same child centre. -/
theorem index_mates :
    (∀ i : Fin 4, centre - (evenP node).getD (pMate i).val 0 =
      halfTurnCentre (oddTile oddParent) + (evenP node).getD i.val 0) ∧
    (∀ j : Fin 2, centre - (evenQ node).getD (qMate j).val 0 =
      halfTurnCentre (evenTile evenParent) + (evenQ node).getD j.val 0) := by
  rw [actual_centres.1, actual_centres.2.1, offset_tables.1, offset_tables.2]
  constructor <;> decide +kernel

/-- The actual images of source P[0]/Q[0] are target P[3]/Q[1]. -/
theorem target_chart :
    pMate 0 = 3 ∧ qMate 0 = 1 ∧ targetP = (-2,12) ∧ targetQ = (-6,14) ∧
    centre - targetP = halfTurnCentre (oddTile oddParent) + p0 ∧
    centre - targetQ = halfTurnCentre (evenTile evenParent) + q0 ∧
    MixedOverlapStrings.chooseEven true 3 1 = (1,3) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, by decide⟩
  · rw [targetP, offset_tables.1]; rfl
  · rw [targetQ, offset_tables.2]; rfl
  · simpa [pMate, targetP, p0] using index_mates.1 0
  · simpa [qMate, targetQ, q0] using index_mates.2 0

/-- Same-parent centre formulas used by the physical boundary half turn. -/
theorem parent_centres_eq_boundary_sums :
    halfTurnCentre (oddTile oddParent) = F2Word.sum (oddBottom oddParent) + F2Word.sum (oddRight oddParent) ∧
    halfTurnCentre (evenTile evenParent) = F2Word.sum (evenBottom evenParent) + F2Word.sum (evenRight evenParent) := by
  constructor
  · rw [SiteHullOdd.centre_odd, H3Data.sum_oddBottom_eq, H3Data.sum_oddRight_eq]
    decide +kernel
  · rw [SiteHullEven.centre_even, H3Data.sum_evenBottom_eq, H3Data.sum_evenRight_eq]
    decide +kernel

theorem parent_boundary_halfturns :
    (∀ e ∈ (cellTileOf (oddTile oddParent)).boundaryEdges,
      halfE (halfTurnCentre (oddTile oddParent)) e ∈ (cellTileOf (oddTile oddParent)).boundaryEdges) ∧
    (∀ e ∈ (cellTileOf (evenTile evenParent)).boundaryEdges,
      halfE (halfTurnCentre (evenTile evenParent)) e ∈ (cellTileOf (evenTile evenParent)).boundaryEdges) := by
  constructor
  · rw [parent_centres_eq_boundary_sums.1]
    exact SeamSymm.symm_odd oddParent
  · rw [parent_centres_eq_boundary_sums.2]
    exact SeamSymm.symm_even evenParent

/-- The checked source list is turned about the common actual child centre. -/
def turnedOdd : List (Site × Site) := sharedOdd.map (halfE centre)

theorem reflected_physical_iff (e : Site × Site) :
    (halfE centre e ∈ targetOddCells.boundaryEdges ∧
      ((halfE centre e).2,(halfE centre e).1) ∈ targetEvenCells.boundaryEdges) ↔
    (e ∈ oddCells.boundaryEdges ∧ (e.2,e.1) ∈ evenCells.boundaryEdges) := by
  have ho := Terra1P0Q1ReflectedOrdered.reflected_boundary_iff
    (cellTileOf (oddTile oddParent)) p0 targetP centre _
    target_chart.2.2.2.2.1 parent_boundary_halfturns.1 e
  have he := Terra1P0Q1ReflectedOrdered.reflected_boundary_iff
    (cellTileOf (evenTile evenParent)) q0 targetQ centre _
    target_chart.2.2.2.2.2.1 parent_boundary_halfturns.2 (e.2,e.1)
  change halfE centre e ∈ targetOddCells.boundaryEdges ↔ e ∈ oddCells.boundaryEdges at ho
  change halfE centre (e.2,e.1) ∈ targetEvenCells.boundaryEdges ↔ (e.2,e.1) ∈ evenCells.boundaryEdges at he
  rw [show ((halfE centre e).2,(halfE centre e).1) = halfE centre (e.2,e.1) from rfl, ho, he]

theorem odd_physical_iff (e : Site × Site) :
    e ∈ turnedOdd ↔ e ∈ targetOddCells.boundaryEdges ∧ (e.2,e.1) ∈ targetEvenCells.boundaryEdges := by
  unfold turnedOdd
  rw [List.mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact (reflected_physical_iff f).2 ((Terra1EvenOneTwoP0Q0.odd_physical_iff f).1 hf)
  · intro he
    refine ⟨halfE centre e, ?_, by simp [halfE]⟩
    apply (Terra1EvenOneTwoP0Q0.odd_physical_iff _).2
    apply (reflected_physical_iff _).1
    simpa [halfE] using he

theorem even_physical_iff (e : Site × Site) :
    e ∈ reverseEdges turnedOdd ↔
      e ∈ targetEvenCells.boundaryEdges ∧ (e.2,e.1) ∈ targetOddCells.boundaryEdges := by
  rw [mem_reverseEdges, odd_physical_iff]
  simp only [Prod.mk.eta, and_comm]

/-- The literal P[3]/Q[1] shared odd-directed list. -/
theorem literal_turned_list :
    turnedOdd = [((-4,18),(-4,17)), ((-3,16),(-3,15))] := by
  rw [turnedOdd, literal_shared_list]
  decide +kernel

theorem half_reverse (c : GInt) (xs : List (GInt × GInt)) :
    (reverseEdges xs).map (halfE c) = reverseEdges (xs.map (halfE c)) := by
  simp [reverseEdges, List.map_reverse, List.map_map, Function.comp_def, halfE, edgeRev]

/-- Both target starts are the half-turns of the actual source starts. -/
theorem target_side_anchors :
    centre - (p0 + F2Word.sum (oddBottom oddParent)) = targetP + F2Word.sum (oddRight oddParent) ∧
    centre - (q0 + F2Word.sum (evenRight evenParent)) = targetQ + F2Word.sum (evenBottom evenParent) ∧
    targetP + F2Word.sum (oddRight oddParent) = (-4,19) ∧
    targetQ + F2Word.sum (evenBottom evenParent) = (-3,14) := by
  rw [literal_anchors.1, literal_anchors.2, target_chart.2.2.1, target_chart.2.2.2.1,
    literal_words.2.1, literal_words.2.2.1]
  decide +kernel

theorem odd_on_left :
    turnedOdd.Sublist (edgesFrom (targetP + F2Word.sum (oddRight oddParent))
      ((oddRight oddParent).map Unit4.neg)) := by
  have hm := odd_on_right.map (halfE centre)
  change turnedOdd.Sublist ((edgesFrom (p0 + F2Word.sum (oddBottom oddParent))
    (oddRight oddParent)).map (halfE centre)) at hm
  rw [← edgesFrom_neg_half, target_side_anchors.1] at hm
  exact hm

theorem even_on_right :
    (reverseEdges turnedOdd).Sublist (edgesFrom (targetQ + F2Word.sum (evenBottom evenParent))
      (evenRight evenParent)) := by
  have hm := even_on_left.map (halfE centre)
  change ((reverseEdges sharedOdd).map (halfE centre)).Sublist
    ((edgesFrom (q0 + F2Word.sum (evenRight evenParent))
      ((evenRight evenParent).map Unit4.neg)).map (halfE centre)) at hm
  rw [half_reverse, ← edgesFrom_neg_half, target_side_anchors.2.1] at hm
  simp only [List.map_map, Function.comp_def, Unit4.neg_neg'] at hm
  exact hm

/-- Exact target physical predicates and the two actual anchored canonical orders. -/
theorem actual_interface :
    halfTurnCentre (evenTile node) = centre ∧ targetP = (-2,12) ∧ targetQ = (-6,14) ∧
    turnedOdd = [((-4,18),(-4,17)), ((-3,16),(-3,15))] ∧
    (∀ e, e ∈ turnedOdd ↔ e ∈ targetOddCells.boundaryEdges ∧ (e.2,e.1) ∈ targetEvenCells.boundaryEdges) ∧
    (∀ e, e ∈ reverseEdges turnedOdd ↔
      e ∈ targetEvenCells.boundaryEdges ∧ (e.2,e.1) ∈ targetOddCells.boundaryEdges) ∧
    turnedOdd.Sublist (edgesFrom (targetP + F2Word.sum (oddRight oddParent))
      ((oddRight oddParent).map Unit4.neg)) ∧
    (reverseEdges turnedOdd).Sublist (edgesFrom (targetQ + F2Word.sum (evenBottom evenParent))
      (evenRight evenParent)) :=
  ⟨actual_centres.2.2, target_chart.2.2.1, target_chart.2.2.2.1, literal_turned_list,
    odd_physical_iff, even_physical_iff, odd_on_left, even_on_right⟩

#print axioms offset_tables
#print axioms actual_centres
#print axioms index_mates
#print axioms target_chart
#print axioms parent_centres_eq_boundary_sums
#print axioms parent_boundary_halfturns
#print axioms reflected_physical_iff
#print axioms odd_physical_iff
#print axioms even_physical_iff
#print axioms literal_turned_list
#print axioms half_reverse
#print axioms target_side_anchors
#print axioms odd_on_left
#print axioms even_on_right
#print axioms actual_interface

end FLatticePaper.Tiles.Terra1EvenOneTwoP3Q1
