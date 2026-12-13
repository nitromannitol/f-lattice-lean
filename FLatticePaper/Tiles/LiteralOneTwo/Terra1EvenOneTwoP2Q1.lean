import FLatticePaper.Tiles.LiteralOneTwo.Terra1EvenOneTwoP1Q0

set_option maxRecDepth 4096

namespace FLatticePaper.Tiles.Terra1EvenOneTwoP2Q1

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause StandardBoundary BoundaryWalks SiteStrings SurgicalWeak ChildGlue
open Terra1EvenOneTwoP0Q0 Terra1EvenOneTwoP3Q1

def p2 : Site := (evenP node).getD 2 0
def oddSites : Finset Site := shift (oddTile oddParent) p2
def evenSites : Finset Site := shift (evenTile evenParent) targetQ
def oddPlacedCells : CellTile := shift (cellTileOf (oddTile oddParent)) p2
def evenPlacedCells : CellTile := shift (cellTileOf (evenTile evenParent)) targetQ

/-- The checked phase-one involutions map source P[1]/Q[0] to P[2]/Q[1]. -/
theorem mate_chart :
    pMate 1 = 2 ∧ qMate 0 = 1 ∧ p2 = (1,5) ∧ targetQ = (-6,14) ∧
    centre = (6,22) ∧ halfTurnCentre (evenTile node) = centre ∧
    centre - p2 = halfTurnCentre (oddTile oddParent) + Terra1EvenOneTwoP1Q0.p1 ∧
    centre - targetQ = halfTurnCentre (evenTile evenParent) + q0 := by
  refine ⟨rfl, rfl, ?_, target_chart.2.2.2.1, rfl, actual_centres.2.2, ?_, ?_⟩
  · rw [p2, offset_tables.1]
    rfl
  · simpa [pMate, p2, Terra1EvenOneTwoP1Q0.p1] using index_mates.1 (⟨1, by decide⟩ : Fin 4)
  · simpa [qMate, targetQ, q0] using index_mates.2 (⟨0, by decide⟩ : Fin 2)

/-- Actual translated sites are separated by their parent x bounds. -/
theorem site_x_bounds :
    (∀ z ∈ oddSites, -1 ≤ z.1) ∧ (∀ z ∈ evenSites, z.1 ≤ -3) := by
  constructor
  · intro z hz
    change z ∈ shift (oddTile oddParent) p2 at hz
    rw [Standard.mem_shift] at hz
    have h := (ClosedPathExcluded.site_box_odd oddParent (z - p2) hz).1
    have hf : fracOdd oddParent = ⟨2,5⟩ := by decide +kernel
    rw [hf, mate_chart.2.2.1] at h
    norm_num [Prod.fst_sub] at h
    omega
  · intro z hz
    change z ∈ shift (evenTile evenParent) targetQ at hz
    rw [Standard.mem_shift] at hz
    have h := (ClosedPathExcluded.site_box_even evenParent (z - targetQ) hz).2.1
    have hf : fracEven evenParent = ⟨1,3⟩ := by decide +kernel
    rw [hf, mate_chart.2.2.2.1] at h
    norm_num [Prod.fst_sub] at h
    omega

/-- The actual mate site tiles are disjoint. -/
theorem sites_disjoint : Disjoint oddSites evenSites := by
  apply Finset.disjoint_left.mpr
  intro z ho he
  have h1 := site_x_bounds.1 z ho
  have h2 := site_x_bounds.2 z he
  omega

theorem odd_physical_empty :
    FixedInterfaceExact.sharedEdges oddPlacedCells evenPlacedCells = ∅ :=
  Terra1P0Q0P0Q2Classification.no_edges_of_disjoint (oddTile oddParent) (evenTile evenParent)
    p2 targetQ sites_disjoint

theorem even_physical_empty :
    FixedInterfaceExact.sharedEdges evenPlacedCells oddPlacedCells = ∅ :=
  Terra1P0Q0P0Q2Classification.no_edges_of_disjoint (evenTile evenParent) (oddTile oddParent)
    targetQ p2 sites_disjoint.symm

/-- Literal node, register words, indexed mate offsets and both physical predicates. -/
theorem actual_interface :
    phase node = 1 ∧ ¬ IsBase node.dropLast ∧
    regsAt node = (some [Digit.one], some []) ∧
    (evenP node).getD 2 0 = (1,5) ∧ (evenQ node).getD 1 0 = (-6,14) ∧
    Disjoint (shift (oddTile [Digit.one]) ((evenP node).getD 2 0))
      (shift (evenTile []) ((evenQ node).getD 1 0)) ∧
    FixedInterfaceExact.sharedEdges
      (shift (cellTileOf (oddTile [Digit.one])) ((evenP node).getD 2 0))
      (shift (cellTileOf (evenTile [])) ((evenQ node).getD 1 0)) = ∅ ∧
    FixedInterfaceExact.sharedEdges
      (shift (cellTileOf (evenTile [])) ((evenQ node).getD 1 0))
      (shift (cellTileOf (oddTile [Digit.one])) ((evenP node).getD 2 0)) = ∅ :=
  ⟨literal_guards.1, literal_guards.2.1, literal_guards.2.2.1,
    mate_chart.2.2.1, mate_chart.2.2.2.1, sites_disjoint, odd_physical_empty, even_physical_empty⟩

/-- Arbitrary directed edges satisfy neither actual physical shared predicate. -/
theorem no_directed_shared_edges (e : Site × Site) :
    ¬ (e ∈ oddPlacedCells.boundaryEdges ∧ (e.2,e.1) ∈ evenPlacedCells.boundaryEdges) ∧
    ¬ (e ∈ evenPlacedCells.boundaryEdges ∧ (e.2,e.1) ∈ oddPlacedCells.boundaryEdges) := by
  constructor
  · intro h
    have he : e ∈ FixedInterfaceExact.sharedEdges oddPlacedCells evenPlacedCells := h
    rw [odd_physical_empty] at he
    exact he
  · intro h
    have he : e ∈ FixedInterfaceExact.sharedEdges evenPlacedCells oddPlacedCells := h
    rw [even_physical_empty] at he
    exact he

#print axioms mate_chart
#print axioms site_x_bounds
#print axioms sites_disjoint
#print axioms odd_physical_empty
#print axioms even_physical_empty
#print axioms actual_interface
#print axioms no_directed_shared_edges

end FLatticePaper.Tiles.Terra1EvenOneTwoP2Q1
