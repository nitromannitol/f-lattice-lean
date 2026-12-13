import FLatticePaper.Tiles.LiteralOneTwo.Terra1EvenOneTwoP0Q1

set_option maxRecDepth 4096

namespace FLatticePaper.Tiles.Terra1EvenOneTwoP3Q0

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause StandardBoundary BoundaryWalks SiteStrings SurgicalWeak ChildGlue
open Terra1EvenOneTwoP0Q0 Terra1EvenOneTwoP3Q1

def oddSites : Finset Site := shift (oddTile oddParent) targetP
def evenSites : Finset Site := shift (evenTile evenParent) q0
def oddPlacedCells : CellTile := shift (cellTileOf (oddTile oddParent)) targetP
def evenPlacedCells : CellTile := shift (cellTileOf (evenTile evenParent)) q0

/-- The checked phase-one involutions map source P[0]/Q[1] to P[3]/Q[0]. -/
theorem mate_chart :
    pMate 0 = 3 ∧ qMate 1 = 0 ∧ targetP = (-2,12) ∧ q0 = (10,4) ∧
    centre - targetP = halfTurnCentre (oddTile oddParent) + p0 ∧
    centre - q0 = halfTurnCentre (evenTile evenParent) + Terra1EvenOneTwoP0Q1.q1 := by
  refine ⟨rfl, rfl, target_chart.2.2.1, literal_offsets.2, target_chart.2.2.2.2.1, ?_⟩
  simpa [qMate, q0, Terra1EvenOneTwoP0Q1.q1] using index_mates.2 1

/-- Actual translated sites are separated by their parent y bounds. -/
theorem site_y_bounds :
    (∀ z ∈ oddSites, 12 ≤ z.2) ∧ (∀ z ∈ evenSites, z.2 ≤ 8) := by
  constructor
  · intro z hz
    change z ∈ shift (oddTile oddParent) targetP at hz
    rw [Standard.mem_shift] at hz
    have h := (ClosedPathExcluded.site_box_odd oddParent (z - targetP) hz).2.2.1
    rw [mate_chart.2.2.1] at h
    norm_num [Prod.snd_sub] at h
    omega
  · intro z hz
    change z ∈ shift (evenTile evenParent) q0 at hz
    rw [Standard.mem_shift] at hz
    have h := (ClosedPathExcluded.site_box_even evenParent (z - q0) hz).2.2.2
    have hf : fracEven evenParent = ⟨1,3⟩ := by decide +kernel
    rw [hf, mate_chart.2.2.2.1] at h
    norm_num [Prod.snd_sub] at h
    omega

/-- The actual mate site tiles are disjoint. -/
theorem sites_disjoint : Disjoint oddSites evenSites := by
  apply Finset.disjoint_left.mpr
  intro z ho he
  have h1 := site_y_bounds.1 z ho
  have h2 := site_y_bounds.2 z he
  omega

/-- Both physical directed shared-edge sets are empty. -/
theorem odd_physical_empty :
    FixedInterfaceExact.sharedEdges oddPlacedCells evenPlacedCells = ∅ :=
  Terra1P0Q0P0Q2Classification.no_edges_of_disjoint (oddTile oddParent) (evenTile evenParent)
    targetP q0 sites_disjoint

theorem even_physical_empty :
    FixedInterfaceExact.sharedEdges evenPlacedCells oddPlacedCells = ∅ :=
  Terra1P0Q0P0Q2Classification.no_edges_of_disjoint (evenTile evenParent) (oddTile oddParent)
    q0 targetP sites_disjoint.symm

/-- Literal node, register words, actual mate offsets, sites, and physical predicates. -/
theorem actual_interface :
    phase node = 1 ∧ ¬ IsBase node.dropLast ∧
    regsAt node = (some [Digit.one], some []) ∧
    (evenP node).getD 3 0 = (-2,12) ∧ (evenQ node).getD 0 0 = (10,4) ∧
    Disjoint (shift (oddTile [Digit.one]) ((evenP node).getD 3 0))
      (shift (evenTile []) ((evenQ node).getD 0 0)) ∧
    FixedInterfaceExact.sharedEdges
      (shift (cellTileOf (oddTile [Digit.one])) ((evenP node).getD 3 0))
      (shift (cellTileOf (evenTile [])) ((evenQ node).getD 0 0)) = ∅ ∧
    FixedInterfaceExact.sharedEdges
      (shift (cellTileOf (evenTile [])) ((evenQ node).getD 0 0))
      (shift (cellTileOf (oddTile [Digit.one])) ((evenP node).getD 3 0)) = ∅ :=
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
#print axioms site_y_bounds
#print axioms sites_disjoint
#print axioms odd_physical_empty
#print axioms even_physical_empty
#print axioms actual_interface
#print axioms no_directed_shared_edges

end FLatticePaper.Tiles.Terra1EvenOneTwoP3Q0
