import FLatticePaper.Tiles.LiteralOneTwo.Terra1EvenOneTwoP3Q1
import FLatticePaper.Tiles.LiteralOneOne.Terra1P0Q0P0Q2Classification

namespace FLatticePaper.Tiles.Terra1EvenOneTwoP0Q1

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause StandardBoundary BoundaryWalks SurgicalWeak ChildGlue
open Terra1EvenOneTwoP0Q0 Terra1EvenOneTwoP3Q1

def q1 : Site := (evenQ node).getD 1 0
def oddSites : Finset Site := shift (oddTile oddParent) p0
def evenSites : Finset Site := shift (evenTile evenParent) q1
def oddPlacedCells : CellTile := shift (cellTileOf (oddTile oddParent)) p0
def evenPlacedCells : CellTile := shift (cellTileOf (evenTile evenParent)) q1

/-- The actual indexed offsets supplied by the checked phase-one tables. -/
theorem actual_offsets : p0 = (0,0) ∧ q1 = (-6,14) :=
  ⟨literal_offsets.1, target_chart.2.2.2.1⟩

/-- The placed odd and even sites are separated by their actual y bounds. -/
theorem site_y_bounds :
    (∀ z ∈ oddSites, z.2 ≤ 10) ∧ (∀ z ∈ evenSites, 14 ≤ z.2) := by
  constructor
  · intro z hz
    change z ∈ shift (oddTile oddParent) p0 at hz
    rw [Standard.mem_shift] at hz
    have h := (ClosedPathExcluded.site_box_odd oddParent (z - p0) hz).2.2.2
    have hf : fracOdd oddParent = ⟨2,5⟩ := by decide +kernel
    rw [hf, actual_offsets.1] at h
    norm_num [Prod.snd_sub] at h
    exact h
  · intro z hz
    change z ∈ shift (evenTile evenParent) q1 at hz
    rw [Standard.mem_shift] at hz
    have h := (ClosedPathExcluded.site_box_even evenParent (z - q1) hz).2.2.1
    rw [actual_offsets.2] at h
    norm_num [Prod.snd_sub] at h
    omega

/-- The actual placed site tiles share no site. -/
theorem sites_disjoint : Disjoint oddSites evenSites := by
  apply Finset.disjoint_left.mpr
  intro z ho he
  have h1 := site_y_bounds.1 z ho
  have h2 := site_y_bounds.2 z he
  omega

/-- There is no physical odd-directed shared edge. -/
theorem odd_physical_empty :
    FixedInterfaceExact.sharedEdges oddPlacedCells evenPlacedCells = ∅ :=
  Terra1P0Q0P0Q2Classification.no_edges_of_disjoint (oddTile oddParent) (evenTile evenParent)
    p0 q1 sites_disjoint

/-- There is no physical even-directed shared edge. -/
theorem even_physical_empty :
    FixedInterfaceExact.sharedEdges evenPlacedCells oddPlacedCells = ∅ :=
  Terra1P0Q0P0Q2Classification.no_edges_of_disjoint (evenTile evenParent) (oddTile oddParent)
    q1 p0 sites_disjoint.symm

/-- Exact literal phase, parent words, offsets, and both physical predicates. -/
theorem actual_interface :
    phase node = 1 ∧ ¬ IsBase node.dropLast ∧
    regsAt node = (some [Digit.one], some []) ∧
    (evenP node).getD 0 0 = (0,0) ∧ (evenQ node).getD 1 0 = (-6,14) ∧
    Disjoint (shift (oddTile [Digit.one]) ((evenP node).getD 0 0))
      (shift (evenTile []) ((evenQ node).getD 1 0)) ∧
    FixedInterfaceExact.sharedEdges
      (shift (cellTileOf (oddTile [Digit.one])) ((evenP node).getD 0 0))
      (shift (cellTileOf (evenTile [])) ((evenQ node).getD 1 0)) = ∅ ∧
    FixedInterfaceExact.sharedEdges
      (shift (cellTileOf (evenTile [])) ((evenQ node).getD 1 0))
      (shift (cellTileOf (oddTile [Digit.one])) ((evenP node).getD 0 0)) = ∅ :=
  ⟨literal_guards.1, literal_guards.2.1, literal_guards.2.2.1,
    actual_offsets.1, actual_offsets.2, sites_disjoint, odd_physical_empty, even_physical_empty⟩

/-- A typed use retains the exact physical cell-boundary predicates. -/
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

#print axioms actual_offsets
#print axioms site_y_bounds
#print axioms sites_disjoint
#print axioms odd_physical_empty
#print axioms even_physical_empty
#print axioms actual_interface
#print axioms no_directed_shared_edges

end FLatticePaper.Tiles.Terra1EvenOneTwoP0Q1
