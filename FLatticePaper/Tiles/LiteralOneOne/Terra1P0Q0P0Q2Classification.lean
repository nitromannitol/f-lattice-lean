import FLatticePaper.Tiles.LiteralOneOne.Terra1P0Q1ReflectedOrdered
import FLatticePaper.Tiles.ClosedPathDiagonal
import FLatticePaper.Tiles.FixedInterfaceExact

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace FLatticePaper.Tiles.Terra1P0Q0P0Q2Classification

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles
open Standard StandardClause StandardBoundary SiteStrings SiteInduction ChildGlue FourWalks
open Terra1PhaseZeroLiteral Terra1P0Q1EndpointCounterexample Terra1P0Q1HalfTurnPlacement

def oddCells (i : ℕ) : CellTile :=
  shift (cellTileOf (oddTile parent)) ((oddP node).getD i 0)
def evenCells (j : ℕ) : CellTile :=
  shift (cellTileOf (evenTile parent)) ((oddQ node).getD j 0)

/-- The actual two representative and mate offsets. -/
theorem pair_offsets :
    (oddP node).getD 0 0 = (14,6) ∧ (oddP node).getD 1 0 = (-4,10) ∧
    (oddQ node).getD 0 0 = (0,0) ∧ (oddQ node).getD 1 0 = (7,3) ∧
    (oddQ node).getD 2 0 = (7,11) ∧ (oddQ node).getD 3 0 = (14,14) :=
  ⟨literal_offsets.1, by decide +kernel, by decide +kernel, literal_offsets.2,
    by decide +kernel, by decide +kernel⟩

/-- The common child turn takes P[0]/Q[0] to P[1]/Q[3] and P[0]/Q[2] to P[1]/Q[1]. -/
theorem mate_charts :
    childCentre - (oddP node).getD 1 0 = halfTurnCentre (oddTile parent) + (oddP node).getD 0 0 ∧
    childCentre - (oddQ node).getD 3 0 = halfTurnCentre (evenTile parent) + (oddQ node).getD 0 0 ∧
    childCentre - (oddQ node).getD 1 0 = halfTurnCentre (evenTile parent) + (oddQ node).getD 2 0 := by
  rw [parent_centres.1, parent_centres.2]
  decide +kernel

/-- The source P[0]/Q[0] site tiles are separated by their frozen diagonal bounds. -/
theorem p0q0_sites_disjoint :
    Disjoint (shift (oddTile parent) ((oddP node).getD 0 0))
      (shift (evenTile parent) ((oddQ node).getD 0 0)) := by
  apply Finset.disjoint_left.mpr
  intro z ho he
  rw [Standard.mem_shift] at ho he
  have hodd := (ClosedPathDiagonal.diag_odd parent (z - (oddP node).getD 0 0) ho).1
  have heven := (ClosedPathDiagonal.diag_even parent (z - (oddQ node).getD 0 0) he).2.1
  have hf : fracEven parent = ⟨3,7⟩ := by decide +kernel
  rw [pair_offsets.1] at hodd
  rw [pair_offsets.2.2.1, hf] at heven
  simp only [Prod.fst_sub, Prod.snd_sub, sub_zero] at hodd heven
  norm_num at heven
  omega

/-- Disjoint placed site tiles have no physical shared directed edge. -/
theorem no_edges_of_disjoint (T U : Finset GInt) (a b : GInt)
    (hdis : Disjoint (shift T a) (shift U b)) :
    FixedInterfaceExact.sharedEdges (shift (cellTileOf T) a) (shift (cellTileOf U) b) = ∅ := by
  ext e
  simp only [Set.mem_empty_iff_false, iff_false]
  intro he
  change e ∈ CellTile.boundaryEdges (shift (cellTileOf T) a) ∧
    (e.2,e.1) ∈ CellTile.boundaryEdges (shift (cellTileOf U) b) at he
  have hp := (AltItem5.mem_of_boundaryEdge T a e he.1).1
  have hq := (AltItem5.mem_of_boundaryEdge U b (e.2,e.1) he.2).2
  exact (Finset.disjoint_left.mp hdis) hp hq

/-- The representative P[0]/Q[0] has no physical directed shared edge. -/
theorem p0q0_shared_edges_empty : FixedInterfaceExact.sharedEdges (oddCells 0) (evenCells 0) = ∅ :=
  no_edges_of_disjoint (oddTile parent) (evenTile parent)
    ((oddP node).getD 0 0) ((oddQ node).getD 0 0) p0q0_sites_disjoint

/-- Shared odd-directed physical edges transport under any checked mate chart. -/
theorem mate_edge_iff (a a' b b' : GInt)
    (ha : childCentre - a' = halfTurnCentre (oddTile parent) + a)
    (hb : childCentre - b' = halfTurnCentre (evenTile parent) + b) (e : GInt × GInt) :
    (halfE childCentre e ∈ CellTile.boundaryEdges (shift (cellTileOf (oddTile parent)) a') ∧
      ((halfE childCentre e).2,(halfE childCentre e).1) ∈
        CellTile.boundaryEdges (shift (cellTileOf (evenTile parent)) b')) ↔
    (e ∈ CellTile.boundaryEdges (shift (cellTileOf (oddTile parent)) a) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (shift (cellTileOf (evenTile parent)) b)) := by
  have ho := Terra1P0Q1ReflectedOrdered.reflected_boundary_iff
    (cellTileOf (oddTile parent)) a a' childCentre _ ha parent_boundary_halfturns.1 e
  have he := Terra1P0Q1ReflectedOrdered.reflected_boundary_iff
    (cellTileOf (evenTile parent)) b b' childCentre _ hb parent_boundary_halfturns.2 (e.2,e.1)
  rw [show ((halfE childCentre e).2,(halfE childCentre e).1) =
      halfE childCentre (e.2,e.1) from rfl, ho, he]

/-- The half-turn mate P[1]/Q[3] also has no physical shared edge. -/
theorem p1q3_shared_edges_empty : FixedInterfaceExact.sharedEdges (oddCells 1) (evenCells 3) = ∅ := by
  ext e
  simp only [Set.mem_empty_iff_false, iff_false]
  intro he
  change e ∈ (oddCells 1).boundaryEdges ∧ (e.2,e.1) ∈ (evenCells 3).boundaryEdges at he
  have htarget : (halfE childCentre (halfE childCentre e) ∈ (oddCells 1).boundaryEdges ∧
      ((halfE childCentre (halfE childCentre e)).2,(halfE childCentre (halfE childCentre e)).1) ∈
        (evenCells 3).boundaryEdges) := by
    simpa [halfE] using he
  have hsource := (mate_edge_iff ((oddP node).getD 0 0) ((oddP node).getD 1 0)
    ((oddQ node).getD 0 0) ((oddQ node).getD 3 0) mate_charts.1 mate_charts.2.1
    (halfE childCentre e)).1 htarget
  have hnone : halfE childCentre e ∉ FixedInterfaceExact.sharedEdges (oddCells 0) (evenCells 0) := by
    rw [p0q0_shared_edges_empty]
    simp
  exact hnone hsource

/-- P[0]/Q[2] has this concrete odd-directed physical shared edge. -/
theorem p0q2_shared_edge :
    (((14,13),(13,13)) : GInt × GInt) ∈ FixedInterfaceExact.sharedEdges (oddCells 0) (evenCells 2) := by
  constructor
  · apply (placed_edges_iff (cellTileOf (oddTile parent)) ((oddP node).getD 0 0)
      (oddBottom parent) (oddRight parent) (OverlapSides.boundary_odd parent) _).2
    decide +kernel
  · apply (placed_edges_iff (cellTileOf (evenTile parent)) ((oddQ node).getD 2 0)
      (evenBottom parent) (evenRight parent) (OverlapSides.boundary_even parent) _).2
    decide +kernel

/-- The half-turn carries the checked edge to the actual P[1]/Q[1] mate. -/
theorem p1q1_shared_edge :
    (((4,13),(5,13)) : GInt × GInt) ∈ FixedInterfaceExact.sharedEdges (oddCells 1) (evenCells 1) := by
  have h := (mate_edge_iff ((oddP node).getD 0 0) ((oddP node).getD 1 0)
    ((oddQ node).getD 2 0) ((oddQ node).getD 1 0) mate_charts.1 mate_charts.2.2
    (((14,13),(13,13)) : GInt × GInt)).2 p0q2_shared_edge
  have hid : halfE childCentre (((14,13),(13,13)) : GInt × GInt) = ((4,13),(5,13)) := by
    decide +kernel
  rw [hid] at h
  exact h

#print axioms pair_offsets
#print axioms mate_charts
#print axioms p0q0_sites_disjoint
#print axioms no_edges_of_disjoint
#print axioms p0q0_shared_edges_empty
#print axioms mate_edge_iff
#print axioms p1q3_shared_edges_empty
#print axioms p0q2_shared_edge
#print axioms p1q1_shared_edge

end FLatticePaper.Tiles.Terra1P0Q0P0Q2Classification
