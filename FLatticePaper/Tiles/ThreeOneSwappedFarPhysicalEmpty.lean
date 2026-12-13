import FLatticePaper.Tiles.ThreeOneEvenFarPhysicalEmpty
import FLatticePaper.Tiles.ThreeOneSwappedMiddlePhysicalComplete

/-! Empty physical interfaces of the far swapped first-exit copies. -/
namespace FLatticePaper.Tiles.ThreeOneSwappedFarPhysicalEmpty

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue BoundaryWalks BoundaryTransport ThreeOneHorizontal FixedInterfaceExact
open ThreeOneSwappedMiddleSharedCells

/-- A shared-edge emptiness statement is preserved by the actual quarter-turn placement. -/
theorem rotated_empty (k : ℕ) (i j : Fin 4)
    (hempty : sharedEdges (ThreeOneEvenPeriodNeighborPhysical.cells k i)
      (ThreeOneEvenPeriodNeighborPhysical.cells k j) = ∅) :
    sharedEdges (targetCells k (RotationOffsets.evenPToOddQ true i))
      (targetCells k (RotationOffsets.evenPToOddQ true j)) = ∅ := by
  ext e
  simp only [Set.mem_empty_iff_false, iff_false]
  intro he
  have hi := rotated_copy k i
  have hj := rotated_copy k j
  change shift (rotCells (ThreeOneEvenPeriodNeighborPhysical.cells k i)) (turnOffset k) = _ at hi
  change shift (rotCells (ThreeOneEvenPeriodNeighborPhysical.cells k j)) (turnOffset k) = _ at hj
  have h := OrderedContactRotation.shared_edge (ThreeOneEvenPeriodNeighborPhysical.cells k i)
    (ThreeOneEvenPeriodNeighborPhysical.cells k j) (turnOffset k)
    (ThreeOneSwappedMiddlePhysicalComplete.inverseEdge k e)
  change ThreeOneSwappedMiddlePhysicalComplete.turnEdge k (ThreeOneSwappedMiddlePhysicalComplete.inverseEdge k e) ∈
      sharedEdges (shift (rotCells (ThreeOneEvenPeriodNeighborPhysical.cells k i)) (turnOffset k))
        (shift (rotCells (ThreeOneEvenPeriodNeighborPhysical.cells k j)) (turnOffset k)) ↔
    ThreeOneSwappedMiddlePhysicalComplete.inverseEdge k e ∈
      sharedEdges (ThreeOneEvenPeriodNeighborPhysical.cells k i) (ThreeOneEvenPeriodNeighborPhysical.cells k j) at h
  rw [hi, hj, ThreeOneSwappedMiddlePhysicalComplete.turn_inverse] at h
  have hc := h.mp he
  rw [hempty] at hc
  exact hc

/-- Both directions of the actual Q[0]/Q[2] far interface are empty. -/
theorem empty_02 (k : ℕ) :
    sharedEdges (targetCells k 0) (targetCells k 2) = ∅ ∧
    sharedEdges (targetCells k 2) (targetCells k 0) = ∅ := by
  have h := ThreeOneEvenFarPhysicalEmpty.far_pairs k
  have hforward := rotated_empty k (1 : Fin 4) (3 : Fin 4) h.2.2.1
  have hreverse := rotated_empty k (3 : Fin 4) (1 : Fin 4) h.2.2.2
  change sharedEdges (targetCells k 0) (targetCells k 2) = ∅ at hforward
  change sharedEdges (targetCells k 2) (targetCells k 0) = ∅ at hreverse
  exact ⟨hforward, hreverse⟩

/-- Both directions of the actual Q[1]/Q[2] far interface are empty. -/
theorem empty_12 (k : ℕ) :
    sharedEdges (targetCells k 1) (targetCells k 2) = ∅ ∧
    sharedEdges (targetCells k 2) (targetCells k 1) = ∅ := by
  have h := ThreeOneEvenFarPhysicalEmpty.far_pairs k
  have hforward := rotated_empty k (0 : Fin 4) (3 : Fin 4) h.2.1.1
  have hreverse := rotated_empty k (3 : Fin 4) (0 : Fin 4) h.2.1.2
  change sharedEdges (targetCells k 1) (targetCells k 2) = ∅ at hforward
  change sharedEdges (targetCells k 2) (targetCells k 1) = ∅ at hreverse
  exact ⟨hforward, hreverse⟩

/-- Both directions of the actual Q[1]/Q[3] far interface are empty. -/
theorem empty_13 (k : ℕ) :
    sharedEdges (targetCells k 1) (targetCells k 3) = ∅ ∧
    sharedEdges (targetCells k 3) (targetCells k 1) = ∅ := by
  have h := ThreeOneEvenFarPhysicalEmpty.far_pairs k
  have hforward := rotated_empty k (0 : Fin 4) (2 : Fin 4) h.1.1
  have hreverse := rotated_empty k (2 : Fin 4) (0 : Fin 4) h.1.2
  change sharedEdges (targetCells k 1) (targetCells k 3) = ∅ at hforward
  change sharedEdges (targetCells k 3) (targetCells k 1) = ∅ at hreverse
  exact ⟨hforward, hreverse⟩

theorem all_far_pairs (k : ℕ) :
    (sharedEdges (targetCells k 0) (targetCells k 2) = ∅ ∧ sharedEdges (targetCells k 2) (targetCells k 0) = ∅) ∧
    (sharedEdges (targetCells k 1) (targetCells k 2) = ∅ ∧ sharedEdges (targetCells k 2) (targetCells k 1) = ∅) ∧
    (sharedEdges (targetCells k 1) (targetCells k 3) = ∅ ∧ sharedEdges (targetCells k 3) (targetCells k 1) = ∅) :=
  ⟨empty_02 k, empty_12 k, empty_13 k⟩

end FLatticePaper.Tiles.ThreeOneSwappedFarPhysicalEmpty
