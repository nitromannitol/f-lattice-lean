import FLatticePaper.Tiles.LiteralOneTwo.Terra1EvenOneTwoSwapAllPlacements
import FLatticePaper.Tiles.LiteralOneTwo.Terra1SwappedOneThreeP1Q1
import FLatticePaper.Tiles.OrderedContactRotation

set_option maxRecDepth 4096

namespace FLatticePaper.Tiles.Terra1SwappedOneThreePhysicalDispatcher
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SurgicalWeak JointRot ChildGlue BoundaryTransport BoundaryWalks
open ThreeOneOddOrderedDispatch
open Terra1EvenOneTwoSwapPlacement

abbrev targetQCells (i : Fin 4) : CellTile :=
  shift (cellTileOf (evenTile [Digit.one]))
    ((oddQ target).getD (RotationOffsets.evenPToOddQ true i).val 0)
abbrev targetPCells (j : Fin 2) : CellTile :=
  shift (cellTileOf (oddTile []))
    ((oddP target).getD (RotationOffsets.evenQToOddP true j).val 0)

/-- The source odd-directed physical list turns into the target Q-directed list. -/
def targetQBlock (i : Fin 4) (j : Fin 2) : List (Site × Site) :=
  (Terra1EvenOneTwoCompleteDispatcher.oddBlock i j).map (transE turnOffset ∘ rotE)

/-- The source even-directed list turns into the target P-directed list. -/
def targetPBlock (i : Fin 4) (j : Fin 2) : List (Site × Site) :=
  (Terra1EvenOneTwoCompleteDispatcher.evenBlock i j).map (transE turnOffset ∘ rotE)

/-- The affine turn commutes with reversing edge order and directions. -/
theorem reverse_order (i : Fin 4) (j : Fin 2) :
    targetPBlock i j = reverseEdges (targetQBlock i j) := by
  simp [targetPBlock, targetQBlock, Terra1EvenOneTwoCompleteDispatcher.evenBlock,
    reverseEdges, List.map_reverse, List.map_map, Function.comp_def, edgeRev, transE, rotE]

/-- Physical membership for a given source edge, using the actual uniform placed copies. -/
theorem turned_edge_iff (i : Fin 4) (j : Fin 2) (e : Site × Site) :
    (transE turnOffset (rotE e) ∈ (targetQCells i).boundaryEdges ∧
      ((transE turnOffset (rotE e)).2, (transE turnOffset (rotE e)).1) ∈
        (targetPCells j).boundaryEdges) ↔
      e ∈ Terra1EvenOneTwoCompleteDispatcher.oddBlock i j := by
  change (transE turnOffset (rotE e) ∈ CellTile.boundaryEdges
      (shift (cellTileOf (evenTile [Digit.one]))
        ((oddQ target).getD (RotationOffsets.evenPToOddQ true i).val 0)) ∧
    edgeRev (transE turnOffset (rotE e)) ∈ CellTile.boundaryEdges
      (shift (cellTileOf (oddTile []))
        ((oddP target).getD (RotationOffsets.evenQToOddP true j).val 0))) ↔ _
  rw [← Terra1EvenOneTwoSwapAllPlacements.all_p_copies i,
    ← Terra1EvenOneTwoSwapAllPlacements.all_q_copies j]
  change (transE turnOffset (rotE e) ∈ CellTile.boundaryEdges
      (shift (rotCells (Terra1EvenOneTwoCompleteDispatcher.oddCells i)) turnOffset) ∧
    edgeRev (transE turnOffset (rotE e)) ∈ CellTile.boundaryEdges
      (shift (rotCells (Terra1EvenOneTwoCompleteDispatcher.evenCells j)) turnOffset)) ↔ _
  rw [OrderedContactRotation.shared_edge]
  exact (Terra1EvenOneTwoCompleteDispatcher.odd_physical_iff i j e).symm

/-- Exact Q-directed physical membership for every target edge, via the affine inverse. -/
theorem target_q_physical_iff (i : Fin 4) (j : Fin 2) (e : Site × Site) :
    e ∈ targetQBlock i j ↔ e ∈ (targetQCells i).boundaryEdges ∧
      (e.2,e.1) ∈ (targetPCells j).boundaryEdges := by
  let inv (z : Site) : Site := rotR (z - turnOffset)
  have hinv (z : Site) : rotI (inv z) + turnOffset = z := by
    ext <;> simp [inv, rotI, rotR, Prod.fst_sub, Prod.snd_sub]
  let e0 : Site × Site := (inv e.1, inv e.2)
  have he0 : transE turnOffset (rotE e0) = e := by
    apply Prod.ext <;> simp [transE, rotE, e0, hinv]
  rw [← he0, turned_edge_iff]
  unfold targetQBlock
  rw [List.mem_map]
  constructor
  · rintro ⟨a, ha, h⟩
    have hi : Function.Injective (transE turnOffset ∘ rotE) :=
      (transE_injective _).comp rotE_injective
    exact hi h ▸ ha
  · intro h
    exact ⟨e0, h, rfl⟩

/-- Exact P-directed physical membership in the reversed direction. -/
theorem target_p_physical_iff (i : Fin 4) (j : Fin 2) (e : Site × Site) :
    e ∈ targetPBlock i j ↔ e ∈ (targetPCells j).boundaryEdges ∧
      (e.2,e.1) ∈ (targetQCells i).boundaryEdges := by
  rw [reverse_order, mem_reverseEdges, target_q_physical_iff]
  simp only [Prod.mk.eta, and_comm]

/-- The four source-empty rows stay empty under the actual affine map in both directions. -/
theorem empty_rows :
    targetQBlock 0 1 = [] ∧ targetQBlock 1 0 = [] ∧
    targetQBlock 2 1 = [] ∧ targetQBlock 3 0 = [] ∧
    targetPBlock 0 1 = [] ∧ targetPBlock 1 0 = [] ∧
    targetPBlock 2 1 = [] ∧ targetPBlock 3 0 = [] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Source P[0]/Q[0] maps to the already checked target Q[1]/P[1] row. -/
theorem representative_q : targetQBlock 0 0 = Terra1SwappedOneThreeP1Q1.targetEdges := by
  rfl

theorem representative_p :
    targetPBlock 0 0 = reverseEdges Terra1SwappedOneThreeP1Q1.targetEdges := by
  rw [reverse_order, representative_q]

/-- The already checked literal representative lists are retained exactly. -/
theorem representative_lists :
    targetQBlock 0 0 = [((14,17),(13,17)), ((12,16),(11,16))] ∧
    targetPBlock 0 0 = [((11,16),(12,16)), ((13,17),(14,17))] := by
  constructor
  · rw [representative_q, Terra1SwappedOneThreeP1Q1.target_edges_exact]
  · rw [representative_p, Terra1SwappedOneThreeP1Q1.target_reverse_exact]

/-- Complete directed physical membership and exact reversal for every source index pair. -/
theorem physical_dispatch (i : Fin 4) (j : Fin 2) :
    targetPBlock i j = reverseEdges (targetQBlock i j) ∧
    (∀ e, e ∈ targetQBlock i j ↔ e ∈ (targetQCells i).boundaryEdges ∧
      (e.2,e.1) ∈ (targetPCells j).boundaryEdges) ∧
    (∀ e, e ∈ targetPBlock i j ↔ e ∈ (targetPCells j).boundaryEdges ∧
      (e.2,e.1) ∈ (targetQCells i).boundaryEdges) :=
  ⟨reverse_order i j, target_q_physical_iff i j, target_p_physical_iff i j⟩

end FLatticePaper.Tiles.Terra1SwappedOneThreePhysicalDispatcher
