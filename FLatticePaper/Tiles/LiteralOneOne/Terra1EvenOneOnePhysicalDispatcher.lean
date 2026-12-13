import FLatticePaper.Tiles.LiteralOneOne.Terra1OneOneSwapAllPlacements
import FLatticePaper.Tiles.OrderedContactRotation

set_option maxRecDepth 4096

namespace FLatticePaper.Tiles.Terra1EvenOneOnePhysicalDispatcher
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SurgicalWeak JointRot ChildGlue BoundaryTransport BoundaryWalks
open ThreeOneOddOrderedDispatch
open Terra1OneOneSwapAllPlacements

abbrev targetQCells (i : Fin 2) : CellTile :=
  shift (cellTileOf (evenTile parent))
    ((evenQ source).getD (RotationOffsets.oddPToEvenQ false i).val 0)
abbrev targetPCells (j : Fin 4) : CellTile :=
  shift (cellTileOf (oddTile parent))
    ((evenP source).getD (RotationOffsets.oddQToEvenP false j).val 0)

/-- The source odd-directed physical list turns into the target Q-directed list. -/
def targetQBlock (i : Fin 2) (j : Fin 4) : List (Site × Site) :=
  (Terra1OneOneCompleteDispatcher.oddBlock i j).map (transE turnOffset ∘ rotE)

/-- The source even-directed list turns into the target P-directed list. -/
def targetPBlock (i : Fin 2) (j : Fin 4) : List (Site × Site) :=
  (Terra1OneOneCompleteDispatcher.evenBlock i j).map (transE turnOffset ∘ rotE)

/-- The affine turn commutes with reversing edge order and directions. -/
theorem reverse_order (i : Fin 2) (j : Fin 4) :
    targetPBlock i j = reverseEdges (targetQBlock i j) := by
  simp [targetPBlock, targetQBlock, Terra1OneOneCompleteDispatcher.evenBlock,
    reverseEdges, List.map_reverse, List.map_map, Function.comp_def, edgeRev, transE, rotE]

/-- Physical membership for a given source edge, using the actual uniform placed copies. -/
theorem turned_edge_iff (i : Fin 2) (j : Fin 4) (e : Site × Site) :
    (transE turnOffset (rotE e) ∈ (targetQCells i).boundaryEdges ∧
      ((transE turnOffset (rotE e)).2, (transE turnOffset (rotE e)).1) ∈
        (targetPCells j).boundaryEdges) ↔
      e ∈ Terra1OneOneCompleteDispatcher.oddBlock i j := by
  change (transE turnOffset (rotE e) ∈ CellTile.boundaryEdges
      (shift (cellTileOf (evenTile parent))
        ((evenQ source).getD (RotationOffsets.oddPToEvenQ false i).val 0)) ∧
    edgeRev (transE turnOffset (rotE e)) ∈ CellTile.boundaryEdges
      (shift (cellTileOf (oddTile parent))
        ((evenP source).getD (RotationOffsets.oddQToEvenP false j).val 0))) ↔ _
  rw [← Terra1OneOneSwapAllPlacements.all_p_copies i,
    ← Terra1OneOneSwapAllPlacements.all_q_copies j]
  change (transE turnOffset (rotE e) ∈ CellTile.boundaryEdges
      (shift (rotCells (Terra1OneOneCompleteDispatcher.oddCells i)) turnOffset) ∧
    edgeRev (transE turnOffset (rotE e)) ∈ CellTile.boundaryEdges
      (shift (rotCells (Terra1OneOneCompleteDispatcher.evenCells j)) turnOffset)) ↔ _
  rw [OrderedContactRotation.shared_edge]
  exact (Terra1OneOneCompleteDispatcher.odd_physical_iff i j e).symm

/-- Exact Q-directed physical membership for every target edge, via the affine inverse. -/
theorem target_q_physical_iff (i : Fin 2) (j : Fin 4) (e : Site × Site) :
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
theorem target_p_physical_iff (i : Fin 2) (j : Fin 4) (e : Site × Site) :
    e ∈ targetPBlock i j ↔ e ∈ (targetPCells j).boundaryEdges ∧
      (e.2,e.1) ∈ (targetQCells i).boundaryEdges := by
  rw [reverse_order, mem_reverseEdges, target_q_physical_iff]
  simp only [Prod.mk.eta, and_comm]

/-- The two source-empty rows stay empty in both target directions. -/
theorem empty_rows :
    targetQBlock 0 0 = [] ∧ targetQBlock 1 3 = [] ∧
    targetPBlock 0 0 = [] ∧ targetPBlock 1 3 = [] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Complete directed physical membership and exact reversal for every source index pair. -/
theorem physical_dispatch (i : Fin 2) (j : Fin 4) :
    targetPBlock i j = reverseEdges (targetQBlock i j) ∧
    (∀ e, e ∈ targetQBlock i j ↔ e ∈ (targetQCells i).boundaryEdges ∧
      (e.2,e.1) ∈ (targetPCells j).boundaryEdges) ∧
    (∀ e, e ∈ targetPBlock i j ↔ e ∈ (targetPCells j).boundaryEdges ∧
      (e.2,e.1) ∈ (targetQCells i).boundaryEdges) :=
  ⟨reverse_order i j, target_q_physical_iff i j, target_p_physical_iff i j⟩

end FLatticePaper.Tiles.Terra1EvenOneOnePhysicalDispatcher
