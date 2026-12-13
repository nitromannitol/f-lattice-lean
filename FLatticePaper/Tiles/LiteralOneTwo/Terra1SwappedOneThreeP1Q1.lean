import FLatticePaper.Tiles.LiteralOneTwo.Terra1EvenOneTwoSwapPlacement
import FLatticePaper.Tiles.OrderedContactRotation

set_option maxRecDepth 4096

namespace FLatticePaper.Tiles.Terra1SwappedOneThreeP1Q1

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SurgicalWeak JointRot ChildGlue BoundaryTransport BoundaryWalks
open ThreeOneOddOrderedDispatch

abbrev source := Terra1EvenOneTwoP0Q0.node
abbrev target := Terra1EvenOneTwoSwapPlacement.target
abbrev turnOffset := Terra1EvenOneTwoSwapPlacement.turnOffset
abbrev targetEvenCells : CellTile :=
  shift (cellTileOf (evenTile [Digit.one])) ((oddQ target).getD 1 0)
abbrev targetOddCells : CellTile :=
  shift (cellTileOf (oddTile [])) ((oddP target).getD 1 0)

/-- The source odd-directed edges, turned and translated to the target Q copy. -/
def targetEdges : List (Site × Site) :=
  Terra1EvenOneTwoP0Q0.sharedOdd.map (transE turnOffset ∘ rotE)

theorem target_edges_exact :
    targetEdges = [((14,17),(13,17)), ((12,16),(11,16))] := by
  have hoff : turnOffset = (18,7) := Terra1EvenOneTwoSwapPlacement.literal_placements.2.2.2.2
  rw [targetEdges, Terra1EvenOneTwoP0Q0.literal_shared_list, hoff]
  decide +kernel

theorem target_reverse_exact :
    reverseEdges targetEdges = [((11,16),(12,16)), ((13,17),(14,17))] := by
  rw [target_edges_exact]
  decide +kernel

/-- Both actual placed boundary predicates transport for each source edge. -/
theorem rotated_edge_iff (e : Site × Site) :
    (transE turnOffset (rotE e) ∈ targetEvenCells.boundaryEdges ∧
      ((transE turnOffset (rotE e)).2, (transE turnOffset (rotE e)).1) ∈
        targetOddCells.boundaryEdges) ↔
      e ∈ Terra1EvenOneTwoP0Q0.sharedOdd := by
  change (transE turnOffset (rotE e) ∈
      CellTile.boundaryEdges (shift (cellTileOf (evenTile [Digit.one]))
        ((oddQ Terra1EvenOneTwoSwapPlacement.target).getD 1 0)) ∧
    ((transE turnOffset (rotE e)).2, (transE turnOffset (rotE e)).1) ∈
      CellTile.boundaryEdges (shift (cellTileOf (oddTile []))
        ((oddP Terra1EvenOneTwoSwapPlacement.target).getD 1 0))) ↔ _
  rw [← Terra1EvenOneTwoSwapPlacement.target_copy_cells.1,
    ← Terra1EvenOneTwoSwapPlacement.target_copy_cells.2]
  change (transE turnOffset (rotE e) ∈
      CellTile.boundaryEdges (shift (rotCells Terra1EvenOneTwoP0Q0.oddCells) turnOffset) ∧
    edgeRev (transE turnOffset (rotE e)) ∈
      CellTile.boundaryEdges (shift (rotCells Terra1EvenOneTwoP0Q0.evenCells) turnOffset)) ↔ _
  rw [OrderedContactRotation.shared_edge]
  exact (Terra1EvenOneTwoP0Q0.odd_physical_iff e).symm

/-- Every target directed edge is covered, not merely images supplied as inputs. -/
theorem target_physical_iff (e : Site × Site) :
    e ∈ targetEdges ↔ e ∈ targetEvenCells.boundaryEdges ∧
      (e.2,e.1) ∈ targetOddCells.boundaryEdges := by
  let inv (z : Site) : Site := rotR (z - turnOffset)
  have hinv (z : Site) : rotI (inv z) + turnOffset = z := by
    ext <;> simp [inv, rotI, rotR, Prod.fst_sub, Prod.snd_sub]
  let e0 : Site × Site := (inv e.1, inv e.2)
  have he0 : transE turnOffset (rotE e0) = e := by
    apply Prod.ext <;> simp [transE, rotE, e0, hinv]
  rw [← he0, rotated_edge_iff]
  unfold targetEdges
  rw [List.mem_map]
  constructor
  · rintro ⟨a, ha, h⟩
    have hi : Function.Injective (transE turnOffset ∘ rotE) :=
      (transE_injective _).comp rotE_injective
    exact hi h ▸ ha
  · intro h
    exact ⟨e0, h, rfl⟩

/-- The opposite target physical predicate has the exact reversed order. -/
theorem target_opposite_iff (e : Site × Site) :
    e ∈ reverseEdges targetEdges ↔ e ∈ targetOddCells.boundaryEdges ∧
      (e.2,e.1) ∈ targetEvenCells.boundaryEdges := by
  rw [mem_reverseEdges, target_physical_iff]
  simp only [Prod.mk.eta, and_comm]

theorem actual_interface :
    targetEdges = [((14,17),(13,17)), ((12,16),(11,16))] ∧
    reverseEdges targetEdges = [((11,16),(12,16)), ((13,17),(14,17))] ∧
    (∀ e, e ∈ targetEdges ↔ e ∈ targetEvenCells.boundaryEdges ∧
      (e.2,e.1) ∈ targetOddCells.boundaryEdges) ∧
    (∀ e, e ∈ reverseEdges targetEdges ↔ e ∈ targetOddCells.boundaryEdges ∧
      (e.2,e.1) ∈ targetEvenCells.boundaryEdges) :=
  ⟨target_edges_exact, target_reverse_exact, target_physical_iff, target_opposite_iff⟩

end FLatticePaper.Tiles.Terra1SwappedOneThreeP1Q1
