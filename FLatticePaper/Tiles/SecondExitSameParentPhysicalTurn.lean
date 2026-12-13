import FLatticePaper.Tiles.FixedInterfaceExact
import FLatticePaper.Tiles.OrderedContactRotation
import FLatticePaper.Tiles.ThreeTwoSwappedFirstThirdSharedCells

/-! Uniform physical contact transport for the repeated parents at the second exit. -/
namespace FLatticePaper.Tiles.SecondExitSameParentPhysicalTurn

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue BoundaryWalks BoundaryTransport ThreeTwoEven
open ThreeTwoSwappedFirstThirdSharedCells

/-- The actual ordinary even-child P copy of the repeated odd parent. -/
abbrev sourceCells (k : ℕ) (i : Fin 4) : CellTile :=
  shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD i.val 0)

/-- The actual phase-zero quarter turn and translation on both endpoints. -/
def turnEdge (k : ℕ) (e : Site × Site) : Site × Site :=
  transE (turnOffset k) (rotE e)

/-- Both directed memberships transport at once, in either order of the two indices. -/
theorem turned_iff (k : ℕ) (i j : Fin 4) (e : Site × Site) :
    turnEdge k e ∈ FixedInterfaceExact.sharedEdges
        (targetCells k (RotationOffsets.evenPToOddQ false i))
        (targetCells k (RotationOffsets.evenPToOddQ false j)) ↔
      e ∈ FixedInterfaceExact.sharedEdges (sourceCells k i) (sourceCells k j) := by
  rw [← rotated_copy k i, ← rotated_copy k j]
  exact OrderedContactRotation.shared_edge (sourceCells k i) (sourceCells k j) (turnOffset k) e

/-- Every target interface edge is the actual turn of an ordinary interface edge. -/
theorem target_iff (k : ℕ) (i j : Fin 4) (e : Site × Site) :
    e ∈ FixedInterfaceExact.sharedEdges
        (targetCells k (RotationOffsets.evenPToOddQ false i))
        (targetCells k (RotationOffsets.evenPToOddQ false j)) ↔
      ∃ a ∈ FixedInterfaceExact.sharedEdges (sourceCells k i) (sourceCells k j),
        turnEdge k a = e := by
  constructor
  · intro he
    let a := rotEInv (e.1 - turnOffset k, e.2 - turnOffset k)
    have h : turnEdge k a = e := by
      unfold turnEdge
      rw [show rotE a = (e.1 - turnOffset k, e.2 - turnOffset k) from rotE_rotEInv _]
      simp [transE]
    exact ⟨a, (turned_iff k i j a).mp (h.symm ▸ he), h⟩
  · rintro ⟨a, ha, rfl⟩
    exact (turned_iff k i j a).mpr ha

end FLatticePaper.Tiles.SecondExitSameParentPhysicalTurn
