import FLatticePaper.Tiles.ThreeOneEvenMiddlePhysicalComplete
import FLatticePaper.Tiles.ThreeOneSwappedMiddleSharedCells
import FLatticePaper.Tiles.OrderedContactRotation

/-! Exact swapped first-exit middle physical interface. -/
namespace FLatticePaper.Tiles.ThreeOneSwappedMiddlePhysicalComplete

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue BoundaryWalks BoundaryTransport ThreeOneHorizontal FixedInterfaceExact
open ThreeOneSwappedMiddleSharedCells

/-- The actual quarter turn and child translation, on both endpoints. -/
def turnEdge (k : ℕ) (e : Site × Site) : Site × Site :=
  transE (turnOffset k) (rotE e)

/-- The inverse turn on both physical vertices. -/
def inverseEdge (k : ℕ) (e : Site × Site) : Site × Site :=
  rotEInv (e.1 - turnOffset k, e.2 - turnOffset k)

theorem turn_inverse (k : ℕ) (e : Site × Site) : turnEdge k (inverseEdge k e) = e := by
  unfold turnEdge inverseEdge
  rw [rotE_rotEInv]
  simp [transE]

/-- The actual Q[0]/Q[3] interface is the turn of P[1]/P[2]. -/
theorem physical_translate (k : ℕ) (e : Site × Site) :
    e ∈ sharedEdges (targetCells k 0) (targetCells k 3) ↔
      inverseEdge k e ∈ sharedEdges (ThreeOneEvenMiddlePhysicalComplete.cells k 1)
        (ThreeOneEvenMiddlePhysicalComplete.cells k 2) := by
  have h1 := rotated_copy k (1 : Fin 4)
  have h2 := rotated_copy k (2 : Fin 4)
  change shift (rotCells (ThreeOneEvenMiddlePhysicalComplete.cells k 1)) (turnOffset k) = targetCells k 0 at h1
  change shift (rotCells (ThreeOneEvenMiddlePhysicalComplete.cells k 2)) (turnOffset k) = targetCells k 3 at h2
  have h := OrderedContactRotation.shared_edge (ThreeOneEvenMiddlePhysicalComplete.cells k 1)
    (ThreeOneEvenMiddlePhysicalComplete.cells k 2) (turnOffset k) (inverseEdge k e)
  change turnEdge k (inverseEdge k e) ∈ sharedEdges
      (shift (rotCells (ThreeOneEvenMiddlePhysicalComplete.cells k 1)) (turnOffset k))
      (shift (rotCells (ThreeOneEvenMiddlePhysicalComplete.cells k 2)) (turnOffset k)) ↔
    inverseEdge k e ∈ sharedEdges (ThreeOneEvenMiddlePhysicalComplete.cells k 1)
      (ThreeOneEvenMiddlePhysicalComplete.cells k 2) at h
  rw [h1, h2, turn_inverse] at h
  exact h

def firstEdge (k : ℕ) : Site × Site :=
  ((2 * denominator k, 4 * denominator k - 2), (2 * denominator k, 4 * denominator k - 3))

def secondEdge (k : ℕ) : Site × Site :=
  ((denominator k + 2, 2 * denominator k + 1), (denominator k + 2, 2 * denominator k))

/-- The first source edge has these actual turned endpoints. -/
theorem inverse_first (k : ℕ) (e : Site × Site) :
    inverseEdge k e = ThreeOneEvenMiddlePhysicalComplete.firstEdge k ↔ e = firstEdge k := by
  rcases e with ⟨⟨a, b⟩, ⟨c, f⟩⟩
  simp [inverseEdge, rotEInv, rotIInv, turn_offset, Prod.mk_sub_mk,
    ThreeOneEvenMiddlePhysicalComplete.firstEdge, firstEdge, Prod.mk.injEq]
  omega

/-- The second source edge has these actual turned endpoints. -/
theorem inverse_second (k : ℕ) (e : Site × Site) :
    inverseEdge k e = ThreeOneEvenMiddlePhysicalComplete.secondEdge k ↔ e = secondEdge k := by
  rcases e with ⟨⟨a, b⟩, ⟨c, f⟩⟩
  simp [inverseEdge, rotEInv, rotIInv, turn_offset, Prod.mk_sub_mk,
    ThreeOneEvenMiddlePhysicalComplete.secondEdge, secondEdge, Prod.mk.injEq]
  omega

/-- Exact downward physical edges for the actual Q[0]/Q[3] pair. -/
theorem physical_shared_iff (k : ℕ) (e : Site × Site) :
    e ∈ sharedEdges (targetCells k 0) (targetCells k 3) ↔ e = firstEdge k ∨ e = secondEdge k := by
  rw [physical_translate, ThreeOneEvenMiddlePhysicalComplete.physical_shared_iff,
    inverse_first, inverse_second]

/-- Exact upward physical edges in the opposite direction. -/
theorem reverse_physical_shared_iff (k : ℕ) (e : Site × Site) :
    (e ∈ CellTile.boundaryEdges (targetCells k 3) ∧
      (e.2, e.1) ∈ CellTile.boundaryEdges (targetCells k 0)) ↔
    (e.2, e.1) = firstEdge k ∨ (e.2, e.1) = secondEdge k := by
  simpa only [sharedEdges, Set.mem_setOf_eq, Prod.mk.eta, and_comm] using
    physical_shared_iff k (e.2, e.1)

end FLatticePaper.Tiles.ThreeOneSwappedMiddlePhysicalComplete
