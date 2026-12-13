import FLatticePaper.Tiles.ThreeOneEvenPeriodNeighborPhysical
import FLatticePaper.Tiles.ThreeOneSwappedMiddlePhysicalComplete

/-! Phase-one transport of first-exit period-neighbor physical interfaces. -/
namespace FLatticePaper.Tiles.ThreeOneSwappedPeriodNeighborPhysical

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue BoundaryWalks BoundaryTransport ThreeOneHorizontal FixedInterfaceExact
open ThreeOneSwappedMiddleSharedCells

abbrev inverseEdge := ThreeOneSwappedMiddlePhysicalComplete.inverseEdge
abbrev turnEdge := ThreeOneSwappedMiddlePhysicalComplete.turnEdge

/-- Q[0]/Q[1] is the turn of the reverse P[1]/P[0] interface. -/
theorem first_translate (k : ℕ) (e : Site × Site) :
    e ∈ sharedEdges (targetCells k 0) (targetCells k 1) ↔
      inverseEdge k e ∈ sharedEdges (ThreeOneEvenPeriodNeighborPhysical.cells k 1)
        (ThreeOneEvenPeriodNeighborPhysical.cells k 0) := by
  have h1 := rotated_copy k (1 : Fin 4)
  have h0 := rotated_copy k (0 : Fin 4)
  change shift (rotCells (ThreeOneEvenPeriodNeighborPhysical.cells k 1)) (turnOffset k) = targetCells k 0 at h1
  change shift (rotCells (ThreeOneEvenPeriodNeighborPhysical.cells k 0)) (turnOffset k) = targetCells k 1 at h0
  have h := OrderedContactRotation.shared_edge (ThreeOneEvenPeriodNeighborPhysical.cells k 1)
    (ThreeOneEvenPeriodNeighborPhysical.cells k 0) (turnOffset k) (inverseEdge k e)
  change turnEdge k (inverseEdge k e) ∈ sharedEdges
      (shift (rotCells (ThreeOneEvenPeriodNeighborPhysical.cells k 1)) (turnOffset k))
      (shift (rotCells (ThreeOneEvenPeriodNeighborPhysical.cells k 0)) (turnOffset k)) ↔
    inverseEdge k e ∈ sharedEdges (ThreeOneEvenPeriodNeighborPhysical.cells k 1)
      (ThreeOneEvenPeriodNeighborPhysical.cells k 0) at h
  have ht : turnEdge k (inverseEdge k e) = e :=
    ThreeOneSwappedMiddlePhysicalComplete.turn_inverse k e
  rw [h1, h0, ht] at h
  exact h

/-- Q[2]/Q[3] is the turn of the reverse P[3]/P[2] interface. -/
theorem second_translate (k : ℕ) (e : Site × Site) :
    e ∈ sharedEdges (targetCells k 2) (targetCells k 3) ↔
      inverseEdge k e ∈ sharedEdges (ThreeOneEvenPeriodNeighborPhysical.cells k 3)
        (ThreeOneEvenPeriodNeighborPhysical.cells k 2) := by
  have h3 := rotated_copy k (3 : Fin 4)
  have h2 := rotated_copy k (2 : Fin 4)
  change shift (rotCells (ThreeOneEvenPeriodNeighborPhysical.cells k 3)) (turnOffset k) = targetCells k 2 at h3
  change shift (rotCells (ThreeOneEvenPeriodNeighborPhysical.cells k 2)) (turnOffset k) = targetCells k 3 at h2
  have h := OrderedContactRotation.shared_edge (ThreeOneEvenPeriodNeighborPhysical.cells k 3)
    (ThreeOneEvenPeriodNeighborPhysical.cells k 2) (turnOffset k) (inverseEdge k e)
  change turnEdge k (inverseEdge k e) ∈ sharedEdges
      (shift (rotCells (ThreeOneEvenPeriodNeighborPhysical.cells k 3)) (turnOffset k))
      (shift (rotCells (ThreeOneEvenPeriodNeighborPhysical.cells k 2)) (turnOffset k)) ↔
    inverseEdge k e ∈ sharedEdges (ThreeOneEvenPeriodNeighborPhysical.cells k 3)
      (ThreeOneEvenPeriodNeighborPhysical.cells k 2) at h
  have ht : turnEdge k (inverseEdge k e) = e :=
    ThreeOneSwappedMiddlePhysicalComplete.turn_inverse k e
  rw [h3, h2, ht] at h
  exact h

/-- Read a reversed west edge by its lower-x endpoint. -/
theorem west_exists_iff (R : ℤ → ℤ → Prop) (v w : Site) :
    (∃ x y : ℤ, R x y ∧ (w, v) = (((x + 1, y) : Site), ((x, y) : Site))) ↔
    R v.1 v.2 ∧ w = (v.1 + 1, v.2) := by
  constructor
  · rintro ⟨x, y, hr, he⟩
    obtain ⟨hw, hv⟩ := Prod.mk.inj he
    subst v
    exact ⟨hr, hw⟩
  · rintro ⟨hr, hw⟩
    rcases v with ⟨x, y⟩
    exact ⟨x, y, hr, by simpa using congrArg (fun z : Site => (z, (x, y))) hw⟩

def northEdge (x y : ℤ) : Site × Site := ((x, y), (x, y + 1))

/-- Read a north edge by its lower endpoint. -/
theorem north_exists_iff (R : ℤ → ℤ → Prop) (e : Site × Site) :
    (∃ x y : ℤ, R x y ∧ e = northEdge x y) ↔
      R e.1.1 e.1.2 ∧ e.2 = (e.1.1, e.1.2 + 1) := by
  constructor
  · rintro ⟨x, y, hr, rfl⟩
    exact ⟨hr, rfl⟩
  · rintro ⟨hr, he⟩
    refine ⟨e.1.1, e.1.2, hr, ?_⟩
    change e = ((e.1.1, e.1.2), (e.1.1, e.1.2 + 1))
    exact Prod.ext (by simp) he

def firstRow (k : ℕ) (x y : ℤ) : Prop :=
  (x = 2 * denominator k + 3 ∧ 2 * denominator k - 1 ≤ y ∧ y ≤ 3 * denominator k - 4) ∨
  (x = 2 * denominator k + 2 ∧ 3 * denominator k ≤ y ∧ y ≤ 4 * denominator k - 3)

def secondRow (k : ℕ) (x y : ℤ) : Prop :=
  (x = denominator k ∧ 2 * denominator k ≤ y ∧ y ≤ 3 * denominator k - 3) ∨
  (x = denominator k - 1 ∧ 3 * denominator k + 1 ≤ y ∧ y ≤ 4 * denominator k - 2)

/-- Rotate the first source row and both edge endpoints. -/
theorem first_coordinates (k : ℕ) (e : Site × Site) :
    (∃ x y : ℤ, ThreeOneEvenPeriodNeighborPhysical.firstRow k x y ∧
      ((inverseEdge k e).2, (inverseEdge k e).1) = ThreeOneEvenPeriodNeighborPhysical.westEdge x y) ↔
    ∃ x y : ℤ, firstRow k x y ∧ e = northEdge x y := by
  change (∃ x y : ℤ, ThreeOneEvenPeriodNeighborPhysical.firstRow k x y ∧
      ((inverseEdge k e).2, (inverseEdge k e).1) = (((x + 1, y) : Site), ((x, y) : Site))) ↔ _
  rw [west_exists_iff, north_exists_iff]
  rcases e with ⟨⟨a, b⟩, ⟨c, f⟩⟩
  simp [inverseEdge, ThreeOneSwappedMiddlePhysicalComplete.inverseEdge, rotEInv, rotIInv,
    turn_offset, Prod.mk_sub_mk, ThreeOneEvenPeriodNeighborPhysical.firstRow, firstRow, Prod.mk.injEq]
  omega

/-- Rotate the second source row and both edge endpoints. -/
theorem second_coordinates (k : ℕ) (e : Site × Site) :
    (∃ x y : ℤ, ThreeOneEvenPeriodNeighborPhysical.secondRow k x y ∧
      ((inverseEdge k e).2, (inverseEdge k e).1) = ThreeOneEvenPeriodNeighborPhysical.westEdge x y) ↔
    ∃ x y : ℤ, secondRow k x y ∧ e = northEdge x y := by
  change (∃ x y : ℤ, ThreeOneEvenPeriodNeighborPhysical.secondRow k x y ∧
      ((inverseEdge k e).2, (inverseEdge k e).1) = (((x + 1, y) : Site), ((x, y) : Site))) ↔ _
  rw [west_exists_iff, north_exists_iff]
  rcases e with ⟨⟨a, b⟩, ⟨c, f⟩⟩
  simp [inverseEdge, ThreeOneSwappedMiddlePhysicalComplete.inverseEdge, rotEInv, rotIInv,
    turn_offset, Prod.mk_sub_mk, ThreeOneEvenPeriodNeighborPhysical.secondRow, secondRow, Prod.mk.injEq]
  omega

/-- The exact northward Q[0]/Q[1] physical interface. -/
theorem first_shared_iff (k : ℕ) (e : Site × Site) :
    e ∈ sharedEdges (targetCells k 0) (targetCells k 1) ↔
      ∃ x y : ℤ, firstRow k x y ∧ e = northEdge x y := by
  have h := ThreeOneEvenPeriodNeighborPhysical.first_reverse_iff k (inverseEdge k e)
  change (inverseEdge k e ∈ sharedEdges (ThreeOneEvenPeriodNeighborPhysical.cells k 1)
    (ThreeOneEvenPeriodNeighborPhysical.cells k 0)) ↔ _ at h
  rw [first_translate, h, first_coordinates]

/-- The exact northward Q[2]/Q[3] physical interface. -/
theorem second_shared_iff (k : ℕ) (e : Site × Site) :
    e ∈ sharedEdges (targetCells k 2) (targetCells k 3) ↔
      ∃ x y : ℤ, secondRow k x y ∧ e = northEdge x y := by
  have h := ThreeOneEvenPeriodNeighborPhysical.second_reverse_iff k (inverseEdge k e)
  change (inverseEdge k e ∈ sharedEdges (ThreeOneEvenPeriodNeighborPhysical.cells k 3)
    (ThreeOneEvenPeriodNeighborPhysical.cells k 2)) ↔ _ at h
  rw [second_translate, h, second_coordinates]

/-- Reverse physical direction for Q[0]/Q[1]. -/
theorem first_reverse_iff (k : ℕ) (e : Site × Site) :
    (e ∈ CellTile.boundaryEdges (targetCells k 1) ∧ (e.2, e.1) ∈ CellTile.boundaryEdges (targetCells k 0)) ↔
      ∃ x y : ℤ, firstRow k x y ∧ (e.2, e.1) = northEdge x y := by
  simpa only [sharedEdges, Set.mem_setOf_eq, Prod.mk.eta, and_comm] using first_shared_iff k (e.2, e.1)

/-- Reverse physical direction for Q[2]/Q[3]. -/
theorem second_reverse_iff (k : ℕ) (e : Site × Site) :
    (e ∈ CellTile.boundaryEdges (targetCells k 3) ∧ (e.2, e.1) ∈ CellTile.boundaryEdges (targetCells k 2)) ↔
      ∃ x y : ℤ, secondRow k x y ∧ (e.2, e.1) = northEdge x y := by
  simpa only [sharedEdges, Set.mem_setOf_eq, Prod.mk.eta, and_comm] using second_shared_iff k (e.2, e.1)

end FLatticePaper.Tiles.ThreeOneSwappedPeriodNeighborPhysical
