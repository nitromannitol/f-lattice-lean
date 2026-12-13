import FLatticePaper.Tiles.ThreeOneOddSameParentPhysicalDispatch
import FLatticePaper.Tiles.TwoOneOrderedPhysicalJ1

/-! Physical interfaces of the first swapped even-child repeated parent. -/
namespace FLatticePaper.Tiles.TwoOneEvenSameParentPhysicalDispatch

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SurgicalWeak ChildGlue BoundaryWalks BoundaryTransport ThreeOneHorizontal FixedInterfaceExact

def flip (i : Fin 4) : Fin 4 := RotationOffsets.oddQToEvenP true i

theorem flip_flip (i : Fin 4) : flip (flip i) = i := by
  fin_cases i <;> decide

def targetCells (k : ℕ) (i : Fin 4) : CellTile :=
  shift (cellTileOf (oddTile (swapW (run k)))) ((evenP (TwoOneOrderedPhysicalJ1.twoExit k)).getD i.val 0)

abbrev sourceCells := ThreeOneOddSameParentPhysicalDispatch.cells
abbrev turnOffset := TwoOneOrderedPhysicalJ1.turnOffset

theorem turn_offset (k : ℕ) : turnOffset k = (2 * denominator k + 3, 2 * denominator k - 2) :=
  (TwoOneOrderedPhysicalJ1.target_placements k).2.2

/-- Rotate each actual source copy to its phase-one indexed target. -/
theorem rotated_copy (k : ℕ) (i : Fin 4) :
    shift (rotCells (sourceCells k i)) (turnOffset k) = targetCells k (flip i) := by
  have hs : phase (exitWord k) = 1 := by simp [exitWord, run, phase, List.count_replicate]
  have hp : (parentsAt (exitWord k)).even = fracEven (run k) :=
    (WeakStepAssembly.regsAt_parents (exitWord k)).2 (run k) (by rw [registers_exit])
  have ha := RotationOffsets.oddQ_to_evenP (exitWord k) i
  rw [TwoOneOrderedPhysicalJ1.swapped_exit, hs, hp] at ha
  change (evenP (TwoOneOrderedPhysicalJ1.twoExit k)).getD (flip i) 0 = _ at ha
  have hplaced : shift (rot (shift (evenTile (run k)) ((oddQ (exitWord k)).getD i.val 0))) (turnOffset k) =
      shift (oddTile (swapW (run k))) ((evenP (TwoOneOrderedPhysicalJ1.twoExit k)).getD (flip i).val 0) := by
    change shift (rot (shift (evenTile (run k)) ((oddQ (exitWord k)).getD i.val 0)))
      (-tF ((parentsAt (exitWord k)).current .odd)) =
      shift (oddTile (swapW (run k))) ((evenP (TwoOneOrderedPhysicalJ1.twoExit k)).getD (flip i).val 0)
    rw [rot_shift, (rot_standard_tiles (run k)).2, shift_shift, shift_shift, ha]
    congr 1
    rw [show (parentsAt (run k)).current .even = fracEven (run k) from rfl]
    abel
  have cellTurn {X Y : Tile} (hXY : shift (rot X) (turnOffset k) = Y) :
      shift (rotCells (cellTileOf X)) (turnOffset k) = cellTileOf Y := by
    rw [← hXY, SeamSymm.cellTileOf_shift, SeamSymm.cellTileOf_rot]
    rfl
  have hc := cellTurn hplaced
  rw [SeamSymm.cellTileOf_shift, SeamSymm.cellTileOf_shift] at hc
  exact hc

def turnEdge (k : ℕ) (e : Site × Site) : Site × Site := transE (turnOffset k) (rotE e)
def inverseEdge (k : ℕ) (e : Site × Site) : Site × Site := rotEInv (e.1 - turnOffset k, e.2 - turnOffset k)

theorem turn_inverse (k : ℕ) (e : Site × Site) : turnEdge k (inverseEdge k e) = e := by
  unfold turnEdge inverseEdge
  rw [rotE_rotEInv]
  simp [transE]

theorem target_inverse (k : ℕ) (r s : Fin 4) (e : Site × Site) :
    e ∈ sharedEdges (targetCells k r) (targetCells k s) ↔
      inverseEdge k e ∈ sharedEdges (sourceCells k (flip r)) (sourceCells k (flip s)) := by
  have hr := rotated_copy k (flip r)
  have hs := rotated_copy k (flip s)
  rw [flip_flip] at hr hs
  have h := OrderedContactRotation.shared_edge (sourceCells k (flip r)) (sourceCells k (flip s))
    (turnOffset k) (inverseEdge k e)
  change turnEdge k (inverseEdge k e) ∈ sharedEdges
    (shift (rotCells (sourceCells k (flip r))) (turnOffset k))
    (shift (rotCells (sourceCells k (flip s))) (turnOffset k)) ↔
    inverseEdge k e ∈ sharedEdges (sourceCells k (flip r)) (sourceCells k (flip s)) at h
  rw [hr, hs, turn_inverse] at h
  exact h

def firstEdge01 (k : ℕ) : Site × Site := ((1, denominator k + 1), (0, denominator k + 1))
def secondEdge01 (k : ℕ) : Site × Site := ((denominator k + 1, 2 * denominator k), (denominator k, 2 * denominator k))
def firstEdge23 (k : ℕ) : Site × Site := ((denominator k, 4 * denominator k), (denominator k - 1, 4 * denominator k))
def secondEdge23 (k : ℕ) : Site × Site := ((2 * denominator k, 5 * denominator k - 1), (2 * denominator k - 1, 5 * denominator k - 1))

def physicalCase (k : ℕ) (r s : Fin 4) (e : Site × Site) : Prop :=
  (r = 0 ∧ s = 1 ∧ (e = firstEdge01 k ∨ e = secondEdge01 k)) ∨
  (r = 0 ∧ s = 2 ∧ False) ∨ (r = 0 ∧ s = 3 ∧ False) ∨
  (r = 1 ∧ s = 2 ∧ False) ∨ (r = 1 ∧ s = 3 ∧ False) ∨
  (r = 2 ∧ s = 3 ∧ (e = firstEdge23 k ∨ e = secondEdge23 k))

theorem coordinates01 (k : ℕ) (e : Site × Site) :
    ThreeOneOddSameParentPhysicalDispatch.physicalCase k 2 3 (inverseEdge k e) ↔ physicalCase k 0 1 e := by
  rcases e with ⟨⟨a, b⟩, ⟨c, f⟩⟩
  simp [ThreeOneOddSameParentPhysicalDispatch.physicalCase, physicalCase, Fin.ext_iff,
    inverseEdge, rotEInv, rotIInv, turn_offset, Prod.mk_sub_mk, Prod.mk.injEq,
    ThreeOneOddPeriodMatePhysical.highEdge, ThreeOneOddPeriodMatePhysical.lowEdge, firstEdge01, secondEdge01]
  omega

theorem coordinates23 (k : ℕ) (e : Site × Site) :
    ThreeOneOddSameParentPhysicalDispatch.physicalCase k 0 1 (inverseEdge k e) ↔ physicalCase k 2 3 e := by
  rcases e with ⟨⟨a, b⟩, ⟨c, f⟩⟩
  simp [ThreeOneOddSameParentPhysicalDispatch.physicalCase, physicalCase, Fin.ext_iff,
    inverseEdge, rotEInv, rotIInv, turn_offset, Prod.mk_sub_mk, Prod.mk.injEq,
    ThreeOneOddFirstSecondPhysical.highEdge, ThreeOneOddFirstSecondPhysical.lowEdge, firstEdge23, secondEdge23]
  omega

theorem ordered (k : ℕ) (i j : Fin 4) (hij : i < j) (e : Site × Site) :
    e ∈ sharedEdges (targetCells k i) (targetCells k j) ↔ physicalCase k i j e := by
  have hi_bound := i.isLt
  have hj_bound := j.isLt
  have hv : i.val < j.val := hij
  have hpairs : (i.val = 0 ∧ j.val = 1) ∨ (i.val = 0 ∧ j.val = 2) ∨
      (i.val = 0 ∧ j.val = 3) ∨ (i.val = 1 ∧ j.val = 2) ∨
      (i.val = 1 ∧ j.val = 3) ∨ (i.val = 2 ∧ j.val = 3) := by omega
  rcases hpairs with h01 | h02 | h03 | h12 | h13 | h23
  · have hi : i = (0 : Fin 4) := Fin.ext (by simpa using h01.1)
    have hj : j = (1 : Fin 4) := Fin.ext (by simpa using h01.2)
    subst i
    subst j
    have ht := target_inverse k 0 1 e
    change (e ∈ sharedEdges (targetCells k 0) (targetCells k 1)) ↔
      inverseEdge k e ∈ sharedEdges (sourceCells k 2) (sourceCells k 3) at ht
    rw [ht, ThreeOneOddSameParentPhysicalDispatch.ordered k 2 3 (by decide), coordinates01]
  · have hi : i = (0 : Fin 4) := Fin.ext (by simpa using h02.1)
    have hj : j = (2 : Fin 4) := Fin.ext (by simpa using h02.2)
    subst i
    subst j
    have ht := target_inverse k 0 2 e
    change (e ∈ sharedEdges (targetCells k 0) (targetCells k 2)) ↔
      inverseEdge k e ∈ sharedEdges (sourceCells k 2) (sourceCells k 0) at ht
    have hr := ThreeOneOddSameParentPhysicalDispatch.reversed k 0 2 (by decide) (inverseEdge k e)
    change (inverseEdge k e ∈ sharedEdges (sourceCells k 2) (sourceCells k 0)) ↔
      ThreeOneOddSameParentPhysicalDispatch.physicalCase k 0 2 ((inverseEdge k e).2, (inverseEdge k e).1) at hr
    rw [ht, hr]
    simp [ThreeOneOddSameParentPhysicalDispatch.physicalCase, physicalCase, Fin.ext_iff]
  · have hi : i = (0 : Fin 4) := Fin.ext (by simpa using h03.1)
    have hj : j = (3 : Fin 4) := Fin.ext (by simpa using h03.2)
    subst i
    subst j
    have ht := target_inverse k 0 3 e
    change (e ∈ sharedEdges (targetCells k 0) (targetCells k 3)) ↔
      inverseEdge k e ∈ sharedEdges (sourceCells k 2) (sourceCells k 1) at ht
    have hr := ThreeOneOddSameParentPhysicalDispatch.reversed k 1 2 (by decide) (inverseEdge k e)
    change (inverseEdge k e ∈ sharedEdges (sourceCells k 2) (sourceCells k 1)) ↔
      ThreeOneOddSameParentPhysicalDispatch.physicalCase k 1 2 ((inverseEdge k e).2, (inverseEdge k e).1) at hr
    rw [ht, hr]
    simp [ThreeOneOddSameParentPhysicalDispatch.physicalCase, physicalCase, Fin.ext_iff]
  · have hi : i = (1 : Fin 4) := Fin.ext (by simpa using h12.1)
    have hj : j = (2 : Fin 4) := Fin.ext (by simpa using h12.2)
    subst i
    subst j
    have ht := target_inverse k 1 2 e
    change (e ∈ sharedEdges (targetCells k 1) (targetCells k 2)) ↔
      inverseEdge k e ∈ sharedEdges (sourceCells k 3) (sourceCells k 0) at ht
    have hr := ThreeOneOddSameParentPhysicalDispatch.reversed k 0 3 (by decide) (inverseEdge k e)
    change (inverseEdge k e ∈ sharedEdges (sourceCells k 3) (sourceCells k 0)) ↔
      ThreeOneOddSameParentPhysicalDispatch.physicalCase k 0 3 ((inverseEdge k e).2, (inverseEdge k e).1) at hr
    rw [ht, hr]
    simp [ThreeOneOddSameParentPhysicalDispatch.physicalCase, physicalCase, Fin.ext_iff]
  · have hi : i = (1 : Fin 4) := Fin.ext (by simpa using h13.1)
    have hj : j = (3 : Fin 4) := Fin.ext (by simpa using h13.2)
    subst i
    subst j
    have ht := target_inverse k 1 3 e
    change (e ∈ sharedEdges (targetCells k 1) (targetCells k 3)) ↔
      inverseEdge k e ∈ sharedEdges (sourceCells k 3) (sourceCells k 1) at ht
    have hr := ThreeOneOddSameParentPhysicalDispatch.reversed k 1 3 (by decide) (inverseEdge k e)
    change (inverseEdge k e ∈ sharedEdges (sourceCells k 3) (sourceCells k 1)) ↔
      ThreeOneOddSameParentPhysicalDispatch.physicalCase k 1 3 ((inverseEdge k e).2, (inverseEdge k e).1) at hr
    rw [ht, hr]
    simp [ThreeOneOddSameParentPhysicalDispatch.physicalCase, physicalCase, Fin.ext_iff]
  · have hi : i = (2 : Fin 4) := Fin.ext (by simpa using h23.1)
    have hj : j = (3 : Fin 4) := Fin.ext (by simpa using h23.2)
    subst i
    subst j
    have ht := target_inverse k 2 3 e
    change (e ∈ sharedEdges (targetCells k 2) (targetCells k 3)) ↔
      inverseEdge k e ∈ sharedEdges (sourceCells k 0) (sourceCells k 1) at ht
    rw [ht, ThreeOneOddSameParentPhysicalDispatch.ordered k 0 1 (by decide), coordinates23]

theorem reversed (k : ℕ) (i j : Fin 4) (hij : i < j) (e : Site × Site) :
    (e ∈ CellTile.boundaryEdges (targetCells k j) ∧ (e.2, e.1) ∈ CellTile.boundaryEdges (targetCells k i)) ↔
    physicalCase k i j (e.2, e.1) := by
  simpa only [sharedEdges, Set.mem_setOf_eq, Prod.mk.eta, and_comm] using ordered k i j hij (e.2, e.1)

end FLatticePaper.Tiles.TwoOneEvenSameParentPhysicalDispatch
