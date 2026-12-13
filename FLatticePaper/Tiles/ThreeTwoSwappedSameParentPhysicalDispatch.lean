import FLatticePaper.Tiles.ThreeTwoEvenSameParentPhysicalDispatch
import FLatticePaper.Tiles.SecondExitSameParentPhysicalTurn

/-! Exact physical interfaces of the swapped second odd exit. -/
namespace FLatticePaper.Tiles.ThreeTwoSwappedSameParentPhysicalDispatch

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue BoundaryWalks BoundaryTransport ThreeTwoEven FixedInterfaceExact
open ThreeTwoSwappedFirstThirdSharedCells SecondExitSameParentPhysicalTurn

/-- Phase-zero index reversal. -/
def flip (i : Fin 4) : Fin 4 := RotationOffsets.evenPToOddQ false i

theorem flip_val (i : Fin 4) : (flip i).val = 3 - i.val := by
  fin_cases i <;> decide

theorem flip_flip (i : Fin 4) : flip (flip i) = i := by
  apply Fin.ext
  rw [flip_val, flip_val]
  have hi := i.isLt
  omega

theorem flip_lt (r s : Fin 4) (hrs : r < s) : flip s < flip r := by
  have hr := r.isLt
  have hs := s.isLt
  have h : r.val < s.val := hrs
  have h1 := flip_val r
  have h2 := flip_val s
  change (flip s).val < (flip r).val
  omega

/-- Inverse vertex rotation, applied independently to both actual endpoints. -/
def inverseEdge (k : ℕ) (e : Site × Site) : Site × Site :=
  rotEInv (e.1 - turnOffset k, e.2 - turnOffset k)

theorem turn_inverse (k : ℕ) (e : Site × Site) : turnEdge k (inverseEdge k e) = e := by
  unfold turnEdge inverseEdge
  rw [rotE_rotEInv]
  simp [transE]

theorem inverse_turn (k : ℕ) (e : Site × Site) : inverseEdge k (turnEdge k e) = e := by
  rcases e with ⟨⟨x, y⟩, ⟨u, v⟩⟩
  simp [inverseEdge, turnEdge, transE, rotEInv, rotE, rotIInv, rotI]

/-- The checked turn theorem applied to the inverse edge. -/
theorem target_inverse (k : ℕ) (r s : Fin 4) (e : Site × Site) :
    e ∈ sharedEdges (targetCells k r) (targetCells k s) ↔
      inverseEdge k e ∈ sharedEdges (sourceCells k (flip r)) (sourceCells k (flip s)) := by
  have hr : RotationOffsets.evenPToOddQ false (flip r) = r := flip_flip r
  have hs : RotationOffsets.evenPToOddQ false (flip s) = s := flip_flip s
  have h := target_iff k (flip r) (flip s) e
  rw [hr, hs] at h
  constructor
  · intro he
    obtain ⟨a, ha, hturn⟩ := h.1 he
    have hback : inverseEdge k e = a := by rw [← hturn, inverse_turn]
    simpa only [hback] using ha
  · intro ha
    exact h.2 ⟨inverseEdge k e, ha, turn_inverse k e⟩

/-- Ordered target membership expressed by the checked ordinary case table. -/
theorem inverse_dispatch (k : ℕ) (r s : Fin 4) (hrs : r < s) (e : Site × Site) :
    e ∈ sharedEdges (targetCells k r) (targetCells k s) ↔
      ThreeTwoEvenSameParentPhysicalDispatch.physicalCase k (flip s) (flip r)
        ((inverseEdge k e).2, (inverseEdge k e).1) := by
  rw [target_inverse]
  have h := ThreeTwoEvenSameParentPhysicalDispatch.reversed k (flip s) (flip r) (flip_lt r s hrs) (inverseEdge k e)
  change ((inverseEdge k e) ∈ CellTile.boundaryEdges (sourceCells k (flip r)) ∧
    ((inverseEdge k e).2, (inverseEdge k e).1) ∈ CellTile.boundaryEdges (sourceCells k (flip s))) ↔
    ThreeTwoEvenSameParentPhysicalDispatch.physicalCase k (flip s) (flip r)
      ((inverseEdge k e).2, (inverseEdge k e).1) at h
  exact h

/-- Existential west-edge membership, with the anchor read from the lower endpoint. -/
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

def northRows01 (k : ℕ) (e : Site × Site) : Prop :=
  ((e.1.1 = den k + 1 ∧ den k - 1 ≤ e.1.2 ∧ e.1.2 ≤ 2 * den k - 4) ∨
    (e.1.1 = den k ∧ 2 * den k ≤ e.1.2 ∧ e.1.2 ≤ 3 * den k - 3)) ∧
  e.2 = (e.1.1, e.1.2 + 1)

def northRows23 (k : ℕ) (e : Site × Site) : Prop :=
  ((e.1.1 = 2 * den k ∧ 3 * den k - 4 ≤ e.1.2 ∧ e.1.2 ≤ 4 * den k - 7) ∨
    (e.1.1 = 2 * den k - 1 ∧ 4 * den k - 3 ≤ e.1.2 ∧ e.1.2 ≤ 5 * den k - 6)) ∧
  e.2 = (e.1.1, e.1.2 + 1)

def westEdge (x y : ℤ) : Site × Site := ((x + 1, y), (x, y))
def southEdge (x y : ℤ) : Site × Site := ((x, y + 1), (x, y))

/-- Six literal ascending swapped index cases, with directed target coordinates. -/
def physicalCase (k : ℕ) (r s : Fin 4) (e : Site × Site) : Prop :=
  (r = 0 ∧ s = 1 ∧ northRows01 k e) ∨
  (r = 0 ∧ s = 2 ∧ (e = westEdge (den k) (2 * den k - 3) ∨
    e = westEdge (den k - 2) (3 * den k - 2))) ∨
  (r = 0 ∧ s = 3 ∧ False) ∨
  (r = 1 ∧ s = 2 ∧ (e = southEdge (2 * den k - 1) (4 * den k - 4) ∨
    e = southEdge (den k + 1) (2 * den k - 3))) ∨
  (r = 1 ∧ s = 3 ∧ (e = westEdge (2 * den k + 1) (3 * den k - 4) ∨
    e = westEdge (2 * den k - 1) (4 * den k - 3))) ∨
  (r = 2 ∧ s = 3 ∧ northRows23 k e)

/-- The target (0,1) north rows are the turn of ordinary (2,3). -/
theorem coordinates01 (k : ℕ) (e : Site × Site) :
    ThreeTwoEvenSameParentPhysicalDispatch.physicalCase k 2 3
      ((inverseEdge k e).2, (inverseEdge k e).1) ↔ physicalCase k 0 1 e := by
  have hs : ThreeTwoEvenSameParentPhysicalDispatch.physicalCase k 2 3
      ((inverseEdge k e).2, (inverseEdge k e).1) ↔
      (∃ x y : ℤ, ThreeTwoEvenThirdFourthPhysicalEdges.edgeRow k x y ∧
        ((inverseEdge k e).2, (inverseEdge k e).1) = ThreeTwoEvenThirdFourthPhysicalEdges.westEdge x y) := by
    simp [ThreeTwoEvenSameParentPhysicalDispatch.physicalCase, Fin.ext_iff]
  have ht : physicalCase k 0 1 e ↔ northRows01 k e := by simp [physicalCase, Fin.ext_iff]
  rw [hs, ht]
  change (∃ x y : ℤ, ThreeTwoEvenThirdFourthPhysicalEdges.edgeRow k x y ∧
    ((inverseEdge k e).2, (inverseEdge k e).1) = (((x + 1, y) : Site), ((x, y) : Site))) ↔ _
  rw [west_exists_iff]
  rcases e with ⟨⟨a, b⟩, ⟨c, f⟩⟩
  simp [inverseEdge, rotEInv, rotIInv, turn_offset, Prod.mk_sub_mk,
    ThreeTwoEvenThirdFourthPhysicalEdges.edgeRow, northRows01, Prod.mk.injEq]
  omega

/-- The target (0,2) west terminals are the turn of ordinary (1,3). -/
theorem coordinates02 (k : ℕ) (e : Site × Site) :
    ThreeTwoEvenSameParentPhysicalDispatch.physicalCase k 1 3
      ((inverseEdge k e).2, (inverseEdge k e).1) ↔ physicalCase k 0 2 e := by
  have hs : ThreeTwoEvenSameParentPhysicalDispatch.physicalCase k 1 3
      ((inverseEdge k e).2, (inverseEdge k e).1) ↔
      ((inverseEdge k e).2, (inverseEdge k e).1) = ThreeTwoEvenSecondFourthPhysicalComplete.lowerEdge k ∨
      ((inverseEdge k e).2, (inverseEdge k e).1) = ThreeTwoEvenSecondFourthPhysicalComplete.upperEdge k := by
    simp [ThreeTwoEvenSameParentPhysicalDispatch.physicalCase, Fin.ext_iff]
  have ht : physicalCase k 0 2 e ↔ e = westEdge (den k) (2 * den k - 3) ∨
      e = westEdge (den k - 2) (3 * den k - 2) := by simp [physicalCase, Fin.ext_iff]
  rw [hs, ht]
  rcases e with ⟨⟨a, b⟩, ⟨c, f⟩⟩
  simp [inverseEdge, rotEInv, rotIInv, turn_offset, Prod.mk_sub_mk,
    ThreeTwoEvenSecondFourthPhysicalComplete.lowerEdge,
    ThreeTwoEvenSecondFourthPhysicalComplete.upperEdge, westEdge, Prod.mk.injEq]
  omega

/-- The target (0,3) extreme interface is empty. -/
theorem coordinates03 (k : ℕ) (e : Site × Site) :
    ThreeTwoEvenSameParentPhysicalDispatch.physicalCase k 0 3
      ((inverseEdge k e).2, (inverseEdge k e).1) ↔ physicalCase k 0 3 e := by
  simp [ThreeTwoEvenSameParentPhysicalDispatch.physicalCase, physicalCase, Fin.ext_iff]

/-- The target (1,2) south terminals are the turn of ordinary (1,2). -/
theorem coordinates12 (k : ℕ) (e : Site × Site) :
    ThreeTwoEvenSameParentPhysicalDispatch.physicalCase k 1 2
      ((inverseEdge k e).2, (inverseEdge k e).1) ↔ physicalCase k 1 2 e := by
  have hs : ThreeTwoEvenSameParentPhysicalDispatch.physicalCase k 1 2
      ((inverseEdge k e).2, (inverseEdge k e).1) ↔
      ((inverseEdge k e).2, (inverseEdge k e).1) = ThreeTwoEvenMiddlePhysicalComplete.firstEdge k ∨
      ((inverseEdge k e).2, (inverseEdge k e).1) = ThreeTwoEvenMiddlePhysicalComplete.secondEdge k := by
    simp [ThreeTwoEvenSameParentPhysicalDispatch.physicalCase, Fin.ext_iff]
  have ht : physicalCase k 1 2 e ↔ e = southEdge (2 * den k - 1) (4 * den k - 4) ∨
      e = southEdge (den k + 1) (2 * den k - 3) := by simp [physicalCase, Fin.ext_iff]
  rw [hs, ht]
  rcases e with ⟨⟨a, b⟩, ⟨c, f⟩⟩
  simp [inverseEdge, rotEInv, rotIInv, turn_offset, Prod.mk_sub_mk,
    ThreeTwoEvenMiddlePhysicalComplete.firstEdge,
    ThreeTwoEvenMiddlePhysicalComplete.secondEdge, southEdge, Prod.mk.injEq]
  omega

/-- The target (1,3) west terminals are the turn of ordinary (0,2). -/
theorem coordinates13 (k : ℕ) (e : Site × Site) :
    ThreeTwoEvenSameParentPhysicalDispatch.physicalCase k 0 2
      ((inverseEdge k e).2, (inverseEdge k e).1) ↔ physicalCase k 1 3 e := by
  have hs : ThreeTwoEvenSameParentPhysicalDispatch.physicalCase k 0 2
      ((inverseEdge k e).2, (inverseEdge k e).1) ↔
      ((inverseEdge k e).2, (inverseEdge k e).1) = ThreeTwoEvenFirstThirdPhysicalSpurs.lowerEdge k ∨
      ((inverseEdge k e).2, (inverseEdge k e).1) = ThreeTwoEvenFirstThirdPhysicalSpurs.upperEdge k := by
    simp [ThreeTwoEvenSameParentPhysicalDispatch.physicalCase, Fin.ext_iff]
  have ht : physicalCase k 1 3 e ↔ e = westEdge (2 * den k + 1) (3 * den k - 4) ∨
      e = westEdge (2 * den k - 1) (4 * den k - 3) := by simp [physicalCase, Fin.ext_iff]
  rw [hs, ht]
  rcases e with ⟨⟨a, b⟩, ⟨c, f⟩⟩
  simp [inverseEdge, rotEInv, rotIInv, turn_offset, Prod.mk_sub_mk,
    ThreeTwoEvenFirstThirdPhysicalSpurs.lowerEdge,
    ThreeTwoEvenFirstThirdPhysicalSpurs.upperEdge, westEdge, Prod.mk.injEq]
  omega

/-- The target (2,3) north rows are the turn of ordinary (0,1). -/
theorem coordinates23 (k : ℕ) (e : Site × Site) :
    ThreeTwoEvenSameParentPhysicalDispatch.physicalCase k 0 1
      ((inverseEdge k e).2, (inverseEdge k e).1) ↔ physicalCase k 2 3 e := by
  have hs : ThreeTwoEvenSameParentPhysicalDispatch.physicalCase k 0 1
      ((inverseEdge k e).2, (inverseEdge k e).1) ↔
      (∃ x y : ℤ, ThreeTwoEvenFirstSecondPhysicalEdges.edgeRow k x y ∧
        ((inverseEdge k e).2, (inverseEdge k e).1) = ThreeTwoEvenFirstSecondPhysicalEdges.westEdge x y) := by
    simp [ThreeTwoEvenSameParentPhysicalDispatch.physicalCase, Fin.ext_iff]
  have ht : physicalCase k 2 3 e ↔ northRows23 k e := by simp [physicalCase, Fin.ext_iff]
  rw [hs, ht]
  change (∃ x y : ℤ, ThreeTwoEvenFirstSecondPhysicalEdges.edgeRow k x y ∧
    ((inverseEdge k e).2, (inverseEdge k e).1) = (((x + 1, y) : Site), ((x, y) : Site))) ↔ _
  rw [west_exists_iff]
  rcases e with ⟨⟨a, b⟩, ⟨c, f⟩⟩
  simp [inverseEdge, rotEInv, rotIInv, turn_offset, Prod.mk_sub_mk,
    ThreeTwoEvenFirstSecondPhysicalEdges.edgeRow, northRows23, Prod.mk.injEq]
  omega

/-- The six value-pairs select the corresponding literal coordinate identity. -/
theorem coordinates (k : ℕ) (r s : Fin 4) (hrs : r < s) (e : Site × Site) :
    ThreeTwoEvenSameParentPhysicalDispatch.physicalCase k (flip s) (flip r)
      ((inverseEdge k e).2, (inverseEdge k e).1) ↔ physicalCase k r s e := by
  have hr := r.isLt
  have hs := s.isLt
  have hlt : r.val < s.val := hrs
  have hpairs : (r.val = 0 ∧ s.val = 1) ∨ (r.val = 0 ∧ s.val = 2) ∨
      (r.val = 0 ∧ s.val = 3) ∨ (r.val = 1 ∧ s.val = 2) ∨
      (r.val = 1 ∧ s.val = 3) ∨ (r.val = 2 ∧ s.val = 3) := by omega
  have h0 : flip (0 : Fin 4) = 3 := by decide
  have h1 : flip (1 : Fin 4) = 2 := by decide
  have h2 : flip (2 : Fin 4) = 1 := by decide
  have h3 : flip (3 : Fin 4) = 0 := by decide
  rcases hpairs with h01 | h02 | h03 | h12 | h13 | h23
  · have ha : r = (0 : Fin 4) := Fin.ext (by simpa using h01.1)
    have hb : s = (1 : Fin 4) := Fin.ext (by simpa using h01.2)
    subst r
    subst s
    simpa only [h0, h1] using coordinates01 k e
  · have ha : r = (0 : Fin 4) := Fin.ext (by simpa using h02.1)
    have hb : s = (2 : Fin 4) := Fin.ext (by simpa using h02.2)
    subst r
    subst s
    simpa only [h0, h2] using coordinates02 k e
  · have ha : r = (0 : Fin 4) := Fin.ext (by simpa using h03.1)
    have hb : s = (3 : Fin 4) := Fin.ext (by simpa using h03.2)
    subst r
    subst s
    simpa only [h0, h3] using coordinates03 k e
  · have ha : r = (1 : Fin 4) := Fin.ext (by simpa using h12.1)
    have hb : s = (2 : Fin 4) := Fin.ext (by simpa using h12.2)
    subst r
    subst s
    simpa only [h1, h2] using coordinates12 k e
  · have ha : r = (1 : Fin 4) := Fin.ext (by simpa using h13.1)
    have hb : s = (3 : Fin 4) := Fin.ext (by simpa using h13.2)
    subst r
    subst s
    simpa only [h1, h3] using coordinates13 k e
  · have ha : r = (2 : Fin 4) := Fin.ext (by simpa using h23.1)
    have hb : s = (3 : Fin 4) := Fin.ext (by simpa using h23.2)
    subst r
    subst s
    simpa only [h2, h3] using coordinates23 k e

/-- Complete ascending swapped Q-copy physical classification. -/
theorem ordered (k : ℕ) (r s : Fin 4) (hrs : r < s) (e : Site × Site) :
    e ∈ sharedEdges (targetCells k r) (targetCells k s) ↔ physicalCase k r s e := by
  rw [inverse_dispatch k r s hrs e]
  exact coordinates k r s hrs e

/-- The opposite direction is obtained by reversing the endpoints. -/
theorem reversed (k : ℕ) (r s : Fin 4) (hrs : r < s) (e : Site × Site) :
    (e ∈ CellTile.boundaryEdges (targetCells k s) ∧
      (e.2, e.1) ∈ CellTile.boundaryEdges (targetCells k r)) ↔
    physicalCase k r s (e.2, e.1) := by
  simpa only [sharedEdges, Set.mem_setOf_eq, Prod.mk.eta, and_comm] using
    ordered k r s hrs (e.2, e.1)

end FLatticePaper.Tiles.ThreeTwoSwappedSameParentPhysicalDispatch
