import FLatticePaper.Tiles.ThreeTwoEvenFirstSecondPhysicalEdges
import FLatticePaper.Tiles.ThreeOneEvenGrade

/-! The first-even period-neighbor interfaces are translations of the checked second-even interface. -/
namespace FLatticePaper.Tiles.ThreeOneEvenPeriodNeighborPhysical

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue ThreeOneHorizontal FixedInterfaceExact

/-- Actual indexed copies of the repeated first-exit odd parent. -/
def cells (k : ℕ) (i : Fin 4) : CellTile :=
  shift (cellTileOf (oddTile (run k))) ((evenP (exitWord k)).getD i.val 0)

def firstShift (k : ℕ) : Site := (1 - denominator k, -1)
def secondShift (k : ℕ) : Site := (1, denominator k + 3)

theorem parent_word (k : ℕ) : run k = ThreeTwoEven.oddRun k := rfl

theorem denominator_eq (k : ℕ) : denominator k = ThreeTwoEven.den k := by
  dsimp [denominator, ThreeTwoEven.den, ThreeTwoEven.halfDen]
  omega

/-- The two checked common translations at the actual indices. -/
theorem placement_offsets (k : ℕ) :
    (evenP (exitWord k)).getD 0 0 = (evenP (ThreeTwoEven.exitWord k)).getD 0 0 + firstShift k ∧
    (evenP (exitWord k)).getD 1 0 = (evenP (ThreeTwoEven.exitWord k)).getD 1 0 + firstShift k ∧
    (evenP (exitWord k)).getD 2 0 = (evenP (exitWord k)).getD 0 0 + secondShift k ∧
    (evenP (exitWord k)).getD 3 0 = (evenP (exitWord k)).getD 1 0 + secondShift k := by
  have h0 : (evenP (exitWord k)).getD 0 0 = 0 := by simp [ThreeOneEvenGrade.first_exit_p_offsets]
  have h1 : (evenP (exitWord k)).getD 1 0 = (1 - denominator k, denominator k + 1) := by
    simp [ThreeOneEvenGrade.first_exit_p_offsets]
  have h2 : (evenP (exitWord k)).getD 2 0 = (1, denominator k + 3) := by
    simp [ThreeOneEvenGrade.first_exit_p_offsets]
  have h3 : (evenP (exitWord k)).getD 3 0 = (2 - denominator k, 2 * denominator k + 4) := by
    simp [ThreeOneEvenGrade.first_exit_p_offsets]
  constructor
  · rw [h0, ThreeTwoEven.p0, ← denominator_eq]
    apply Prod.ext
    · change (0 : ℤ) = (denominator k - 1) + (1 - denominator k)
      omega
    · change (0 : ℤ) = (1 : ℤ) + (-1)
      omega
  constructor
  · rw [h1, ThreeTwoEven.p1, ← denominator_eq]
    apply Prod.ext
    · change 1 - denominator k = (0 : ℤ) + (1 - denominator k)
      omega
    · change denominator k + 1 = (denominator k + 2) + (-1)
      omega
  constructor
  · rw [h2, h0]
    simp [secondShift]
  · rw [h3, h1]
    apply Prod.ext
    · change 2 - denominator k = (1 - denominator k) + 1
      omega
    · change 2 * denominator k + 4 = (denominator k + 1) + (denominator k + 3)
      omega

/-- The first two actual cells are translates of the second-exit source copies. -/
theorem first_cells_translate (k : ℕ) :
    cells k 0 = shift (ThreeTwoEvenFirstSecondPhysicalEdges.cells k 0) (firstShift k) ∧
    cells k 1 = shift (ThreeTwoEvenFirstSecondPhysicalEdges.cells k 1) (firstShift k) := by
  constructor
  · change shift (cellTileOf (oddTile (run k))) ((evenP (exitWord k)).getD 0 0) =
      shift (shift (cellTileOf (oddTile (ThreeTwoEven.oddRun k))) ((evenP (ThreeTwoEven.exitWord k)).getD 0 0)) (firstShift k)
    rw [← parent_word, shift_shift, ← (placement_offsets k).1]
  · change shift (cellTileOf (oddTile (run k))) ((evenP (exitWord k)).getD 1 0) =
      shift (shift (cellTileOf (oddTile (ThreeTwoEven.oddRun k))) ((evenP (ThreeTwoEven.exitWord k)).getD 1 0)) (firstShift k)
    rw [← parent_word, shift_shift, ← (placement_offsets k).2.1]

/-- The third and fourth actual cells are translates of the first two. -/
theorem second_cells_translate (k : ℕ) :
    cells k 2 = shift (cells k 0) (secondShift k) ∧
    cells k 3 = shift (cells k 1) (secondShift k) := by
  constructor
  · change shift (cellTileOf (oddTile (run k))) ((evenP (exitWord k)).getD 2 0) =
      shift (shift (cellTileOf (oddTile (run k))) ((evenP (exitWord k)).getD 0 0)) (secondShift k)
    rw [shift_shift, ← (placement_offsets k).2.2.1]
  · change shift (cellTileOf (oddTile (run k))) ((evenP (exitWord k)).getD 3 0) =
      shift (shift (cellTileOf (oddTile (run k))) ((evenP (exitWord k)).getD 1 0)) (secondShift k)
    rw [shift_shift, ← (placement_offsets k).2.2.2]

/-- Translate both endpoints of a physical shared edge. -/
theorem shared_shift_iff (P Q : CellTile) (t : Site) (e : Site × Site) :
    e ∈ sharedEdges (shift P t) (shift Q t) ↔ (e.1 - t, e.2 - t) ∈ sharedEdges P Q := by
  change (e ∈ CellTile.boundaryEdges (shift P t) ∧ (e.2, e.1) ∈ CellTile.boundaryEdges (shift Q t)) ↔ _
  rw [AltItem5.mem_boundaryEdges_shift, AltItem5.mem_boundaryEdges_shift]
  rfl

/-- First and third period-neighbor rows, with lower-x west-edge anchor. -/
def firstRow (k : ℕ) (x y : ℤ) : Prop :=
  (y = denominator k + 1 ∧ 2 - denominator k ≤ x ∧ x ≤ -1) ∨
  (y = denominator k + 2 ∧ 3 ≤ x ∧ x ≤ denominator k)

def secondRow (k : ℕ) (x y : ℤ) : Prop :=
  (y = 2 * denominator k + 4 ∧ 3 - denominator k ≤ x ∧ x ≤ 0) ∨
  (y = 2 * denominator k + 5 ∧ 4 ≤ x ∧ x ≤ denominator k + 1)

def westEdge (x y : ℤ) : Site × Site := ((x + 1, y), (x, y))

/-- Exact P[0]-directed physical interface against P[1]. -/
theorem first_shared_iff (k : ℕ) (e : Site × Site) :
    e ∈ sharedEdges (cells k 0) (cells k 1) ↔ ∃ x y : ℤ, firstRow k x y ∧ e = westEdge x y := by
  rw [(first_cells_translate k).1, (first_cells_translate k).2, shared_shift_iff,
    ThreeTwoEvenFirstSecondPhysicalEdges.physical_shared_iff]
  constructor
  · rintro ⟨x, y, hr, he⟩
    refine ⟨x + (1 - denominator k), y - 1, ?_, ?_⟩
    · dsimp [ThreeTwoEvenFirstSecondPhysicalEdges.edgeRow] at hr
      rw [← denominator_eq] at hr
      dsimp [firstRow]
      omega
    · rcases e with ⟨⟨a, b⟩, ⟨c, f⟩⟩
      simp only [ThreeTwoEvenFirstSecondPhysicalEdges.westEdge,
        firstShift, Prod.mk_sub_mk, Prod.mk.injEq] at he
      simp only [westEdge, Prod.mk.injEq]
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := he
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · rintro ⟨x, y, hr, rfl⟩
    refine ⟨x - (1 - denominator k), y + 1, ?_, ?_⟩
    · dsimp [firstRow] at hr
      dsimp [ThreeTwoEvenFirstSecondPhysicalEdges.edgeRow]
      rw [← denominator_eq]
      omega
    · have hx : (x + 1) - (1 - denominator k) = (x - (1 - denominator k)) + 1 := by omega
      have hy : y - (-1 : ℤ) = y + 1 := by omega
      simp only [westEdge, ThreeTwoEvenFirstSecondPhysicalEdges.westEdge,
        firstShift, Prod.mk_sub_mk, hx, hy]

/-- Exact P[2]-directed physical interface against P[3]. -/
theorem second_shared_iff (k : ℕ) (e : Site × Site) :
    e ∈ sharedEdges (cells k 2) (cells k 3) ↔ ∃ x y : ℤ, secondRow k x y ∧ e = westEdge x y := by
  rw [(second_cells_translate k).1, (second_cells_translate k).2, shared_shift_iff, first_shared_iff]
  constructor
  · rintro ⟨x, y, hr, he⟩
    refine ⟨x + 1, y + (denominator k + 3), ?_, ?_⟩
    · dsimp [firstRow] at hr
      dsimp [secondRow]
      omega
    · rcases e with ⟨⟨a, b⟩, ⟨c, f⟩⟩
      simp only [westEdge, secondShift, Prod.mk_sub_mk, Prod.mk.injEq] at he ⊢
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := he
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · rintro ⟨x, y, hr, rfl⟩
    refine ⟨x - 1, y - (denominator k + 3), ?_, ?_⟩
    · dsimp [secondRow] at hr
      dsimp [firstRow]
      omega
    · have hx : (x + 1) - 1 = (x - 1) + 1 := by omega
      simp only [westEdge, secondShift, Prod.mk_sub_mk, hx]

/-- Reverse physical direction for P[0]/P[1]. -/
theorem first_reverse_iff (k : ℕ) (e : Site × Site) :
    (e ∈ CellTile.boundaryEdges (cells k 1) ∧ (e.2, e.1) ∈ CellTile.boundaryEdges (cells k 0)) ↔
      ∃ x y : ℤ, firstRow k x y ∧ (e.2, e.1) = westEdge x y := by
  simpa only [sharedEdges, Set.mem_setOf_eq, Prod.mk.eta, and_comm] using first_shared_iff k (e.2, e.1)

/-- Reverse physical direction for P[2]/P[3]. -/
theorem second_reverse_iff (k : ℕ) (e : Site × Site) :
    (e ∈ CellTile.boundaryEdges (cells k 3) ∧ (e.2, e.1) ∈ CellTile.boundaryEdges (cells k 2)) ↔
      ∃ x y : ℤ, secondRow k x y ∧ (e.2, e.1) = westEdge x y := by
  simpa only [sharedEdges, Set.mem_setOf_eq, Prod.mk.eta, and_comm] using second_shared_iff k (e.2, e.1)

end FLatticePaper.Tiles.ThreeOneEvenPeriodNeighborPhysical
