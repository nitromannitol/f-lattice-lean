import FLatticePaper.Tiles.ThreeTwoEvenFirstSecondPhysicalEdges
import FLatticePaper.Tiles.ThreeTwoEvenThirdFourthDisjointCells

/-! Translate the second-even P[0]/P[1] directed physical interface to P[2]/P[3]. -/
namespace FLatticePaper.Tiles.ThreeTwoEvenThirdFourthPhysicalEdges

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue ThreeTwoEven FixedInterfaceExact

abbrev displacement := ThreeTwoEvenThirdFourthDisjointCells.displacement
abbrev firstCells := ThreeTwoEvenFirstSecondPhysicalEdges.cells

/-- The actual indexed cell copies. -/
def cells (k : ℕ) (i : Fin 4) : CellTile :=
  shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD i.val 0)

/-- West-directed edges on the two translated rows. -/
def edgeRow (k : ℕ) (x y : ℤ) : Prop :=
  (y = 2 * den k + 1 ∧ 4 - 2 * den k ≤ x ∧ x ≤ 1 - den k) ∨
  (y = 2 * den k + 2 ∧ 5 - den k ≤ x ∧ x ≤ 2)

def westEdge (x y : ℤ) : Site × Site := ((x + 1, y), (x, y))

/-- Both actual cell copies are translations of the corresponding earlier copies. -/
theorem cells_translate (k : ℕ) :
    cells k 2 = shift (firstCells k 0) (displacement k) ∧
    cells k 3 = shift (firstCells k 1) (displacement k) := by
  constructor
  · change shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 2 0) =
      shift (shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 0 0)) (displacement k)
    rw [shift_shift, ← (ThreeTwoEvenThirdFourthDisjointCells.displacement_offsets k).1]
  · change shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 3 0) =
      shift (shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 1 0)) (displacement k)
    rw [shift_shift, ← (ThreeTwoEvenThirdFourthDisjointCells.displacement_offsets k).2]

/-- Physical boundary membership transports both endpoints by the common displacement. -/
theorem physical_translate (k : ℕ) (e : Site × Site) :
    (e ∈ CellTile.boundaryEdges (cells k 2) ∧
      (e.2, e.1) ∈ CellTile.boundaryEdges (cells k 3)) ↔
    (e.1 - displacement k, e.2 - displacement k) ∈ sharedEdges (firstCells k 0) (firstCells k 1) := by
  rw [(cells_translate k).1, (cells_translate k).2,
    AltItem5.mem_boundaryEdges_shift, AltItem5.mem_boundaryEdges_shift]
  rfl

/-- The exact P[2]-directed shared edges, with their P[3] reversals. -/
theorem physical_shared_iff (k : ℕ) (e : Site × Site) :
    (e ∈ CellTile.boundaryEdges (cells k 2) ∧
      (e.2, e.1) ∈ CellTile.boundaryEdges (cells k 3)) ↔
    ∃ x y : ℤ, edgeRow k x y ∧ e = westEdge x y := by
  rw [physical_translate, ThreeTwoEvenFirstSecondPhysicalEdges.physical_shared_iff]
  constructor
  · rintro ⟨x, y, hr, he⟩
    refine ⟨x + (3 - 2 * den k), y + (den k - 1), ?_, ?_⟩
    · dsimp [ThreeTwoEvenFirstSecondPhysicalEdges.edgeRow] at hr
      dsimp [edgeRow]
      omega
    · rcases e with ⟨⟨a, b⟩, ⟨c, f⟩⟩
      simp only [ThreeTwoEvenFirstSecondPhysicalEdges.westEdge,
        ThreeTwoEvenThirdFourthDisjointCells.displacement, Prod.mk_sub_mk, Prod.mk.injEq] at he
      simp only [westEdge, Prod.mk.injEq]
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := he
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · rintro ⟨x, y, hr, rfl⟩
    refine ⟨x - (3 - 2 * den k), y - (den k - 1), ?_, ?_⟩
    · dsimp [edgeRow] at hr
      dsimp [ThreeTwoEvenFirstSecondPhysicalEdges.edgeRow]
      omega
    · have h : (x + 1) - (3 - 2 * den k) = (x - (3 - 2 * den k)) + 1 := by
        omega
      simp only [westEdge, ThreeTwoEvenFirstSecondPhysicalEdges.westEdge,
        ThreeTwoEvenThirdFourthDisjointCells.displacement, Prod.mk_sub_mk, h]

/-- The exact P[3]-directed shared edges, with their P[2] reversals. -/
theorem reverse_physical_shared_iff (k : ℕ) (e : Site × Site) :
    (e ∈ CellTile.boundaryEdges (cells k 3) ∧
      (e.2, e.1) ∈ CellTile.boundaryEdges (cells k 2)) ↔
    ∃ x y : ℤ, edgeRow k x y ∧ (e.2, e.1) = westEdge x y := by
  simpa only [Prod.mk.eta, and_comm] using physical_shared_iff k (e.2, e.1)

end FLatticePaper.Tiles.ThreeTwoEvenThirdFourthPhysicalEdges
