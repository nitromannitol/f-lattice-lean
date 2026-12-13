import FLatticePaper.Tiles.ThreeTwoEvenFirstThirdPhysicalComplete
import FLatticePaper.Tiles.ThreeTwoEvenSecondFourthSharedCells

/-! Translate the second-even P[0]/P[2] interface to P[1]/P[3]. -/
namespace FLatticePaper.Tiles.ThreeTwoEvenSecondFourthPhysicalComplete

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue ThreeTwoEven FixedInterfaceExact

abbrev displacement := ThreeTwoEvenSecondFourthSharedCells.displacement
abbrev firstCells := ThreeTwoEvenFirstThirdPhysicalSpurs.cells

def cells (k : ℕ) (i : Fin 4) : CellTile :=
  shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD i.val 0)

def lowerEdge (k : ℕ) : Site × Site :=
  ((2 - den k, 2 * den k + 2), (2 - den k, 2 * den k + 1))

def upperEdge (k : ℕ) : Site × Site :=
  ((3, 2 * den k + 4), (3, 2 * den k + 3))

/-- Both actual cell copies use the checked common displacement. -/
theorem cells_translate (k : ℕ) :
    cells k 1 = shift (firstCells k 0) (displacement k) ∧
    cells k 3 = shift (firstCells k 2) (displacement k) := by
  constructor
  · change shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 1 0) =
      shift (shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 0 0)) (displacement k)
    rw [shift_shift, ← (ThreeTwoEvenSecondFourthSharedCells.displacement_offsets k).1]
  · change shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 3 0) =
      shift (shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 2 0)) (displacement k)
    rw [shift_shift, ← (ThreeTwoEvenSecondFourthSharedCells.displacement_offsets k).2]

/-- Physical boundary membership translates both endpoints. -/
theorem physical_translate (k : ℕ) (e : Site × Site) :
    (e ∈ CellTile.boundaryEdges (cells k 1) ∧
      (e.2, e.1) ∈ CellTile.boundaryEdges (cells k 3)) ↔
    (e.1 - displacement k, e.2 - displacement k) ∈ sharedEdges (firstCells k 0) (firstCells k 2) := by
  rw [(cells_translate k).1, (cells_translate k).2,
    AltItem5.mem_boundaryEdges_shift, AltItem5.mem_boundaryEdges_shift]
  rfl

/-- The lower terminal edge after the common translation. -/
theorem translated_lower (k : ℕ) (e : Site × Site) :
    (e.1 - displacement k, e.2 - displacement k) = ThreeTwoEvenFirstThirdPhysicalSpurs.lowerEdge k ↔
      e = lowerEdge k := by
  rcases e with ⟨⟨x, y⟩, ⟨x', y'⟩⟩
  simp only [ThreeTwoEvenSecondFourthSharedCells.displacement,
    ThreeTwoEvenFirstThirdPhysicalSpurs.lowerEdge, lowerEdge, Prod.mk_sub_mk, Prod.mk.injEq]
  constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- The upper terminal edge after the common translation. -/
theorem translated_upper (k : ℕ) (e : Site × Site) :
    (e.1 - displacement k, e.2 - displacement k) = ThreeTwoEvenFirstThirdPhysicalSpurs.upperEdge k ↔
      e = upperEdge k := by
  rcases e with ⟨⟨x, y⟩, ⟨x', y'⟩⟩
  simp only [ThreeTwoEvenSecondFourthSharedCells.displacement,
    ThreeTwoEvenFirstThirdPhysicalSpurs.upperEdge, upperEdge, Prod.mk_sub_mk, Prod.mk.injEq]
  constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- Exact P[1]-directed shared edges and P[3] reversals. -/
theorem physical_shared_iff (k : ℕ) (e : Site × Site) :
    (e ∈ CellTile.boundaryEdges (cells k 1) ∧
      (e.2, e.1) ∈ CellTile.boundaryEdges (cells k 3)) ↔
    e = lowerEdge k ∨ e = upperEdge k := by
  rw [physical_translate, ThreeTwoEvenFirstThirdPhysicalComplete.physical_shared_iff,
    translated_lower, translated_upper]

/-- Exact reverse-directed shared edges. -/
theorem reverse_physical_shared_iff (k : ℕ) (e : Site × Site) :
    (e ∈ CellTile.boundaryEdges (cells k 3) ∧
      (e.2, e.1) ∈ CellTile.boundaryEdges (cells k 1)) ↔
    (e.2, e.1) = lowerEdge k ∨ (e.2, e.1) = upperEdge k := by
  simpa only [Prod.mk.eta, and_comm] using physical_shared_iff k (e.2, e.1)

end FLatticePaper.Tiles.ThreeTwoEvenSecondFourthPhysicalComplete
