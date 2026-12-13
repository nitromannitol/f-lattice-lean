import FLatticePaper.Tiles.ThreeOneOddFirstFourthCommonGeometry
import FLatticePaper.Tiles.AltItem5

/-! Translation between the two ordinary first-odd period pairs. -/
namespace FLatticePaper.Tiles.ThreeOneOddPeriodMateTranslation

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue MixedPieces ThreeOneHorizontal

def displacement (k : ℕ) : Site := (1 - 3 * denominator k, denominator k - 1)

def cells (k : ℕ) (i : Fin 4) : CellTile :=
  shift (cellTileOf (evenTile (run k))) ((oddQ (exitWord k)).getD i.val 0)

/-- The two actual Q placements differ by one common vector. -/
theorem displacement_offsets (k : ℕ) :
    (oddQ (exitWord k)).getD 2 0 = (oddQ (exitWord k)).getD 0 0 + displacement k ∧
    (oddQ (exitWord k)).getD 3 0 = (oddQ (exitWord k)).getD 1 0 + displacement k := by
  have hph : phase (exitWord k) = 1 := by simp [phase, exitWord, run, List.count_replicate]
  have hp : (parentsAt (exitWord k)).odd = ⟨1, denominator k⟩ := by
    dsimp [exitWord, run, denominator]
    rw [parentsAt_append_singleton]
    exact BaseTileProps.cur_odd_three (k + 1)
  have hq : (parentsAt (exitWord k)).even = ⟨1, denominator k + 1⟩ := by
    dsimp [exitWord, run, denominator]
    rw [parentsAt_append_singleton]
    change (parentsAt (List.replicate (k + 1) Digit.three)).current .even = _
    rw [BaseTileProps.cur_even_three]
    congr 1
  simp [oddQ, qOffsetsOdd, hph, hp, hq, texV1Odd, texV1Even, texV2, displacement, Prod.ext_iff]
  all_goals omega

/-- The Q2/Q3 cells are translates of the actual Q0/Q1 cells. -/
theorem cells_translate (k : ℕ) :
    cells k 2 = shift (cells k 0) (displacement k) ∧
    cells k 3 = shift (cells k 1) (displacement k) := by
  constructor
  · change shift (cellTileOf (evenTile (run k))) ((oddQ (exitWord k)).getD 2 0) =
      shift (shift (cellTileOf (evenTile (run k))) ((oddQ (exitWord k)).getD 0 0)) (displacement k)
    rw [shift_shift, ← (displacement_offsets k).1]
  · change shift (cellTileOf (evenTile (run k))) ((oddQ (exitWord k)).getD 3 0) =
      shift (shift (cellTileOf (evenTile (run k))) ((oddQ (exitWord k)).getD 1 0)) (displacement k)
    rw [shift_shift, ← (displacement_offsets k).2]

/-- Translate both endpoints in the Q2-directed physical interface. -/
theorem forward_translate (k : ℕ) (e : Site × Site) :
    (e ∈ CellTile.boundaryEdges (cells k 2) ∧ (e.2, e.1) ∈ CellTile.boundaryEdges (cells k 3)) ↔
    ((e.1 - displacement k, e.2 - displacement k) ∈ CellTile.boundaryEdges (cells k 0) ∧
      (e.2 - displacement k, e.1 - displacement k) ∈ CellTile.boundaryEdges (cells k 1)) := by
  rw [(cells_translate k).1, (cells_translate k).2,
    AltItem5.mem_boundaryEdges_shift, AltItem5.mem_boundaryEdges_shift]

/-- Translate both endpoints in the Q3-directed physical interface. -/
theorem reverse_translate (k : ℕ) (e : Site × Site) :
    (e ∈ CellTile.boundaryEdges (cells k 3) ∧ (e.2, e.1) ∈ CellTile.boundaryEdges (cells k 2)) ↔
    ((e.1 - displacement k, e.2 - displacement k) ∈ CellTile.boundaryEdges (cells k 1) ∧
      (e.2 - displacement k, e.1 - displacement k) ∈ CellTile.boundaryEdges (cells k 0)) := by
  rw [(cells_translate k).2, (cells_translate k).1,
    AltItem5.mem_boundaryEdges_shift, AltItem5.mem_boundaryEdges_shift]

end FLatticePaper.Tiles.ThreeOneOddPeriodMateTranslation
