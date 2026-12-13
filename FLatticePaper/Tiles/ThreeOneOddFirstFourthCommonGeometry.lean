import FLatticePaper.Tiles.SameParentOddExits
import FLatticePaper.Tiles.BaseCellIdentities

/-! Exact sites and cells shared by the ordinary first odd-exit Q0/Q3 copies. -/
namespace FLatticePaper.Tiles.ThreeOneOddFirstFourthCommonGeometry

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue MixedPieces ThreeOneHorizontal

theorem offsets (k : ℕ) :
    (oddQ (exitWord k)).getD 0 0 = (2 * denominator k, 2) ∧
    (oddQ (exitWord k)).getD 3 0 = (2, denominator k + 2) := by
  have hph : phase (exitWord k) = 1 := by
    simp [phase, exitWord, run, List.count_replicate]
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
  simp [oddQ, qOffsetsOdd, hph, hp, hq, texV1Odd, texV1Even, texV2, Prod.ext_iff]
  all_goals omega

theorem parent_tile (k : ℕ) : evenTile (run k) = stairF (denominator k + 1) := by
  dsimp [run, denominator]
  rw [SiteBase.evenTile_rep_three]
  congr 1

/-- The shared physical sites form the full three-by-three rectangle. -/
theorem shared_site_iff (k : ℕ) (z : Site) :
    (z ∈ shift (evenTile (run k)) ((oddQ (exitWord k)).getD 0 0) ∧
      z ∈ shift (evenTile (run k)) ((oddQ (exitWord k)).getD 3 0)) ↔
    denominator k + 1 ≤ z.1 ∧ z.1 ≤ denominator k + 3 ∧
      denominator k + 2 ≤ z.2 ∧ z.2 ≤ denominator k + 4 := by
  rcases z with ⟨x, y⟩
  have hd : 4 ≤ denominator k := by dsimp [denominator]; omega
  have hstair : 3 ≤ denominator k + 1 := by omega
  obtain ⟨h0, h3⟩ := offsets k
  simp only [Standard.mem_shift, h0, h3, parent_tile, Prod.mk_sub_mk,
    BaseTileProps.mem_stairF_ab _ hstair]
  omega

/-- The shared cell origins form the full two-by-two rectangle. -/
theorem shared_cell_iff (k : ℕ) (z : Site) :
    (z ∈ shift (cellTileOf (evenTile (run k))) ((oddQ (exitWord k)).getD 0 0) ∧
      z ∈ shift (cellTileOf (evenTile (run k))) ((oddQ (exitWord k)).getD 3 0)) ↔
    denominator k + 1 ≤ z.1 ∧ z.1 ≤ denominator k + 2 ∧
      denominator k + 2 ≤ z.2 ∧ z.2 ≤ denominator k + 3 := by
  rcases z with ⟨x, y⟩
  have hd : 4 ≤ denominator k := by dsimp [denominator]; omega
  have hstair : 3 ≤ denominator k + 1 := by omega
  obtain ⟨h0, h3⟩ := offsets k
  simp only [Standard.mem_shift, h0, h3, parent_tile,
    BaseCellIdentities.cellTileOf_stairF _ hstair, Prod.mk_sub_mk,
    mem_stairCells _ hstair, stairInT]
  omega

/-- The previously checked common cell satisfies the exact interval criterion. -/
theorem existing_witness_intervals (k : ℕ) :
    denominator k + 1 ≤ (denominator k + 1) ∧ (denominator k + 1) ≤ denominator k + 2 ∧
      denominator k + 2 ≤ (denominator k + 2) ∧ (denominator k + 2) ≤ denominator k + 3 := by
  exact (shared_cell_iff k (denominator k + 1, denominator k + 2)).1
    (SameParentOddExits.first_common_cell k)

end FLatticePaper.Tiles.ThreeOneOddFirstFourthCommonGeometry
