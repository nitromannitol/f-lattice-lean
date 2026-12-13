import FLatticePaper.Tiles.TwoOneEvenMiddleCommonGeometry
import FLatticePaper.Tiles.SameParentOddExits

/-! Site and cell-origin separation of the actual first swapped-even P0/P3 copies. -/
namespace FLatticePaper.Tiles.TwoOneEvenFirstFourthDisjoint

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SurgicalWeak ChildGlue MixedPieces BoundaryTransport ThreeOneHorizontal
open TwoOneEvenSameParentPhysicalDispatch TwoOneEvenMiddleCommonGeometry

theorem source_offsets (k : ℕ) :
    (oddQ (exitWord k)).getD 2 0 = (1 - denominator k, denominator k + 1) ∧
    (oddQ (exitWord k)).getD 1 0 = (3 * denominator k + 1, 3) := by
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
  simp [oddQ, qOffsetsOdd, hph, hp, hq, texV1Odd, texV1Even, texV2, Prod.ext_iff]
  all_goals omega

/-- The two source-site copies lie on opposite sides of a strict horizontal gap. -/
theorem source_x_bounds (k : ℕ) (z : Site) :
    (z ∈ shift (evenTile (run k)) ((oddQ (exitWord k)).getD 2 0) → z.1 ≤ 2) ∧
    (z ∈ shift (evenTile (run k)) ((oddQ (exitWord k)).getD 1 0) → 2 * denominator k + 2 ≤ z.1) := by
  rcases z with ⟨x, y⟩
  have hd : 4 ≤ denominator k := by dsimp [denominator]; omega
  have hs : 3 ≤ denominator k + 1 := by omega
  obtain ⟨h2, h1⟩ := source_offsets k
  constructor
  · intro h
    simp only [Standard.mem_shift, h2, ThreeOneOddFirstFourthCommonGeometry.parent_tile,
      Prod.mk_sub_mk, BaseTileProps.mem_stairF_ab _ hs] at h
    omega
  · intro h
    simp only [Standard.mem_shift, h1, ThreeOneOddFirstFourthCommonGeometry.parent_tile,
      Prod.mk_sub_mk, BaseTileProps.mem_stairF_ab _ hs] at h
    omega

theorem source_sites_disjoint (k : ℕ) :
    Disjoint (shift (evenTile (run k)) ((oddQ (exitWord k)).getD 2 0))
      (shift (evenTile (run k)) ((oddQ (exitWord k)).getD 1 0)) := by
  apply Finset.disjoint_left.mpr
  intro z h2 h1
  have hb := source_x_bounds k z
  have hd : 4 ≤ denominator k := by dsimp [denominator]; omega
  have ha := hb.1 h2
  have hc := hb.2 h1
  omega

/-- The checked site-copy turns carry source Q2/Q1 to target P0/P3. -/
theorem target_sites_disjoint (k : ℕ) : Disjoint (targetSites k 0) (targetSites k 3) := by
  have h2 := rotated_site_copy k (2 : Fin 4)
  have h1 := rotated_site_copy k (1 : Fin 4)
  change shift (rot (shift (evenTile (run k)) ((oddQ (exitWord k)).getD 2 0))) (turnOffset k) = targetSites k 0 at h2
  change shift (rot (shift (evenTile (run k)) ((oddQ (exitWord k)).getD 1 0))) (turnOffset k) = targetSites k 3 at h1
  apply Finset.disjoint_left.mpr
  intro z hz0 hz3
  rw [← h2, Standard.mem_shift, Standard.mem_rot] at hz0
  rw [← h1, Standard.mem_shift, Standard.mem_rot] at hz3
  exact (Finset.disjoint_left.mp (source_sites_disjoint k)) hz0 hz3

/-- A placed cell origin belongs to the corresponding placed site tile. -/
theorem placed_cell_site (T : Tile) (a z : Site)
    (hz : z ∈ shift (cellTileOf T) a) : z ∈ shift T a := by
  rw [Standard.mem_shift] at hz ⊢
  exact (Finset.mem_filter.mp hz).1

theorem target_cells_disjoint (k : ℕ) : Disjoint (targetCells k 0) (targetCells k 3) := by
  apply Finset.disjoint_left.mpr
  intro z hz0 hz3
  apply (Finset.disjoint_left.mp (target_sites_disjoint k))
  · exact placed_cell_site _ _ _ hz0
  · exact placed_cell_site _ _ _ hz3

theorem target_sites_inter_empty (k : ℕ) : targetSites k 0 ∩ targetSites k 3 = ∅ := by
  ext z
  simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
  rintro ⟨h0, h3⟩
  exact (Finset.disjoint_left.mp (target_sites_disjoint k)) h0 h3

theorem target_cells_inter_empty (k : ℕ) : targetCells k 0 ∩ targetCells k 3 = ∅ := by
  ext z
  simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
  rintro ⟨h0, h3⟩
  exact (Finset.disjoint_left.mp (target_cells_disjoint k)) h0 h3

end FLatticePaper.Tiles.TwoOneEvenFirstFourthDisjoint
