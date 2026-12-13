import FLatticePaper.Tiles.ThreeOneHorizontal
import FLatticePaper.Tiles.ThreeExitCoordinates
import FLatticePaper.Tiles.BaseCellIdentities
import FLatticePaper.Tiles.AltItem5

/-! # Physical horizontal contact at the first three-run exit

The odd child uses odd-parent copy 0 and even-parent copy 2. This file
computes their physical cell-boundary intersection directly from the ladder
and stair cell sets, in the actual (untranslated) placement.
-/

namespace FLatticePaper.Tiles.ThreeOnePhysicalJ1

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeOneHorizontal
open BaseCellIdentities

private theorem phase_exit (k : ℕ) : phase (exitWord k) = 1 := by
  simp [exitWord, run, phase, List.count_replicate]

private theorem parent_odd (k : ℕ) : (parentsAt (exitWord k)).odd = ⟨1, denominator k⟩ := by
  dsimp [exitWord, run, denominator]
  rw [parentsAt_append_singleton]
  exact BaseTileProps.cur_odd_three (k + 1)

private theorem parent_even (k : ℕ) : (parentsAt (exitWord k)).even = ⟨1, denominator k + 1⟩ := by
  dsimp [exitWord, run, denominator]
  rw [parentsAt_append_singleton]
  change (parentsAt (List.replicate (k + 1) Digit.three)).current .even = _
  rw [BaseTileProps.cur_even_three]
  congr 1

private theorem p_table (k : ℕ) :
    oddP (exitWord k) = [0, (denominator k + 2, denominator k + 4)] := by
  simp [oddP, pOffsetsOdd, phase_exit, parent_even, texV1Even, texV2, Prod.ext_iff]; omega

private theorem q_table (k : ℕ) :
    oddQ (exitWord k) = [(2 * denominator k, 2), (3 * denominator k + 1, 3),
      (1 - denominator k, denominator k + 1), (2, denominator k + 2)] := by
  simp [oddQ, qOffsetsOdd, phase_exit, parent_odd, parent_even, texV1Odd, texV1Even, texV2,
    Prod.ext_iff]; omega

/-- The actual odd-child placement indices for the selected horizontal pair. -/
theorem actual_offsets (k : ℕ) :
    (oddP (exitWord k)).getD 0 0 = 0 ∧
    (oddQ (exitWord k)).getD 2 0 = (1 - denominator k, denominator k + 1) := by
  rw [p_table, q_table]
  constructor <;> rfl

/-- The placed odd parent's cell tile, odd-child index 0. -/
def oddCells (k : ℕ) : CellTile :=
  shift (cellTileOf (oddTile (run k))) ((oddP (exitWord k)).getD 0 0)

/-- The placed even parent's cell tile, odd-child index 2. -/
def evenCells (k : ℕ) : CellTile :=
  shift (cellTileOf (evenTile (run k))) ((oddQ (exitWord k)).getD 2 0)

private theorem den_ge (k : ℕ) : 4 ≤ denominator k := by
  dsimp [denominator]
  omega

private theorem odd_tile (k : ℕ) : oddTile (run k) = ladderF (denominator k) :=
  SiteBase.oddTile_rep_three (k + 1) (by omega)

private theorem even_tile (k : ℕ) : evenTile (run k) = stairF (denominator k + 1) := by
  dsimp [run, denominator]
  rw [SiteBase.evenTile_rep_three]
  congr 1

/-- The complete shared-site row of the actual placed copies. -/
theorem shared_site_iff (k : ℕ) (z : Site) :
    (z ∈ shift (oddTile (run k)) ((oddP (exitWord k)).getD 0 0) ∧
      z ∈ shift (evenTile (run k)) ((oddQ (exitWord k)).getD 2 0)) ↔
      z.2 = denominator k + 1 ∧ 2 - denominator k ≤ z.1 ∧ z.1 ≤ 2 := by
  rcases z with ⟨x, y⟩
  rw [mem_shift, mem_shift, (actual_offsets k).1, (actual_offsets k).2, odd_tile, even_tile]
  simpa only [sub_zero, Prod.mk_sub_mk, Prod.fst, Prod.snd] using
    (ThreeExitCoordinates.odd_one_horizontal_left (denominator k) (den_ge k) x y)

private theorem odd_cell_iff (k : ℕ) (x y : ℤ) :
    ((x, y) : Site) ∈ oddCells k ↔ ladderInT (denominator k) x y := by
  have hd := den_ge k
  simp only [oddCells, mem_shift, (actual_offsets k).1, sub_zero]
  rw [odd_tile, cellTileOf_ladderF _ hd, mem_ladderCells _ hd]

private theorem even_cell_iff (k : ℕ) (x y : ℤ) :
    ((x, y) : Site) ∈ evenCells k ↔
      stairInT (denominator k + 1) (x - (1 - denominator k)) (y - (denominator k + 1)) := by
  have hd : 3 ≤ denominator k + 1 := by have := den_ge k; omega
  simp only [evenCells, mem_shift, (actual_offsets k).2, Prod.mk_sub_mk]
  rw [even_tile, cellTileOf_stairF _ hd, mem_stairCells _ hd]

/-- The actual cells on each side of every common edge in the row. -/
theorem adjacent_cells (k : ℕ) (x : ℤ) (hx : 2 - denominator k ≤ x ∧ x ≤ 1) :
    ((x, denominator k) : Site) ∈ oddCells k ∧
    ((x, denominator k + 1) : Site) ∉ oddCells k ∧
    ((x, denominator k + 1) : Site) ∈ evenCells k ∧
    ((x, denominator k) : Site) ∉ evenCells k := by
  have hd := den_ge k
  rw [odd_cell_iff, odd_cell_iff, even_cell_iff, even_cell_iff]
  dsimp [ladderInT, stairInT]
  omega

/-- Every interval edge belongs to both physical cell boundaries in opposite directions. -/
theorem interval_edge (k : ℕ) (x : ℤ) (hx : 2 - denominator k ≤ x ∧ x ≤ 1) :
    (((x + 1, denominator k + 1), (x, denominator k + 1)) : GInt × GInt) ∈
      (oddCells k).boundaryEdges ∧
    (((x, denominator k + 1), (x + 1, denominator k + 1)) : GInt × GInt) ∈
      (evenCells k).boundaryEdges := by
  obtain ⟨ho, hoo, he, heo⟩ := adjacent_cells k x hx
  exact ⟨(top_mem (oddCells k) x (denominator k)).2 ⟨ho, hoo⟩,
    (bottom_mem (evenCells k) x (denominator k + 1)).2 ⟨he, by simpa using heo⟩⟩

/-- One named shared physical edge, including for the smallest run. -/
theorem named_edge (k : ℕ) :
    (((1, denominator k + 1), (0, denominator k + 1)) : GInt × GInt) ∈
      (oddCells k).boundaryEdges ∧
    (((0, denominator k + 1), (1, denominator k + 1)) : GInt × GInt) ∈
      (evenCells k).boundaryEdges := by
  exact interval_edge k 0 (by have hd := den_ge k; omega)

private theorem boundary_step (T : CellTile) (e : GInt × GInt) (he : e ∈ T.boundaryEdges) :
    e.2 = e.1 + gOne ∨ e.2 = e.1 + gI ∨ e.1 = e.2 + gOne ∨ e.1 = e.2 + gI := by
  obtain ⟨c, _, f, hf, _, rfl⟩ := (mem_boundaryEdges_iff T e).1 he
  simp only [cellEdgesWithOther, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> simp [gOne, gI, Prod.ext_iff]

private theorem odd_no_east (k : ℕ) (x : ℤ) (hx : x ≤ 1) :
    (((x, denominator k + 1), (x + 1, denominator k + 1)) : GInt × GInt) ∉
      (oddCells k).boundaryEdges := by
  intro he
  have hc := ((bottom_mem (oddCells k) x (denominator k + 1)).1 he).1
  rw [odd_cell_iff] at hc
  have hd := den_ge k
  dsimp [ladderInT] at hc
  rcases hc with hc | hc | hc
  · rcases hc.2.2 with hne | hge
    · exact hne rfl
    · omega
  · have hy := hc.2
    omega
  · have hx' := hc.1
    omega

/-- Every physical common edge lies in the indicated interval and has the odd boundary's westward orientation. -/
theorem shared_edge_contained (k : ℕ) (e : GInt × GInt)
    (ho : e ∈ (oddCells k).boundaryEdges)
    (he : (e.2, e.1) ∈ (evenCells k).boundaryEdges) :
    ∃ x : ℤ, 2 - denominator k ≤ x ∧ x ≤ 1 ∧
      e = (((x + 1, denominator k + 1), (x, denominator k + 1)) : GInt × GInt) := by
  have hp := AltItem5.mem_of_boundaryEdge (oddTile (run k))
    ((oddP (exitWord k)).getD 0 0) e ho
  have hq := AltItem5.mem_of_boundaryEdge (evenTile (run k))
    ((oddQ (exitWord k)).getD 2 0) (e.2, e.1) he
  have h1 := (shared_site_iff k e.1).1 ⟨hp.1, hq.2⟩
  have h2 := (shared_site_iff k e.2).1 ⟨hp.2, hq.1⟩
  have hs := boundary_step (oddCells k) e ho
  rcases e with ⟨⟨x, y⟩, ⟨x', y'⟩⟩
  change y = denominator k + 1 ∧ 2 - denominator k ≤ x ∧ x ≤ 2 at h1
  change y' = denominator k + 1 ∧ 2 - denominator k ≤ x' ∧ x' ≤ 2 at h2
  obtain ⟨hy, hxlo, hxhi⟩ := h1
  obtain ⟨hy', hxlo', hxhi'⟩ := h2
  subst y
  subst y'
  simp only [Prod.mk_add_mk, Prod.mk.injEq, gOne, gI] at hs
  rcases hs with hs | hs | hs | hs
  · have hstep : x' = x + 1 := by omega
    subst x'
    exact (odd_no_east k x (by omega) ho).elim
  · omega
  · have hstep : x = x' + 1 := by omega
    subst x
    exact ⟨x', hxlo', by omega, rfl⟩
  · omega

/-- Exact common-edge set, oriented as the odd parent's boundary. -/
theorem shared_edge_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ (oddCells k).boundaryEdges ∧ (e.2, e.1) ∈ (evenCells k).boundaryEdges ↔
      ∃ x : ℤ, 2 - denominator k ≤ x ∧ x ≤ 1 ∧
        e = (((x + 1, denominator k + 1), (x, denominator k + 1)) : GInt × GInt) := by
  constructor
  · rintro ⟨ho, he⟩
    exact shared_edge_contained k e ho he
  · rintro ⟨x, hx, hx', rfl⟩
    exact interval_edge k x ⟨hx, hx'⟩

end FLatticePaper.Tiles.ThreeOnePhysicalJ1
