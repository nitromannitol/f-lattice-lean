import FLatticePaper.Tiles.ThreeTwoEven
import FLatticePaper.Tiles.BaseCellIdentities
import FLatticePaper.Tiles.AltItem5

/-! # Physical horizontal contact at the second three-run exit

The even child uses odd-parent copy 2 and even-parent copy 0. The shared
site row has height `den k`; this file calculates its physical cell-boundary
edges and their orientations directly from the ladder and stair cell sets.
-/

namespace FLatticePaper.Tiles.ThreeTwoPhysicalJ1

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeTwoEven
open BaseCellIdentities

/-- The placed odd parent's cell tile, using even-child index 2. -/
def oddCells (k : ℕ) : CellTile :=
  shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 2 0)

/-- The placed even parent's cell tile, using even-child index 0. -/
def evenCells (k : ℕ) : CellTile :=
  shift (cellTileOf (evenTile (evenRun k))) ((evenQ (exitWord k)).getD 0 0)

private theorem den_ge (k : ℕ) : 4 ≤ den k := by
  dsimp [den, halfDen]
  omega

private theorem odd_tile (k : ℕ) : oddTile (oddRun k) = ladderF (den k) := by
  rw [oddRun, SiteBase.oddTile_rep_three (k + 1) (by omega)]
  congr 1

private theorem even_tile (k : ℕ) : evenTile (evenRun k) = stairF (den k - 1) := by
  rw [evenRun, SiteBase.evenTile_rep_three]
  congr 1
  simp [den, halfDen]
  ring

private theorem odd_cell_iff (k : ℕ) (x y : ℤ) :
    ((x, y) : Site) ∈ oddCells k ↔
      ladderInT (den k) (x - (2 - den k)) (y - den k) := by
  have hd := den_ge k
  simp only [oddCells, mem_shift, ThreeTwoEven.p2, Prod.mk_sub_mk]
  rw [odd_tile, cellTileOf_ladderF _ hd, mem_ladderCells _ hd]

private theorem even_cell_iff (k : ℕ) (x y : ℤ) :
    ((x, y) : Site) ∈ evenCells k ↔ stairInT (den k - 1) x y := by
  have hd : 3 ≤ den k - 1 := by have := den_ge k; omega
  simp only [evenCells, mem_shift, ThreeTwoEven.q0, sub_zero]
  rw [even_tile, cellTileOf_stairF _ hd, mem_stairCells _ hd]

/-- The actual inside and outside cells on the two sides of every contact edge. -/
theorem adjacent_cells (k : ℕ) (x : ℤ) (hx : 3 - den k ≤ x ∧ x ≤ 0) :
    ((x, den k) : Site) ∈ oddCells k ∧
    ((x, den k - 1) : Site) ∉ oddCells k ∧
    ((x, den k - 1) : Site) ∈ evenCells k ∧
    ((x, den k) : Site) ∉ evenCells k := by
  have hd := den_ge k
  rw [odd_cell_iff, odd_cell_iff, even_cell_iff, even_cell_iff]
  dsimp [ladderInT, stairInT]
  omega

private theorem odd_no_below (k : ℕ) (x : ℤ) :
    ((x, den k - 1) : Site) ∉ oddCells k := by
  intro hc
  rw [odd_cell_iff] at hc
  dsimp [ladderInT] at hc
  rcases hc with hc | hc | hc
  · have hnonneg := hc.1.2.2.1
    omega
  · have hzero := hc.2
    omega
  · have hd := den_ge k
    have heq := hc.2
    omega

/-- Every edge in the indicated interval is physically shared with opposite orientations. -/
theorem interval_edge (k : ℕ) (x : ℤ) (hx : 3 - den k ≤ x ∧ x ≤ 0) :
    (((x, den k), (x + 1, den k)) : GInt × GInt) ∈ (oddCells k).boundaryEdges ∧
    (((x + 1, den k), (x, den k)) : GInt × GInt) ∈ (evenCells k).boundaryEdges := by
  obtain ⟨ho, hoo, he, heo⟩ := adjacent_cells k x hx
  constructor
  · exact (bottom_mem (oddCells k) x (den k)).2 ⟨ho, hoo⟩
  · have h := (top_mem (evenCells k) x (den k - 1)).2
      ⟨he, by simpa using heo⟩
    simpa using h

/-- One literal physical edge, including when `k = 0`. -/
theorem named_edge (k : ℕ) :
    (((0, den k), (1, den k)) : GInt × GInt) ∈ (oddCells k).boundaryEdges ∧
    (((1, den k), (0, den k)) : GInt × GInt) ∈ (evenCells k).boundaryEdges := by
  apply interval_edge
  have := den_ge k
  omega

private theorem boundary_step (T : CellTile) (e : GInt × GInt) (he : e ∈ T.boundaryEdges) :
    e.2 = e.1 + gOne ∨ e.2 = e.1 + gI ∨ e.1 = e.2 + gOne ∨ e.1 = e.2 + gI := by
  obtain ⟨c, _, f, hf, _, rfl⟩ := (mem_boundaryEdges_iff T e).1 he
  simp only [cellEdgesWithOther, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> simp [gOne, gI, Prod.ext_iff]

private theorem odd_no_west (k : ℕ) (x : ℤ) :
    (((x + 1, den k), (x, den k)) : GInt × GInt) ∉ (oddCells k).boundaryEdges := by
  intro he
  have hw := (top_mem (oddCells k) x (den k - 1)).1 (by simpa using he)
  exact odd_no_below k x hw.1

/-- Any physical common directed edge has the stated eastward form and lies in the whole interval. -/
theorem shared_edge_contained (k : ℕ) (e : GInt × GInt)
    (ho : e ∈ (oddCells k).boundaryEdges)
    (he : (e.2, e.1) ∈ (evenCells k).boundaryEdges) :
    ∃ x : ℤ, 3 - den k ≤ x ∧ x ≤ 0 ∧
      e = (((x, den k), (x + 1, den k)) : GInt × GInt) := by
  have hp := AltItem5.mem_of_boundaryEdge (oddTile (oddRun k))
    ((evenP (exitWord k)).getD 2 0) e ho
  have hq := AltItem5.mem_of_boundaryEdge (evenTile (evenRun k))
    ((evenQ (exitWord k)).getD 0 0) (e.2, e.1) he
  have h1 := (ThreeTwoEven.p2_overlap k e.1).1 ⟨hp.1, hq.2⟩
  have h2 := (ThreeTwoEven.p2_overlap k e.2).1 ⟨hp.2, hq.1⟩
  have hs := boundary_step (oddCells k) e ho
  rcases e with ⟨⟨x, y⟩, ⟨x', y'⟩⟩
  change y = den k ∧ 3 - den k ≤ x ∧ x ≤ 1 at h1
  change y' = den k ∧ 3 - den k ≤ x' ∧ x' ≤ 1 at h2
  obtain ⟨hy, hxlo, hxhi⟩ := h1
  obtain ⟨hy', hxlo', hxhi'⟩ := h2
  subst y
  subst y'
  simp only [Prod.mk_add_mk, Prod.mk.injEq, gOne, gI] at hs
  rcases hs with hs | hs | hs | hs
  · have hstep : x' = x + 1 := by omega
    subst x'
    exact ⟨x, hxlo, by omega, rfl⟩
  · omega
  · have hstep : x = x' + 1 := by omega
    subst x
    exact (odd_no_west k x' ho).elim
  · omega

/-- Exact physical common-edge set, oriented as the odd parent's boundary. -/
theorem shared_edge_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ (oddCells k).boundaryEdges ∧ (e.2, e.1) ∈ (evenCells k).boundaryEdges ↔
      ∃ x : ℤ, 3 - den k ≤ x ∧ x ≤ 0 ∧
        e = (((x, den k), (x + 1, den k)) : GInt × GInt) := by
  constructor
  · rintro ⟨ho, he⟩
    exact shared_edge_contained k e ho he
  · rintro ⟨x, hx, hx', rfl⟩
    exact interval_edge k x ⟨hx, hx'⟩

end FLatticePaper.Tiles.ThreeTwoPhysicalJ1
