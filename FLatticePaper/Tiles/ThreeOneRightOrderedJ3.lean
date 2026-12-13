import FLatticePaper.Tiles.ThreeOneVerticalReflectedJ0
import FLatticePaper.Tiles.ThreeOneOddGeometry
import FLatticePaper.Tiles.ThreeOneStackedBlock
import FLatticePaper.Tiles.BaseCaseTiling

/-! The actual first-exit odd-child P[0]/Q[3] horizontal physical contact. -/

namespace FLatticePaper.Tiles.ThreeOneRightOrderedJ3

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeOneHorizontal
open BaseCellIdentities StandardBoundary StackedPaths BoundaryWalks ThreeOneStackedBlock

/-- The literal P[0] and Q[3] offsets of the actual odd child. -/
theorem actual_offsets (k : ℕ) :
    (oddP (exitWord k)).getD 0 0 = 0 ∧
    (oddQ (exitWord k)).getD 3 0 = (2, denominator k + 2) :=
  ⟨(ThreeOneVerticalPhysicalJ0.actual_offsets k).1,
    (ThreeOneVerticalReflectedJ0.reflected_placements k).2.1⟩

/-- The actual odd-parent P[0] and even-parent Q[3] cell tiles. -/
def oddCells (k : ℕ) : CellTile :=
  shift (cellTileOf (oddTile (run k))) ((oddP (exitWord k)).getD 0 0)

def evenCells (k : ℕ) : CellTile :=
  shift (cellTileOf (evenTile (run k))) ((oddQ (exitWord k)).getD 3 0)

private theorem den_ge (k : ℕ) : 4 ≤ denominator k := by
  dsimp [denominator]
  omega

private theorem odd_tile (k : ℕ) : oddTile (run k) = ladderF (denominator k) :=
  SiteBase.oddTile_rep_three (k + 1) (by omega)

private theorem even_tile (k : ℕ) : evenTile (run k) = stairF (denominator k + 1) := by
  dsimp [run, denominator]
  rw [SiteBase.evenTile_rep_three]
  congr 1

private theorem odd_cell_iff (k : ℕ) (x y : ℤ) :
    ((x, y) : Site) ∈ oddCells k ↔ ladderInT (denominator k) x y := by
  have hd := den_ge k
  simp only [oddCells, mem_shift, (actual_offsets k).1, sub_zero]
  rw [odd_tile, cellTileOf_ladderF _ hd, mem_ladderCells _ hd]

private theorem even_cell_iff (k : ℕ) (x y : ℤ) :
    ((x, y) : Site) ∈ evenCells k ↔
      stairInT (denominator k + 1) (x - 2) (y - (denominator k + 2)) := by
  have hd : 3 ≤ denominator k + 1 := by have := den_ge k; omega
  simp only [evenCells, mem_shift, (actual_offsets k).2, Prod.mk_sub_mk]
  rw [even_tile, cellTileOf_stairF _ hd, mem_stairCells _ hd]

/-- The actual common sites in the printed P[0]/Q[3] placement. -/
theorem shared_site_iff (k : ℕ) (z : Site) :
    (z ∈ shift (oddTile (run k)) ((oddP (exitWord k)).getD 0 0) ∧
      z ∈ shift (evenTile (run k)) ((oddQ (exitWord k)).getD 3 0)) ↔
    z.2 = denominator k + 2 ∧ 3 ≤ z.1 ∧ z.1 ≤ denominator k + 2 := by
  rcases z with ⟨x, y⟩
  rw [mem_shift, mem_shift, (actual_offsets k).1, (actual_offsets k).2, odd_tile, even_tile]
  simpa only [sub_zero, Prod.mk_sub_mk, Prod.fst, Prod.snd] using
    (ThreeExitCoordinates.odd_one_horizontal_right (denominator k) (den_ge k) x y)

/-- The actual full-site copies satisfy the checked horizontal paired-grade statement. -/
theorem paired_sites (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (run k)) ((oddP (exitWord k)).getD 0 0))
    (hq : z ∈ shift (evenTile (run k)) ((oddQ (exitWord k)).getD 3 0)) :
    PairedGradeStrips.Paired (run k) (run k)
      (z - (oddP (exitWord k)).getD 0 0) (z - (oddQ (exitWord k)).getD 3 0) := by
  have hp' : z ∈ oddTile (run k) := by
    have h := mem_shift.mp hp
    simpa only [(actual_offsets k).1, sub_zero] using h
  have hq' : z - (2, denominator k + 2) ∈ evenTile (run k) := by
    have h := mem_shift.mp hq
    simpa only [(actual_offsets k).2] using h
  have h := ThreeOneOddGeometry.horizontal_right_paired k z hp' hq'
  simpa only [(actual_offsets k).1, (actual_offsets k).2, sub_zero] using h

/-- The adjacent cells on both sides of each common edge. -/
theorem adjacent_cells (k : ℕ) (x : ℤ) (hx : 3 ≤ x ∧ x ≤ denominator k + 1) :
    ((x, denominator k + 1) : Site) ∈ oddCells k ∧
    ((x, denominator k + 2) : Site) ∉ oddCells k ∧
    ((x, denominator k + 2) : Site) ∈ evenCells k ∧
    ((x, denominator k + 1) : Site) ∉ evenCells k := by
  have hd := den_ge k
  rw [odd_cell_iff, odd_cell_iff, even_cell_iff, even_cell_iff]
  dsimp [ladderInT, stairInT]
  omega

/-- Every edge of the interval lies on the two physical boundaries in opposite orientations. -/
theorem interval_edge (k : ℕ) (x : ℤ) (hx : 3 ≤ x ∧ x ≤ denominator k + 1) :
    (((x + 1, denominator k + 2), (x, denominator k + 2)) : GInt × GInt) ∈
      (oddCells k).boundaryEdges ∧
    (((x, denominator k + 2), (x + 1, denominator k + 2)) : GInt × GInt) ∈
      (evenCells k).boundaryEdges := by
  obtain ⟨ho, hoo, he, heo⟩ := adjacent_cells k x hx
  have h1 : denominator k + 1 + 1 = denominator k + 2 := by omega
  have h2 : denominator k + 2 - 1 = denominator k + 1 := by omega
  have hodd := (top_mem (oddCells k) x (denominator k + 1)).2
    (by simpa only [h1] using And.intro ho hoo)
  have heven := (bottom_mem (evenCells k) x (denominator k + 2)).2
    (by simpa only [h2] using And.intro he heo)
  simpa only [h1] using And.intro hodd heven

private theorem boundary_step (T : CellTile) (e : GInt × GInt) (he : e ∈ T.boundaryEdges) :
    e.2 = e.1 + gOne ∨ e.2 = e.1 + gI ∨ e.1 = e.2 + gOne ∨ e.1 = e.2 + gI := by
  obtain ⟨c, _, f, hf, _, rfl⟩ := (mem_boundaryEdges_iff T e).1 he
  simp only [cellEdgesWithOther, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> simp [gOne, gI, Prod.ext_iff]

private theorem odd_no_east (k : ℕ) (x : ℤ) :
    (((x, denominator k + 2), (x + 1, denominator k + 2)) : GInt × GInt) ∉
      (oddCells k).boundaryEdges := by
  intro he
  have hc := ((bottom_mem (oddCells k) x (denominator k + 2)).1 he).1
  rw [odd_cell_iff] at hc
  have hd := den_ge k
  dsimp [ladderInT] at hc
  omega

/-- The complete directed physical common-edge set in the odd orientation. -/
theorem shared_edge_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ (oddCells k).boundaryEdges ∧ (e.2, e.1) ∈ (evenCells k).boundaryEdges ↔
      ∃ x : ℤ, 3 ≤ x ∧ x ≤ denominator k + 1 ∧
        e = (((x + 1, denominator k + 2), (x, denominator k + 2)) : GInt × GInt) := by
  constructor
  · rintro ⟨ho, he⟩
    have hp := AltItem5.mem_of_boundaryEdge (oddTile (run k)) ((oddP (exitWord k)).getD 0 0) e ho
    have hq := AltItem5.mem_of_boundaryEdge (evenTile (run k)) ((oddQ (exitWord k)).getD 3 0) (e.2, e.1) he
    have h1 := (shared_site_iff k e.1).1 ⟨hp.1, hq.2⟩
    have h2 := (shared_site_iff k e.2).1 ⟨hp.2, hq.1⟩
    have hs := boundary_step (oddCells k) e ho
    rcases e with ⟨⟨x, y⟩, ⟨x', y'⟩⟩
    change y = denominator k + 2 ∧ 3 ≤ x ∧ x ≤ denominator k + 2 at h1
    change y' = denominator k + 2 ∧ 3 ≤ x' ∧ x' ≤ denominator k + 2 at h2
    obtain ⟨hy, hxlo, hxhi⟩ := h1
    obtain ⟨hy', hxlo', hxhi'⟩ := h2
    subst y
    subst y'
    simp only [Prod.mk_add_mk, Prod.mk.injEq, gOne, gI] at hs
    rcases hs with hs | hs | hs | hs
    · have hstep : x' = x + 1 := by omega
      subst x'
      exact (odd_no_east k x ho).elim
    · omega
    · have hstep : x = x' + 1 := by omega
      subst x
      exact ⟨x', hxlo', by omega, rfl⟩
    · omega
  · rintro ⟨x, hx, hx', rfl⟩
    exact interval_edge k x ⟨hx, hx'⟩

/-- The common unit word has the actual interval's length `d−1`. -/
def commonBlock (k : ℕ) : F2Word := List.replicate (2 * (k + 1) + 1) Unit4.one

/-- The eastward list, ordered along the even bottom and forward-read odd top. -/
def physicalBlock (k : ℕ) : List (GInt × GInt) :=
  edgesFrom (3, denominator k + 2) (commonBlock k)

/-- The common block has the literal physical edge interval. -/
theorem block_interval (k : ℕ) (e : GInt × GInt) :
    e ∈ physicalBlock k ↔ ∃ x : ℤ, 3 ≤ x ∧ x ≤ denominator k + 1 ∧
      e = (((x, denominator k + 2), (x + 1, denominator k + 2)) : GInt × GInt) := by
  rw [physicalBlock, commonBlock, mem_edgesFrom_one]
  have hlen : ((2 * (k + 1) + 1 : ℕ) : ℤ) = denominator k - 1 := by
    simp [denominator, Nat.cast_add, Nat.cast_mul]
    ring
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj' : (j : ℤ) < (2 * (k + 1) + 1 : ℕ) := by exact_mod_cast hj
    refine ⟨3 + (j : ℤ), by omega, by omega, rfl⟩
  · rintro ⟨x, hx, hx', rfl⟩
    let j : ℕ := (x - 3).toNat
    have hjcast : (j : ℤ) = x - 3 := by
      dsimp [j]
      exact Int.toNat_of_nonneg (by omega)
    refine ⟨j, by omega, ?_⟩
    have hxj : 3 + (j : ℤ) = x := by omega
    simp only [hxj]

/-- Exact physical membership of the eastward list with the odd edge reversed. -/
theorem block_physical_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ physicalBlock k ↔
      (e.2, e.1) ∈ (oddCells k).boundaryEdges ∧ e ∈ (evenCells k).boundaryEdges := by
  constructor
  · intro hm
    obtain ⟨x, hx, hx', rfl⟩ := (block_interval k e).1 hm
    exact interval_edge k x ⟨hx, hx'⟩
  · rintro ⟨ho, he⟩
    have hw := (shared_edge_iff k (e.2, e.1)).1 ⟨ho, by simpa only [Prod.mk.eta] using he⟩
    obtain ⟨x, hx, hx', heq⟩ := hw
    apply (block_interval k e).2
    rcases e with ⟨a, b⟩
    simp only [Prod.mk.injEq] at heq
    exact ⟨x, hx, hx', Prod.ext heq.2 heq.1⟩

/-- Exact odd/even parent path words containing the common right interval. -/
theorem parent_path_blocks (k : ℕ) :
    Bp (qWord k) = [Unit4.one] ++ commonBlock k ++ [Unit4.one] ∧
    Dp (pWord k) = (List.replicate (2 * (k + 2) + 1) Unit4.one ++ [Unit4.i]) ++ commonBlock k := by
  constructor
  · rw [(q_and_v_steps k).1]
    have hn : 2 * (k + 2) + 1 = 1 + (2 * (k + 1) + 1) + 1 := by omega
    rw [hn, List.replicate_add, List.replicate_add]
    simp [commonBlock]
  · rw [p_reverse_join, (q_and_v_steps k).2.1, (q_and_v_steps k).2.2]
    simp [commonBlock, List.append_assoc]

/-- Both actual parent paths start the common horizontal block at `(3,d+2)`. -/
theorem block_starts (k : ℕ) :
    (oddQ (exitWord k)).getD 3 0 + F2Word.sum [Unit4.one] = (3, denominator k + 2) ∧
    (oddP (exitWord k)).getD 0 0 + F2Word.sum (oddRight (run k)) +
      F2Word.sum (List.replicate (2 * (k + 2) + 1) Unit4.one ++ [Unit4.i]) =
        (3, denominator k + 2) := by
  have hr := ThreeOneOrderedJ1.top_start k
  have hf : fracOdd (run k) = ⟨1, denominator k⟩ := BaseTileProps.cur_odd_three (k + 1)
  rw [hf] at hr
  rw [(actual_offsets k).1, (actual_offsets k).2, zero_add, hr,
    F2Word_sum_append, sum_rep_one]
  constructor <;> ext <;> simp [F2Word.sum, Unit4.vec, texV2, gOne, denominator] <;> ring

/-- The same directed list embeds in both actual canonical parent side paths. -/
theorem canonical_side_sublists (k : ℕ) :
    (physicalBlock k).Sublist
      (edgesFrom ((oddQ (exitWord k)).getD 3 0) (evenBottom (run k))) ∧
    (physicalBlock k).Sublist
      (edgesFrom ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddRight (run k)))
        ((oddBottom (run k)).reverse)) := by
  have hq : evenBottom (run k) = Bp (qWord k) := by
    have h : evenBottom (run k) = gH (hWordOf (run k) true) := RegisterLink.evenBottom_eq_gH (run k)
    rw [h, (register_words k).2]
    rfl
  have hp : (oddBottom (run k)).reverse = Dp (pWord k) := by
    have h : oddBottom (run k) = gH (hWordOf (run k) false) := RegisterLink.oddBottom_eq_gH (run k)
    rw [h, (register_words k).1]
    rfl
  constructor
  · rw [hq, (parent_path_blocks k).1]
    have hw : [Unit4.one] ++ commonBlock k ++ [Unit4.one] =
        [Unit4.one] ++ (commonBlock k ++ [Unit4.one]) := by simp
    rw [hw, edgesFrom_append]
    have htail : (physicalBlock k).Sublist
        (edgesFrom ((oddQ (exitWord k)).getD 3 0 + F2Word.sum [Unit4.one])
          (commonBlock k ++ [Unit4.one])) := by
      rw [(block_starts k).1, edgesFrom_append]
      exact List.sublist_append_left _ _
    exact htail.trans (List.sublist_append_right _ _)
  · rw [hp, (parent_path_blocks k).2, edgesFrom_append, (block_starts k).2]
    exact List.sublist_append_right _ _

/-- Exact complete physical membership with the two ordered canonical side embeddings. -/
theorem ordered_physical_interface (k : ℕ) :
    (physicalBlock k).Sublist (edgesFrom ((oddQ (exitWord k)).getD 3 0) (evenBottom (run k))) ∧
    (physicalBlock k).Sublist
      (edgesFrom ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddRight (run k))) ((oddBottom (run k)).reverse)) ∧
    ∀ e : GInt × GInt, e ∈ physicalBlock k ↔
      (e.2, e.1) ∈ (oddCells k).boundaryEdges ∧ e ∈ (evenCells k).boundaryEdges := by
  exact ⟨(canonical_side_sublists k).1, (canonical_side_sublists k).2, block_physical_iff k⟩

/-- The smallest actual interval contains exactly these three eastward edges. -/
theorem zero_case :
    (oddP (exitWord 0)).getD 0 0 = 0 ∧ (oddQ (exitWord 0)).getD 3 0 = (2, 6) ∧
    physicalBlock 0 = [(((3, 6), (4, 6)) : GInt × GInt), ((4, 6), (5, 6)), ((5, 6), (6, 6))] := by
  refine ⟨(actual_offsets 0).1, ?_, ?_⟩
  · simpa [denominator] using (actual_offsets 0).2
  · norm_num [physicalBlock, commonBlock, denominator, List.replicate, edgesFrom, Unit4.vec]

end FLatticePaper.Tiles.ThreeOneRightOrderedJ3
