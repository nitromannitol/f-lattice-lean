import FLatticePaper.Tiles.ThreeOnePhysicalJ1
import FLatticePaper.Tiles.ThreeOneVerticalSides
import FLatticePaper.Tiles.ThreeOneOddDispatch
import FLatticePaper.Tiles.ThreeOneOrderedJ1

/-! Exact physical boundary edges of the first odd-child vertical P[0]/Q[0] pair. -/

namespace FLatticePaper.Tiles.ThreeOneVerticalPhysicalJ0

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeOneHorizontal
open MixedCompatEdges MixedCompatGeneral
open BaseCellIdentities StandardBoundary StackedPaths BoundaryWalks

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

/-- The exact odd-child P[0]/Q[0] placements from the dispatch chart. -/
theorem actual_offsets (k : ℕ) :
    (oddP (exitWord k)).getD 0 0 = 0 ∧
    (oddQ (exitWord k)).getD 0 0 = (2 * denominator k, 2) := by
  constructor
  · exact (ThreeOnePhysicalJ1.actual_offsets k).1
  · simp [oddQ, qOffsetsOdd, phase_exit, parent_odd, parent_even, texV1Odd, texV1Even, texV2]

/-- The actual odd P[0] and even Q[0] placed cell copies. -/
def oddCells (k : ℕ) : CellTile :=
  shift (cellTileOf (oddTile (run k))) ((oddP (exitWord k)).getD 0 0)

def evenCells (k : ℕ) : CellTile :=
  shift (cellTileOf (evenTile (run k))) ((oddQ (exitWord k)).getD 0 0)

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
      stairInT (denominator k + 1) (x - 2 * denominator k) (y - 2) := by
  have hd : 3 ≤ denominator k + 1 := by have := den_ge k; omega
  simp only [evenCells, mem_shift, (actual_offsets k).2, Prod.mk_sub_mk]
  rw [even_tile, cellTileOf_stairF _ hd, mem_stairCells _ hd]

/-- Both actual copies occupy the printed vertical-contact sites. -/
theorem shared_site_iff (k : ℕ) (z : Site) :
    (z ∈ shift (oddTile (run k)) ((oddP (exitWord k)).getD 0 0) ∧
      z ∈ shift (evenTile (run k)) ((oddQ (exitWord k)).getD 0 0)) ↔
    z = (2 * denominator k, 2) ∨
      (denominator k + 1 ≤ z.1 ∧ z.1 ≤ 2 * denominator k ∧ z.1 + z.2 = 2 * denominator k + 3) ∨
      z = (denominator k + 2, denominator k + 2) := by
  rw [mem_shift, mem_shift, (actual_offsets k).1, (actual_offsets k).2, odd_tile, even_tile]
  simpa only [sub_zero, mem_shift] using
    ThreeOneVerticalGeometry.contact (denominator k) (den_ge k) z

/-- The actual common sites lie in the printed opposite vertical grade strips. -/
theorem grade_sides (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (run k)) ((oddP (exitWord k)).getD 0 0))
    (hq : z ∈ shift (evenTile (run k)) ((oddQ (exitWord k)).getD 0 0)) :
    OS (run k) .vPlus (z - (oddP (exitWord k)).getD 0 0) ∧
      ES (run k) .vMinus (z - (oddQ (exitWord k)).getD 0 0) := by
  have hp' : z ∈ oddTile (run k) := by
    have h := mem_shift.mp hp
    simpa only [(actual_offsets k).1, sub_zero] using h
  have hq' : z - (4 * ((k : ℤ) + 2), 2) ∈ evenTile (run k) := by
    have h := mem_shift.mp hq
    rw [(actual_offsets k).2] at h
    have hd : 2 * denominator k = 4 * ((k : ℤ) + 2) := by simp [denominator]; ring
    simpa only [hd] using h
  have h := ThreeOneVerticalSides.positive_vertical_sides k z hp' hq'
  have hd : 2 * denominator k = 4 * ((k : ℤ) + 2) := by simp [denominator]; ring
  rw [(actual_offsets k).1, (actual_offsets k).2, sub_zero, hd]
  exact h

/-- The three directed odd-boundary edges. -/
def edgeA (k : ℕ) : GInt × GInt :=
  ((2 * denominator k, 2), (2 * denominator k, 3))

def edgeB (k : ℕ) : GInt × GInt :=
  ((denominator k + 2, denominator k + 1), (denominator k + 2, denominator k + 2))

def edgeC (k : ℕ) : GInt × GInt :=
  ((denominator k + 2, denominator k + 2), (denominator k + 1, denominator k + 2))

/-- The named finite physical candidate, retaining the gap between components. -/
def physicalList (k : ℕ) : List (GInt × GInt) := [edgeA k, edgeB k, edgeC k]

/-- Literal adjacency at the isolated shared edge. -/
theorem edgeA_adjacent (k : ℕ) :
    ((2 * denominator k - 1, 2) : Site) ∈ oddCells k ∧
    ((2 * denominator k, 2) : Site) ∉ oddCells k ∧
    ((2 * denominator k, 2) : Site) ∈ evenCells k ∧
    ((2 * denominator k - 1, 2) : Site) ∉ evenCells k := by
  have hd := den_ge k
  rw [odd_cell_iff, odd_cell_iff, even_cell_iff, even_cell_iff]
  dsimp [ladderInT, stairInT]
  omega

/-- Literal adjacency for the two edges of the upper component. -/
theorem upper_adjacent (k : ℕ) :
    ((denominator k + 1, denominator k + 1) : Site) ∈ oddCells k ∧
    ((denominator k + 2, denominator k + 1) : Site) ∉ oddCells k ∧
    ((denominator k + 2, denominator k + 1) : Site) ∈ evenCells k ∧
    ((denominator k + 1, denominator k + 1) : Site) ∉ evenCells k ∧
    ((denominator k + 1, denominator k + 2) : Site) ∉ oddCells k ∧
    ((denominator k + 1, denominator k + 2) : Site) ∈ evenCells k := by
  have hd := den_ge k
  rw [odd_cell_iff, odd_cell_iff, even_cell_iff, even_cell_iff, odd_cell_iff, even_cell_iff]
  dsimp [ladderInT, stairInT]
  omega

/-- Every listed edge is on the odd boundary and reverses onto the even boundary. -/
theorem listed_edges_physical (k : ℕ) (e : GInt × GInt) (he : e ∈ physicalList k) :
    e ∈ (oddCells k).boundaryEdges ∧ (e.2, e.1) ∈ (evenCells k).boundaryEdges := by
  have ha := edgeA_adjacent k
  have hb := upper_adjacent k
  simp only [physicalList, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨(north_mem (oddCells k) (2 * denominator k) 2).2 ⟨ha.1, ha.2.1⟩,
      (south_mem (evenCells k) (2 * denominator k) 2).2 ⟨ha.2.2.1, ha.2.2.2⟩⟩
  · have h1 : denominator k + 2 - 1 = denominator k + 1 := by omega
    have h2 : denominator k + 1 + 1 = denominator k + 2 := by omega
    have ho := (north_mem (oddCells k) (denominator k + 2) (denominator k + 1)).2
      (by simpa only [h1] using And.intro hb.1 hb.2.1)
    have he := (south_mem (evenCells k) (denominator k + 2) (denominator k + 1)).2
      (by simpa only [h1] using And.intro hb.2.2.1 hb.2.2.2.1)
    simpa only [edgeB, h2, Prod.fst, Prod.snd] using And.intro ho he
  · have h1 : denominator k + 2 - 1 = denominator k + 1 := by omega
    have h2 : denominator k + 1 + 1 = denominator k + 2 := by omega
    have ho := (top_mem (oddCells k) (denominator k + 1) (denominator k + 1)).2
      (by simpa only [h2] using And.intro hb.1 hb.2.2.2.2.1)
    have he := (bottom_mem (evenCells k) (denominator k + 1) (denominator k + 2)).2
      (by simpa only [h1] using And.intro hb.2.2.2.2.2 hb.2.2.2.1)
    simpa only [edgeC, h2, Prod.fst, Prod.snd] using And.intro ho he

private theorem boundary_step (T : CellTile) (e : GInt × GInt) (he : e ∈ T.boundaryEdges) :
    e.2 = e.1 + gOne ∨ e.2 = e.1 + gI ∨ e.1 = e.2 + gOne ∨ e.1 = e.2 + gI := by
  obtain ⟨c, _, f, hf, _, rfl⟩ := (mem_boundaryEdges_iff T e).1 he
  simp only [cellEdgesWithOther, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> simp [gOne, gI, Prod.ext_iff]

/-- Every common edge has the endpoints of one of the three named edges. -/
theorem shared_edge_endpoints (k : ℕ) (e : GInt × GInt)
    (ho : e ∈ (oddCells k).boundaryEdges)
    (he : (e.2, e.1) ∈ (evenCells k).boundaryEdges) :
    e = edgeA k ∨ e = edgeB k ∨ e = edgeC k ∨
      e = ((edgeA k).2, (edgeA k).1) ∨ e = ((edgeB k).2, (edgeB k).1) ∨
      e = ((edgeC k).2, (edgeC k).1) := by
  have hp := AltItem5.mem_of_boundaryEdge (oddTile (run k)) ((oddP (exitWord k)).getD 0 0) e ho
  have hq := AltItem5.mem_of_boundaryEdge (evenTile (run k)) ((oddQ (exitWord k)).getD 0 0) (e.2, e.1) he
  have h1 := (shared_site_iff k e.1).1 ⟨hp.1, hq.2⟩
  have h2 := (shared_site_iff k e.2).1 ⟨hp.2, hq.1⟩
  have hs := boundary_step (oddCells k) e ho
  have hd := den_ge k
  rcases e with ⟨⟨x, y⟩, ⟨x', y'⟩⟩
  simp only [Prod.mk.injEq] at h1 h2
  simp only [Prod.mk_add_mk, Prod.mk.injEq, gOne, gI] at hs
  simp only [edgeA, edgeB, edgeC, Prod.mk.injEq]
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
    rcases hs with hs | hs | hs | hs <;> omega

private theorem not_reverse_A (k : ℕ) :
    ((edgeA k).2, (edgeA k).1) ∉ (oddCells k).boundaryEdges := by
  intro h
  have hc := ((south_mem (oddCells k) (2 * denominator k) 2).1 (by simpa [edgeA] using h)).1
  exact (edgeA_adjacent k).2.1 hc

private theorem not_reverse_B (k : ℕ) :
    ((edgeB k).2, (edgeB k).1) ∉ (oddCells k).boundaryEdges := by
  intro h
  have h2 : denominator k + 1 + 1 = denominator k + 2 := by omega
  have hc := ((south_mem (oddCells k) (denominator k + 2) (denominator k + 1)).1
    (by simpa only [edgeB, h2, Prod.fst, Prod.snd] using h)).1
  exact (upper_adjacent k).2.1 hc

private theorem not_reverse_C (k : ℕ) :
    ((edgeC k).2, (edgeC k).1) ∉ (oddCells k).boundaryEdges := by
  intro h
  have h2 : denominator k + 1 + 1 = denominator k + 2 := by omega
  have hc := ((bottom_mem (oddCells k) (denominator k + 1) (denominator k + 2)).1
    (by simpa only [edgeC, h2, Prod.fst, Prod.snd] using h)).1
  exact (upper_adjacent k).2.2.2.2.1 hc

/-- Exact membership in the three-edge physical list, on the odd boundary orientation. -/
theorem physical_list_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ physicalList k ↔ e ∈ (oddCells k).boundaryEdges ∧
      (e.2, e.1) ∈ (evenCells k).boundaryEdges := by
  constructor
  · exact listed_edges_physical k e
  · rintro ⟨ho, he⟩
    rcases shared_edge_endpoints k e ho he with h | h | h | h | h | h
    · simp [physicalList, h]
    · simp [physicalList, h]
    · simp [physicalList, h]
    · exact (not_reverse_A k (h ▸ ho)).elim
    · exact (not_reverse_B k (h ▸ ho)).elim
    · exact (not_reverse_C k (h ▸ ho)).elim

/-- The actual odd parent's complete canonical boundary edge walk. -/
def oddBoundary (k : ℕ) : List (GInt × GInt) :=
  edgesFrom ((oddP (exitWord k)).getD 0 0) (boundaryWordOf (oddBottom (run k)) (oddRight (run k)))

/-- Shared edges selected in the actual odd boundary traversal order. -/
def orderedPhysical (k : ℕ) : List (GInt × GInt) :=
  (oddBoundary k).filter (fun e => decide ((e.2, e.1) ∈ (evenCells k).boundaryEdges))

/-- Exact agreement between the canonical odd walk and its placed physical boundary. -/
theorem odd_boundary_member (k : ℕ) (e : GInt × GInt) :
    e ∈ oddBoundary k ↔ e ∈ (oddCells k).boundaryEdges := by
  have h := (isBoundaryWordAt_iff _ _ _).1 ((StandardAll.standardBoundaryWord_all (run k)).1)
  have ht := isBoundaryFrom_translate _ _ ((oddP (exitWord k)).getD 0 0) _ h.2
  change IsBoundaryFrom (oddCells k) ((0, 0) + (oddP (exitWord k)).getD 0 0) _ at ht
  have heq : (oddBoundary k).toFinset = (oddCells k).boundaryEdges := by
    simpa only [oddBoundary, Prod.mk_zero_zero, zero_add] using ht.2.2
  rw [← heq, List.mem_toFinset]

/-- The boundary-ordered list contains exactly the three physical edges. -/
theorem ordered_physical_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ orderedPhysical k ↔ e ∈ physicalList k := by
  simp only [orderedPhysical, List.mem_filter, decide_eq_true_eq, odd_boundary_member, physical_list_iff]

/-- Selection preserves the complete physical contact order, including the gap. -/
theorem ordered_odd_sublist (k : ℕ) : (orderedPhysical k).Sublist (oddBoundary k) := by
  exact List.filter_sublist

/-- The actual even parent's complete canonical boundary edge walk. -/
def evenBoundary (k : ℕ) : List (GInt × GInt) :=
  edgesFrom ((oddQ (exitWord k)).getD 0 0) (boundaryWordOf (evenBottom (run k)) (evenRight (run k)))

/-- Exact agreement between the canonical even walk and its placed physical boundary. -/
theorem even_boundary_member (k : ℕ) (e : GInt × GInt) :
    e ∈ evenBoundary k ↔ e ∈ (evenCells k).boundaryEdges := by
  have h := (isBoundaryWordAt_iff _ _ _).1 ((StandardAll.standardBoundaryWord_all (run k)).2)
  have ht := isBoundaryFrom_translate _ _ ((oddQ (exitWord k)).getD 0 0) _ h.2
  change IsBoundaryFrom (evenCells k) ((0, 0) + (oddQ (exitWord k)).getD 0 0) _ at ht
  have heq : (evenBoundary k).toFinset = (evenCells k).boundaryEdges := by
    simpa only [evenBoundary, Prod.mk_zero_zero, zero_add] using ht.2.2
  rw [← heq, List.mem_toFinset]

/-- Each selected edge has the opposite orientation on the actual canonical even walk. -/
theorem reversed_even_member (k : ℕ) (e : GInt × GInt) (he : e ∈ orderedPhysical k) :
    (e.2, e.1) ∈ evenBoundary k := by
  apply (even_boundary_member k _).2
  exact ((physical_list_iff k e).1 ((ordered_physical_iff k e).1 he)).2

/-- The three listed edges are distinct. -/
theorem physical_list_nodup (k : ℕ) : (physicalList k).Nodup := by
  have hd := den_ge k
  simp [physicalList, edgeA, edgeB, edgeC, Prod.ext_iff]
  omega

/-- The actual ordered selection has exactly the same three edges, without repetition. -/
theorem ordered_exact_three (k : ℕ) :
    (orderedPhysical k).Perm (physicalList k) ∧ (orderedPhysical k).length = 3 := by
  have h := (isBoundaryWordAt_iff _ _ _).1 ((StandardAll.standardBoundaryWord_all (run k)).1)
  have ht := isBoundaryFrom_translate _ _ ((oddP (exitWord k)).getD 0 0) _ h.2
  have hn : (oddBoundary k).Nodup := by
    simpa only [oddBoundary, Prod.mk_zero_zero, zero_add] using ht.2.1
  have hs : (orderedPhysical k).Nodup := (ordered_odd_sublist k).nodup hn
  have hp : (orderedPhysical k).Perm (physicalList k) :=
    (List.perm_ext_iff_of_nodup hs (physical_list_nodup k)).2 (ordered_physical_iff k)
  exact ⟨hp, by simpa [physicalList] using hp.length_eq⟩

/-- The actual physical edge coordinates in the smallest run. -/
theorem zero_physical_list :
    physicalList 0 = [(((8, 2), (8, 3)) : GInt × GInt), ((6, 5), (6, 6)), ((6, 6), (5, 6))] := by
  norm_num [physicalList, edgeA, edgeB, edgeC, denominator]

end FLatticePaper.Tiles.ThreeOneVerticalPhysicalJ0
