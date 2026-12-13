import FLatticePaper.Tiles.ThreeTwoOddLeftOrderedJ2

/-! The actual P[0]/Q[3] horizontal contact in the odd child at a three-run exit by two. -/
namespace FLatticePaper.Tiles.ThreeTwoOddRightOrderedJ3
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeTwoEven
open BaseCellIdentities StandardBoundary StackedPaths BoundaryWalks ThreeTwoStackedBlock

private theorem den_ge (k : ℕ) : 4 ≤ den k := by dsimp [den, halfDen]; omega
private theorem parent_odd (k : ℕ) : (parentsAt (exitWord k)).odd = ⟨1, den k⟩ := by
  dsimp [exitWord, oddRun, den, halfDen]
  rw [parentsAt_append_singleton]
  change (parentsAt (List.replicate (k + 1) Digit.three)).current .odd = _
  rw [BaseTileProps.cur_odd_three]
  congr 1
private theorem parent_even (k : ℕ) : (parentsAt (exitWord k)).even = ⟨1, den k - 1⟩ := by
  dsimp [exitWord, oddRun, den, halfDen]
  rw [parentsAt_append_singleton]
  change (parentsAt (List.replicate (k + 1) Digit.three)).even = _
  rw [BaseTileProps.parents_three]
  push_cast
  ring

/-- The literal two offsets in the actual odd-child dispatch. -/
theorem actual_offsets (k : ℕ) :
    (oddP (exitWord k)).getD 0 0 = (2 * den k - 2, 2) ∧
    (oddQ (exitWord k)).getD 3 0 = (2 * den k, den k + 4) := by
  simp [oddP, oddQ, pOffsetsOdd, qOffsetsOdd, ThreeTwoEven.phase_exit,
    parent_odd, parent_even, texV1Odd, texV1Even, texV2, Prod.ext_iff]
  omega

/-- The two actual placed parent cell tiles. -/
def oddCells (k : ℕ) : CellTile :=
  shift (cellTileOf (oddTile (oddRun k))) ((oddP (exitWord k)).getD 0 0)
def evenCells (k : ℕ) : CellTile :=
  shift (cellTileOf (evenTile (evenRun k))) ((oddQ (exitWord k)).getD 3 0)

private theorem odd_tile (k : ℕ) : oddTile (oddRun k) = ladderF (den k) := by
  rw [oddRun, SiteBase.oddTile_rep_three (k + 1) (by omega)]
  congr 1
private theorem even_tile (k : ℕ) : evenTile (evenRun k) = stairF (den k - 1) := by
  rw [evenRun, SiteBase.evenTile_rep_three]
  congr 1
  simp [den, halfDen]
  ring
private theorem odd_cell_iff (k : ℕ) (x y : ℤ) :
    ((x,y) : Site) ∈ oddCells k ↔
      ladderInT (den k) (x - (2 * den k - 2)) (y - 2) := by
  simp only [oddCells, mem_shift, (actual_offsets k).1, Prod.mk_sub_mk]
  rw [odd_tile, cellTileOf_ladderF _ (den_ge k), mem_ladderCells _ (den_ge k)]
private theorem even_cell_iff (k : ℕ) (x y : ℤ) :
    ((x,y) : Site) ∈ evenCells k ↔
      stairInT (den k - 1) (x - 2 * den k) (y - (den k + 4)) := by
  have hd : 3 ≤ den k - 1 := by have := den_ge k; omega
  simp only [evenCells, mem_shift, (actual_offsets k).2, Prod.mk_sub_mk]
  rw [even_tile, cellTileOf_stairF _ hd, mem_stairCells _ hd]

/-- The exact common sites at the actual placed copies. -/
theorem shared_site_iff (k : ℕ) (z : Site) :
    (z ∈ shift (oddTile (oddRun k)) ((oddP (exitWord k)).getD 0 0) ∧
      z ∈ shift (evenTile (evenRun k)) ((oddQ (exitWord k)).getD 3 0)) ↔
    z.2 = den k + 4 ∧ 2 * den k + 1 ≤ z.1 ∧ z.1 ≤ 3 * den k - 1 := by
  rcases z with ⟨x,y⟩
  rw [mem_shift, mem_shift, (actual_offsets k).1, (actual_offsets k).2, odd_tile, even_tile]
  simpa only [Prod.mk_sub_mk, Prod.fst, Prod.snd] using
    (ThreeExitCoordinates.odd_two_horizontal_right (den k) (den_ge k) x y)

/-- The common sites have the checked opposite horizontal grade strips. -/
theorem paired_sites (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (oddRun k)) ((oddP (exitWord k)).getD 0 0))
    (hq : z ∈ shift (evenTile (evenRun k)) ((oddQ (exitWord k)).getD 3 0)) :
    PairedGradeStrips.Paired (oddRun k) (evenRun k)
      (z - (oddP (exitWord k)).getD 0 0) (z - (oddQ (exitWord k)).getD 3 0) := by
  have hp' := mem_shift.mp hp
  have hq' := mem_shift.mp hq
  rw [(actual_offsets k).1] at hp' ⊢
  rw [(actual_offsets k).2] at hq' ⊢
  exact ThreeTwoOddGeometry.horizontal_right_paired k z hp' hq'

/-- The inside and outside cells adjacent to each edge of the contact. -/
theorem adjacent_cells (k : ℕ) (x : ℤ) (hx : 2 * den k + 1 ≤ x ∧ x ≤ 3 * den k - 2) :
    ((x, den k + 3) : Site) ∈ oddCells k ∧
    ((x, den k + 4) : Site) ∉ oddCells k ∧
    ((x, den k + 4) : Site) ∈ evenCells k ∧
    ((x, den k + 3) : Site) ∉ evenCells k := by
  have hd := den_ge k
  rw [odd_cell_iff, odd_cell_iff, even_cell_iff, even_cell_iff]
  dsimp [ladderInT, stairInT]
  omega

/-- Every edge in the physical interval belongs to the two opposite directed boundaries. -/
theorem interval_edge (k : ℕ) (x : ℤ) (hx : 2 * den k + 1 ≤ x ∧ x ≤ 3 * den k - 2) :
    (((x+1, den k + 4),(x, den k + 4)) : GInt × GInt) ∈ (oddCells k).boundaryEdges ∧
    (((x, den k + 4),(x+1, den k + 4)) : GInt × GInt) ∈ (evenCells k).boundaryEdges := by
  obtain ⟨ho, hoo, he, heo⟩ := adjacent_cells k x hx
  have h1 : den k + 3 + 1 = den k + 4 := by omega
  have h2 : den k + 4 - 1 = den k + 3 := by omega
  have ho' := (top_mem (oddCells k) x (den k + 3)).2 (by simpa only [h1] using And.intro ho hoo)
  have he' := (bottom_mem (evenCells k) x (den k + 4)).2 (by simpa only [h2] using And.intro he heo)
  simpa only [h1] using And.intro ho' he'

private theorem boundary_step (T : CellTile) (e : GInt × GInt) (he : e ∈ T.boundaryEdges) :
    e.2 = e.1 + gOne ∨ e.2 = e.1 + gI ∨ e.1 = e.2 + gOne ∨ e.1 = e.2 + gI := by
  obtain ⟨c, _, f, hf, _, rfl⟩ := (mem_boundaryEdges_iff T e).1 he
  simp only [cellEdgesWithOther, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> simp [gOne, gI, Prod.ext_iff]
private theorem odd_no_east (k : ℕ) (x : ℤ) (hx : 2 * den k + 1 ≤ x ∧ x ≤ 3 * den k - 2) :
    (((x, den k + 4),(x + 1, den k + 4)) : GInt × GInt) ∉ (oddCells k).boundaryEdges := by
  intro he
  have hc := ((bottom_mem (oddCells k) x (den k + 4)).1 he).1
  exact (adjacent_cells k x hx).2.1 hc

/-- Exact complete odd-oriented directed physical edge interval. -/
theorem shared_edge_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ (oddCells k).boundaryEdges ∧ (e.2,e.1) ∈ (evenCells k).boundaryEdges ↔
      ∃ x : ℤ, 2 * den k + 1 ≤ x ∧ x ≤ 3 * den k - 2 ∧
        e = (((x+1,den k + 4),(x,den k + 4)) : GInt × GInt) := by
  constructor
  · rintro ⟨ho,he⟩
    have hp := AltItem5.mem_of_boundaryEdge (oddTile (oddRun k)) ((oddP (exitWord k)).getD 0 0) e ho
    have hq := AltItem5.mem_of_boundaryEdge (evenTile (evenRun k)) ((oddQ (exitWord k)).getD 3 0) (e.2,e.1) he
    have h1 := (shared_site_iff k e.1).1 ⟨hp.1,hq.2⟩
    have h2 := (shared_site_iff k e.2).1 ⟨hp.2,hq.1⟩
    have hs := boundary_step (oddCells k) e ho
    rcases e with ⟨⟨x,y⟩,⟨x',y'⟩⟩
    change y = den k + 4 ∧ 2 * den k + 1 ≤ x ∧ x ≤ 3 * den k - 1 at h1
    change y' = den k + 4 ∧ 2 * den k + 1 ≤ x' ∧ x' ≤ 3 * den k - 1 at h2
    obtain ⟨hy,hxlo,hxhi⟩ := h1
    obtain ⟨hy',hxlo',hxhi'⟩ := h2
    subst y
    subst y'
    simp only [Prod.mk_add_mk, Prod.mk.injEq, gOne, gI] at hs
    rcases hs with hs | hs | hs | hs
    · have hstep : x' = x + 1 := by omega
      subst x'
      exact (odd_no_east k x ⟨hxlo,by omega⟩ ho).elim
    · omega
    · have hstep : x = x' + 1 := by omega
      subst x
      exact ⟨x',hxlo',by omega,rfl⟩
    · omega
  · rintro ⟨x,hx,hx',rfl⟩
    exact interval_edge k x ⟨hx,hx'⟩

/-- The common eastward unit word has length d−2. -/
def blockWord (k : ℕ) : F2Word := List.replicate (2 * (k + 1)) Unit4.one

/-- The complete common list in the even parent's eastward boundary direction. -/
def evenBlock (k : ℕ) : List (GInt × GInt) := edgesFrom (2 * den k + 1, den k + 4) (blockWord k)

/-- The odd-boundary order reverses both order and direction. -/
def oddBlock (k : ℕ) : List (GInt × GInt) := ThreeOneOddOrderedDispatch.reverseEdges (evenBlock k)

/-- Exact interval membership of the eastward list. -/
theorem block_interval (k : ℕ) (e : GInt × GInt) :
    e ∈ evenBlock k ↔ ∃ x : ℤ, 2 * den k + 1 ≤ x ∧ x ≤ 3 * den k - 2 ∧
      e = (((x,den k + 4),(x+1,den k + 4)) : GInt × GInt) := by
  rw [evenBlock, blockWord, mem_edgesFrom_one]
  have hlen : ((2 * (k + 1) : ℕ) : ℤ) = den k - 2 := by
    simp [den, halfDen, Nat.cast_add, Nat.cast_mul]
    ring
  constructor
  · rintro ⟨j,hj,rfl⟩
    have hj' : (j : ℤ) < (2 * (k + 1) : ℕ) := by exact_mod_cast hj
    refine ⟨2 * den k + 1 + (j : ℤ), by omega, by omega, rfl⟩
  · rintro ⟨x,hx,hx',rfl⟩
    let j : ℕ := (x - (2 * den k + 1)).toNat
    have hjcast : (j : ℤ) = x - (2 * den k + 1) := by
      dsimp [j]
      exact Int.toNat_of_nonneg (by omega)
    refine ⟨j, by omega, ?_⟩
    have hxj : 2 * den k + 1 + (j : ℤ) = x := by omega
    simp only [hxj]

/-- Exact physical membership of the eastward list with the odd edge reversed. -/
theorem even_block_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ evenBlock k ↔ (e.2,e.1) ∈ (oddCells k).boundaryEdges ∧ e ∈ (evenCells k).boundaryEdges := by
  constructor
  · intro hm
    obtain ⟨x,hx,hx',rfl⟩ := (block_interval k e).1 hm
    exact interval_edge k x ⟨hx,hx'⟩
  · rintro ⟨ho,he⟩
    have hw := (shared_edge_iff k (e.2,e.1)).1 ⟨ho,by simpa only [Prod.mk.eta] using he⟩
    obtain ⟨x,hx,hx',heq⟩ := hw
    apply (block_interval k e).2
    rcases e with ⟨a,b⟩
    simp only [Prod.mk.injEq] at heq
    exact ⟨x,hx,hx',Prod.ext heq.2 heq.1⟩

/-- Exact physical membership in the odd-boundary direction. -/
theorem odd_block_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ oddBlock k ↔ e ∈ (oddCells k).boundaryEdges ∧ (e.2,e.1) ∈ (evenCells k).boundaryEdges := by
  rw [oddBlock, ThreeOneOddOrderedDispatch.mem_reverseEdges, even_block_iff]

/-- The literal prefix before the odd top's right contact block. -/
def prefixWord (k : ℕ) : F2Word :=
  [Unit4.one] ++ ThreeTwoOddLeftOrderedJ2.blockWord k ++ [Unit4.one,Unit4.i]

/-- Both actual parent words expose the right common block. -/
theorem parent_words (k : ℕ) :
    evenBottom (evenRun k) = [Unit4.one] ++ blockWord k ∧
    (oddBottom (oddRun k)).reverse = prefixWord k ++ (blockWord k ++ [Unit4.one]) := by
  have hl : ThreeTwoOddLeftOrderedJ2.blockWord k = [Unit4.one] ++ blockWord k := by
    simp [ThreeTwoOddLeftOrderedJ2.blockWord, blockWord, List.replicate_succ]
  have hq : Dp (qWord k) = blockWord k ++ [Unit4.one] := by
    simpa only [blockWord, commonBlock] using (parent_path_blocks k).2
  constructor
  · rw [(ThreeTwoOddLeftOrderedJ2.parent_words k).1, hl]
  · rw [(ThreeTwoOddLeftOrderedJ2.parent_words k).2, hq]
    simp [prefixWord, List.append_assoc]

/-- The actual top and bottom walks reach the right block at the same point. -/
theorem block_starts (k : ℕ) :
    ((oddQ (exitWord k)).getD 3 0 + F2Word.sum [Unit4.one] = (2 * den k + 1, den k + 4)) ∧
    ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddRight (oddRun k)) + F2Word.sum (prefixWord k) =
      (2 * den k + 1, den k + 4)) := by
  have hp : F2Word.sum (prefixWord k) = (den k + 1, 1) := by
    rw [prefixWord, F2Word_sum_append, F2Word_sum_append,
      ThreeTwoOddLeftOrderedJ2.blockWord, sum_rep_one]
    ext <;> simp [F2Word.sum, Unit4.vec, den, halfDen, Nat.cast_add, Nat.cast_mul]; ring
  rw [(actual_offsets k).2, (ThreeTwoOddLeftOrderedJ2.path_starts k).1, hp]
  constructor <;> ext <;> simp [F2Word.sum, Unit4.vec] <;> ring

/-- The common eastward list in Q[3]'s bottom and P[0]'s forward-read top. -/
theorem forward_sublists (k : ℕ) :
    (evenBlock k).Sublist (edgesFrom ((oddQ (exitWord k)).getD 3 0) (evenBottom (evenRun k))) ∧
    (evenBlock k).Sublist
      (edgesFrom ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddRight (oddRun k)))
        ((oddBottom (oddRun k)).reverse)) := by
  constructor
  · rw [(parent_words k).1, edgesFrom_append, (block_starts k).1]
    exact List.sublist_append_right _ _
  · rw [(parent_words k).2, edgesFrom_append, (block_starts k).2, edgesFrom_append]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)

/-- The two actual anchored boundary walks in their canonical directions. -/
theorem canonical_sublists (k : ℕ) :
    (evenBlock k).Sublist (edgesFrom ((oddQ (exitWord k)).getD 3 0) (evenBottom (evenRun k))) ∧
    (oddBlock k).Sublist
      (edgesFrom ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddBottom (oddRun k)) +
        F2Word.sum (oddRight (oddRun k))) ((oddBottom (oddRun k)).map Unit4.neg)) := by
  refine ⟨(forward_sublists k).1, ?_⟩
  let c := (oddP (exitWord k)).getD 0 0 + F2Word.sum (oddRight (oddRun k))
  let w := (oddBottom (oddRun k)).reverse
  have h := ((forward_sublists k).2.reverse).map edgeRev
  change (oddBlock k).Sublist (ThreeOneOddOrderedDispatch.reverseEdges (edgesFrom c w)) at h
  rw [ThreeOneOddOrderedDispatch.reverseEdges_walk] at h
  have hs : F2Word.sum w = F2Word.sum (oddBottom (oddRun k)) := by simp [w, F2Word.sum, List.map_reverse]
  have hw : F2Word.hat w = (oddBottom (oddRun k)).map Unit4.neg := by simp [w, F2Word.hat]
  rw [hs,hw] at h
  simpa only [c, add_assoc, add_comm, add_left_comm] using h

/-- The exact oriented lists, canonical sublists and complete shared boundaries. -/
theorem ordered_physical_interface (k : ℕ) :
    (evenBlock k).Sublist (edgesFrom ((oddQ (exitWord k)).getD 3 0) (evenBottom (evenRun k))) ∧
    (oddBlock k).Sublist
      (edgesFrom ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddBottom (oddRun k)) +
        F2Word.sum (oddRight (oddRun k))) ((oddBottom (oddRun k)).map Unit4.neg)) ∧
    oddBlock k = ThreeOneOddOrderedDispatch.reverseEdges (evenBlock k) ∧
    (∀ e, e ∈ evenBlock k ↔ (e.2,e.1) ∈ (oddCells k).boundaryEdges ∧ e ∈ (evenCells k).boundaryEdges) ∧
    (∀ e, e ∈ oddBlock k ↔ e ∈ (oddCells k).boundaryEdges ∧ (e.2,e.1) ∈ (evenCells k).boundaryEdges) := by
  exact ⟨(canonical_sublists k).1, (canonical_sublists k).2, rfl, even_block_iff k, odd_block_iff k⟩

/-- At k=0, including the empty even register, both exact two-edge lists. -/
theorem zero_case : oddRun 0 = [Digit.three] ∧ evenRun 0 = [] ∧
    (oddP (exitWord 0)).getD 0 0 = (6,2) ∧ (oddQ (exitWord 0)).getD 3 0 = (8,8) ∧
    evenBlock 0 = [(((9,8),(10,8)) : GInt × GInt), ((10,8),(11,8))] ∧
    oddBlock 0 = [(((11,8),(10,8)) : GInt × GInt), ((10,8),(9,8))] := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simpa [den,halfDen] using (actual_offsets 0).1
  · simpa [den,halfDen] using (actual_offsets 0).2
  · norm_num [evenBlock, blockWord, den, halfDen, List.replicate, edgesFrom, Unit4.vec]
  · rw [oddBlock]
    norm_num [ThreeOneOddOrderedDispatch.reverseEdges, evenBlock, blockWord, den, halfDen,
      List.replicate, edgesFrom, Unit4.vec, edgeRev]

end FLatticePaper.Tiles.ThreeTwoOddRightOrderedJ3
