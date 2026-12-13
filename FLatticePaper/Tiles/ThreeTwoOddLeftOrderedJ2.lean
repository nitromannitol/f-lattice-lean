import FLatticePaper.Tiles.ThreeTwoOddDispatch
import FLatticePaper.Tiles.ThreeTwoStackedBlock
import FLatticePaper.Tiles.ThreeOneOddOrderedDispatch
import FLatticePaper.Tiles.BaseCaseTiling

/-! The actual P[0]/Q[2] horizontal contact in the odd child at a three-run exit by two. -/
namespace FLatticePaper.Tiles.ThreeTwoOddLeftOrderedJ2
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
    (oddQ (exitWord k)).getD 2 0 = (den k + 1, den k + 3) := by
  simp [oddP, oddQ, pOffsetsOdd, qOffsetsOdd, ThreeTwoEven.phase_exit,
    parent_odd, parent_even, texV1Odd, texV1Even, texV2, Prod.ext_iff]
  omega

/-- The two actual placed parent cell tiles. -/
def oddCells (k : ℕ) : CellTile :=
  shift (cellTileOf (oddTile (oddRun k))) ((oddP (exitWord k)).getD 0 0)
def evenCells (k : ℕ) : CellTile :=
  shift (cellTileOf (evenTile (evenRun k))) ((oddQ (exitWord k)).getD 2 0)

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
      stairInT (den k - 1) (x - (den k + 1)) (y - (den k + 3)) := by
  have hd : 3 ≤ den k - 1 := by have := den_ge k; omega
  simp only [evenCells, mem_shift, (actual_offsets k).2, Prod.mk_sub_mk]
  rw [even_tile, cellTileOf_stairF _ hd, mem_stairCells _ hd]

/-- The exact common sites at the actual placed copies. -/
theorem shared_site_iff (k : ℕ) (z : Site) :
    (z ∈ shift (oddTile (oddRun k)) ((oddP (exitWord k)).getD 0 0) ∧
      z ∈ shift (evenTile (evenRun k)) ((oddQ (exitWord k)).getD 2 0)) ↔
    z.2 = den k + 3 ∧ den k + 1 ≤ z.1 ∧ z.1 ≤ 2 * den k := by
  rcases z with ⟨x,y⟩
  rw [mem_shift, mem_shift, (actual_offsets k).1, (actual_offsets k).2, odd_tile, even_tile]
  simpa only [Prod.mk_sub_mk, Prod.fst, Prod.snd] using
    (ThreeExitCoordinates.odd_two_horizontal_left (den k) (den_ge k) x y)

/-- The common sites have the checked opposite horizontal grade strips. -/
theorem paired_sites (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (oddRun k)) ((oddP (exitWord k)).getD 0 0))
    (hq : z ∈ shift (evenTile (evenRun k)) ((oddQ (exitWord k)).getD 2 0)) :
    PairedGradeStrips.Paired (oddRun k) (evenRun k)
      (z - (oddP (exitWord k)).getD 0 0) (z - (oddQ (exitWord k)).getD 2 0) := by
  have hp' := mem_shift.mp hp
  have hq' := mem_shift.mp hq
  rw [(actual_offsets k).1] at hp' ⊢
  rw [(actual_offsets k).2] at hq' ⊢
  exact ThreeTwoOddGeometry.horizontal_left_paired k z hp' hq'

/-- The inside and outside cells adjacent to each edge of the contact. -/
theorem adjacent_cells (k : ℕ) (x : ℤ) (hx : den k + 1 ≤ x ∧ x ≤ 2 * den k - 1) :
    ((x, den k + 2) : Site) ∈ oddCells k ∧
    ((x, den k + 3) : Site) ∉ oddCells k ∧
    ((x, den k + 3) : Site) ∈ evenCells k ∧
    ((x, den k + 2) : Site) ∉ evenCells k := by
  have hd := den_ge k
  rw [odd_cell_iff, odd_cell_iff, even_cell_iff, even_cell_iff]
  dsimp [ladderInT, stairInT]
  omega

/-- Every edge in the physical interval belongs to the two opposite directed boundaries. -/
theorem interval_edge (k : ℕ) (x : ℤ) (hx : den k + 1 ≤ x ∧ x ≤ 2 * den k - 1) :
    (((x+1, den k+3),(x, den k+3)) : GInt × GInt) ∈ (oddCells k).boundaryEdges ∧
    (((x, den k+3),(x+1, den k+3)) : GInt × GInt) ∈ (evenCells k).boundaryEdges := by
  obtain ⟨ho, hoo, he, heo⟩ := adjacent_cells k x hx
  have h1 : den k + 2 + 1 = den k + 3 := by omega
  have h2 : den k + 3 - 1 = den k + 2 := by omega
  have ho' := (top_mem (oddCells k) x (den k + 2)).2 (by simpa only [h1] using And.intro ho hoo)
  have he' := (bottom_mem (evenCells k) x (den k + 3)).2 (by simpa only [h2] using And.intro he heo)
  simpa only [h1] using And.intro ho' he'

private theorem boundary_step (T : CellTile) (e : GInt × GInt) (he : e ∈ T.boundaryEdges) :
    e.2 = e.1 + gOne ∨ e.2 = e.1 + gI ∨ e.1 = e.2 + gOne ∨ e.1 = e.2 + gI := by
  obtain ⟨c, _, f, hf, _, rfl⟩ := (mem_boundaryEdges_iff T e).1 he
  simp only [cellEdgesWithOther, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> simp [gOne, gI, Prod.ext_iff]
private theorem odd_no_east (k : ℕ) (x : ℤ) (hx : den k + 1 ≤ x ∧ x ≤ 2 * den k - 1) :
    (((x, den k + 3),(x + 1, den k + 3)) : GInt × GInt) ∉ (oddCells k).boundaryEdges := by
  intro he
  have hc := ((bottom_mem (oddCells k) x (den k + 3)).1 he).1
  exact (adjacent_cells k x hx).2.1 hc

/-- Exact complete odd-oriented directed physical edge interval. -/
theorem shared_edge_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ (oddCells k).boundaryEdges ∧ (e.2,e.1) ∈ (evenCells k).boundaryEdges ↔
      ∃ x : ℤ, den k + 1 ≤ x ∧ x ≤ 2 * den k - 1 ∧
        e = (((x+1,den k+3),(x,den k+3)) : GInt × GInt) := by
  constructor
  · rintro ⟨ho,he⟩
    have hp := AltItem5.mem_of_boundaryEdge (oddTile (oddRun k)) ((oddP (exitWord k)).getD 0 0) e ho
    have hq := AltItem5.mem_of_boundaryEdge (evenTile (evenRun k)) ((oddQ (exitWord k)).getD 2 0) (e.2,e.1) he
    have h1 := (shared_site_iff k e.1).1 ⟨hp.1,hq.2⟩
    have h2 := (shared_site_iff k e.2).1 ⟨hp.2,hq.1⟩
    have hs := boundary_step (oddCells k) e ho
    rcases e with ⟨⟨x,y⟩,⟨x',y'⟩⟩
    change y = den k + 3 ∧ den k + 1 ≤ x ∧ x ≤ 2 * den k at h1
    change y' = den k + 3 ∧ den k + 1 ≤ x' ∧ x' ≤ 2 * den k at h2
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

/-- The common eastward unit word has length d−1. -/
def blockWord (k : ℕ) : F2Word := List.replicate (2 * (k + 1) + 1) Unit4.one

/-- The complete common list in the even parent's eastward boundary direction. -/
def evenBlock (k : ℕ) : List (GInt × GInt) := edgesFrom (den k + 1, den k + 3) (blockWord k)

/-- The odd-boundary order reverses both order and direction. -/
def oddBlock (k : ℕ) : List (GInt × GInt) := ThreeOneOddOrderedDispatch.reverseEdges (evenBlock k)

/-- Exact interval membership of the eastward list. -/
theorem block_interval (k : ℕ) (e : GInt × GInt) :
    e ∈ evenBlock k ↔ ∃ x : ℤ, den k + 1 ≤ x ∧ x ≤ 2 * den k - 1 ∧
      e = (((x,den k + 3),(x+1,den k + 3)) : GInt × GInt) := by
  rw [evenBlock, blockWord, mem_edgesFrom_one]
  have hlen : ((2 * (k + 1) + 1 : ℕ) : ℤ) = den k - 1 := by
    simp [den, halfDen, Nat.cast_add, Nat.cast_mul]
    ring
  constructor
  · rintro ⟨j,hj,rfl⟩
    have hj' : (j : ℤ) < (2 * (k + 1) + 1 : ℕ) := by exact_mod_cast hj
    refine ⟨den k + 1 + (j : ℤ), by omega, by omega, rfl⟩
  · rintro ⟨x,hx,hx',rfl⟩
    let j : ℕ := (x - (den k + 1)).toNat
    have hjcast : (j : ℤ) = x - (den k + 1) := by
      dsimp [j]
      exact Int.toNat_of_nonneg (by omega)
    refine ⟨j, by omega, ?_⟩
    have hxj : den k + 1 + (j : ℤ) = x := by omega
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

private theorem q_last (k : ℕ) : (qWord k).getLast? = some Letter.p := by
  apply List.getLast?_eq_some_iff.mpr
  refine ⟨Letter.q :: List.replicate k Letter.p, ?_⟩
  simp only [qWord, List.replicate_succ', List.cons_append]

/-- The actual two parent words expose the complete horizontal block. -/
theorem parent_words (k : ℕ) :
    evenBottom (evenRun k) = blockWord k ∧
    (oddBottom (oddRun k)).reverse =
      [Unit4.one] ++ (blockWord k ++ ([Unit4.one,Unit4.i] ++ Dp (qWord k))) := by
  have he : evenBottom (evenRun k) = gH (hWordOf (evenRun k) true) := RegisterLink.evenBottom_eq_gH (evenRun k)
  have ho : oddBottom (oddRun k) = gH (hWordOf (oddRun k) false) := RegisterLink.oddBottom_eq_gH (oddRun k)
  constructor
  · rw [he, (register_words k).2.2]
    simpa only [Bp, blockWord] using (q_steps k).1
  · rw [ho, (register_words k).2.1]
    change Dp (pWord k) = _
    have hjoin : Dp (pWord k) = Dp (qpWord k) ++ [Unit4.i] ++ Dp (qWord k) := by
      rw [pWord]
      apply Dp_join
      · exact q_last k
      · simp [qpWord]
    rw [hjoin]
    have hqp : Dp (qpWord k) = List.replicate (2 * (k + 2) + 1) Unit4.one := by
      simp [Dp, qpWord, FamilyWalks.gH_q_p_pow]
    rw [hqp]
    have hn : 2 * (k + 2) + 1 = 1 + (2 * (k + 1) + 1) + 1 := by omega
    rw [hn, List.replicate_add, List.replicate_add]
    simp [blockWord, List.append_assoc]

/-- The actual odd top forward-read start is one unit before Q[2]'s bottom. -/
theorem path_starts (k : ℕ) :
    (oddP (exitWord k)).getD 0 0 + F2Word.sum (oddRight (oddRun k)) = (den k, den k + 3) ∧
    (oddQ (exitWord k)).getD 2 0 = (den k + 1, den k + 3) := by
  have hr := sum_oddRight (oddRun k)
  change F2Word.sum (oddRight (oddRun k)) - gOne = texV2 (fracOdd (oddRun k)) at hr
  have hf : fracOdd (oddRun k) = ⟨1, den k⟩ := by
    dsimp [fracOdd, oddRun, den, halfDen]
    rw [BaseTileProps.cur_odd_three]
    congr 1
  rw [hf] at hr
  have hh := sub_eq_iff_eq_add.mp hr
  rw [(actual_offsets k).1, (actual_offsets k).2, hh]
  constructor <;> ext <;> simp [texV2, gOne] <;> ring

/-- The eastward list embeds in the actual even bottom and forward-read odd top. -/
theorem forward_sublists (k : ℕ) :
    (evenBlock k).Sublist (edgesFrom ((oddQ (exitWord k)).getD 2 0) (evenBottom (evenRun k))) ∧
    (evenBlock k).Sublist
      (edgesFrom ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddRight (oddRun k)))
        ((oddBottom (oddRun k)).reverse)) := by
  constructor
  · rw [(actual_offsets k).2, (parent_words k).1]
    exact List.Sublist.refl _
  · rw [(parent_words k).2, edgesFrom_append]
    have hstart : (oddP (exitWord k)).getD 0 0 + F2Word.sum (oddRight (oddRun k)) +
        F2Word.sum [Unit4.one] = (den k + 1, den k + 3) := by
      rw [(path_starts k).1]
      simp [F2Word.sum, Unit4.vec, Prod.mk_add_mk]
    rw [hstart, edgesFrom_append]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)

/-- Both actual boundary-direction canonical sublists, with their placed anchors. -/
theorem canonical_sublists (k : ℕ) :
    (evenBlock k).Sublist (edgesFrom ((oddQ (exitWord k)).getD 2 0) (evenBottom (evenRun k))) ∧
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

/-- Complete exact interface and the two ordered canonical side paths. -/
theorem ordered_physical_interface (k : ℕ) :
    (evenBlock k).Sublist (edgesFrom ((oddQ (exitWord k)).getD 2 0) (evenBottom (evenRun k))) ∧
    (oddBlock k).Sublist
      (edgesFrom ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddBottom (oddRun k)) +
        F2Word.sum (oddRight (oddRun k))) ((oddBottom (oddRun k)).map Unit4.neg)) ∧
    (∀ e, e ∈ evenBlock k ↔ (e.2,e.1) ∈ (oddCells k).boundaryEdges ∧ e ∈ (evenCells k).boundaryEdges) ∧
    (∀ e, e ∈ oddBlock k ↔ e ∈ (oddCells k).boundaryEdges ∧ (e.2,e.1) ∈ (evenCells k).boundaryEdges) := by
  exact ⟨(canonical_sublists k).1, (canonical_sublists k).2, even_block_iff k, odd_block_iff k⟩

/-- At k=0 the even parent register is empty and the three exact edges are shown. -/
theorem zero_case : evenRun 0 = [] ∧
    (oddP (exitWord 0)).getD 0 0 = (6,2) ∧ (oddQ (exitWord 0)).getD 2 0 = (5,7) ∧
    evenBlock 0 = [(((5,7),(6,7)) : GInt × GInt), ((6,7),(7,7)), ((7,7),(8,7))] ∧
    oddBlock 0 = [(((8,7),(7,7)) : GInt × GInt), ((7,7),(6,7)), ((6,7),(5,7))] := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simpa [den,halfDen] using (actual_offsets 0).1
  · simpa [den,halfDen] using (actual_offsets 0).2
  · norm_num [evenBlock, blockWord, den, halfDen, List.replicate, edgesFrom, Unit4.vec]
  · rw [oddBlock]
    norm_num [ThreeOneOddOrderedDispatch.reverseEdges, evenBlock, blockWord, den, halfDen,
      List.replicate, edgesFrom, Unit4.vec, edgeRev]

end FLatticePaper.Tiles.ThreeTwoOddLeftOrderedJ2
