import FLatticePaper.Tiles.ThreeTwoOddLeftReflectedJ1
import FLatticePaper.Tiles.ThreeTwoEvenSides

/-! The actual P[0]/Q[1] vertical mixed row in the odd child at exit three-run two. -/
namespace FLatticePaper.Tiles.ThreeTwoOddVerticalJ1
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeTwoEven
open MixedCompatEdges MixedCompatGeneral BaseCellIdentities StandardBoundary StackedPaths BoundaryWalks

/-- The literal common translation from the even-child P[0]/Q[0] pair. -/
def translation (k : ℕ) : Site := (den k - 1, 1)

/-- Both actual odd-child placements are the translated even-child placements. -/
theorem translated_placements (k : ℕ) :
    (oddP (exitWord k)).getD 0 0 = (2 * den k - 2, 2) ∧
    (oddQ (exitWord k)).getD 1 0 = (den k - 1, 1) ∧
    (oddP (exitWord k)).getD 0 0 = (evenP (exitWord k)).getD 0 0 + translation k ∧
    (oddQ (exitWord k)).getD 1 0 = (evenQ (exitWord k)).getD 0 0 + translation k := by
  refine ⟨(ThreeTwoOddLeftOrderedJ2.actual_offsets k).1,
    (ThreeTwoOddLeftReflectedJ1.reflected_placements k).2.1, ?_, ?_⟩
  · rw [(ThreeTwoOddLeftOrderedJ2.actual_offsets k).1, ThreeTwoEven.p0]
    simp [translation, Prod.ext_iff]
    ring
  · rw [(ThreeTwoOddLeftReflectedJ1.reflected_placements k).2.1, ThreeTwoEven.q0]
    simp [translation]

/-- The two actual placed parent cell tiles. -/
def oddCells (k : ℕ) : CellTile :=
  shift (cellTileOf (oddTile (oddRun k))) ((oddP (exitWord k)).getD 0 0)
def evenCells (k : ℕ) : CellTile :=
  shift (cellTileOf (evenTile (evenRun k))) ((oddQ (exitWord k)).getD 1 0)

private theorem den_ge (k : ℕ) : 4 ≤ den k := by dsimp [den,halfDen]; omega
private theorem odd_tile (k : ℕ) : oddTile (oddRun k) = ladderF (den k) := by
  rw [oddRun, SiteBase.oddTile_rep_three (k + 1) (by omega)]
  congr 1
private theorem even_tile (k : ℕ) : evenTile (evenRun k) = stairF (den k - 1) := by
  rw [evenRun, SiteBase.evenTile_rep_three]
  congr 1
  simp [den,halfDen]
  ring
private theorem odd_cell_iff (k : ℕ) (x y : ℤ) :
    ((x,y) : Site) ∈ oddCells k ↔ ladderInT (den k) (x - (2 * den k - 2)) (y - 2) := by
  simp only [oddCells, mem_shift, (translated_placements k).1, Prod.mk_sub_mk]
  rw [odd_tile, cellTileOf_ladderF _ (den_ge k), mem_ladderCells _ (den_ge k)]
private theorem even_cell_iff (k : ℕ) (x y : ℤ) :
    ((x,y) : Site) ∈ evenCells k ↔ stairInT (den k - 1) (x - (den k - 1)) (y - 1) := by
  have hd : 3 ≤ den k - 1 := by have := den_ge k; omega
  simp only [evenCells, mem_shift, (translated_placements k).2.1, Prod.mk_sub_mk]
  rw [even_tile, cellTileOf_stairF _ hd, mem_stairCells _ hd]

private theorem odd_relative (k : ℕ) (z : Site) :
    z - (oddP (exitWord k)).getD 0 0 =
      z - translation k - (evenP (exitWord k)).getD 0 0 := by
  rw [(translated_placements k).2.2.1]
  abel
private theorem even_relative (k : ℕ) (z : Site) :
    z - (oddQ (exitWord k)).getD 1 0 =
      z - translation k - (evenQ (exitWord k)).getD 0 0 := by
  rw [(translated_placements k).2.2.2]
  abel

/-- The full shared-site criterion, translated from the checked even-child comparison. -/
theorem shared_site_iff (k : ℕ) (z : Site) :
    (z ∈ shift (oddTile (oddRun k)) ((oddP (exitWord k)).getD 0 0) ∧
      z ∈ shift (evenTile (evenRun k)) ((oddQ (exitWord k)).getD 1 0)) ↔
    z = (2 * den k - 2, 2) ∨
      (den k ≤ z.1 ∧ z.1 ≤ 2 * den k - 2 ∧ z.1 + z.2 = 2 * den k + 1) ∨
      z = (den k + 1, den k + 1) := by
  have h := ThreeTwoEven.p0_overlap k (z - translation k)
  simp only [mem_shift, ← odd_relative, ← even_relative] at h
  rw [mem_shift, mem_shift, h]
  rcases z with ⟨x,y⟩
  simp only [translation, Prod.mk_sub_mk, Prod.mk.injEq]
  have hd := den_ge k
  constructor <;> intro h <;> rcases h with h | h | h <;> omega

/-- The actual common sites lie in the translated checked opposite vertical strips. -/
theorem grade_sides (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (oddRun k)) ((oddP (exitWord k)).getD 0 0))
    (hq : z ∈ shift (evenTile (evenRun k)) ((oddQ (exitWord k)).getD 1 0)) :
    OS (oddRun k) .vMinus (z - (oddP (exitWord k)).getD 0 0) ∧
      ES (evenRun k) .vPlus (z - (oddQ (exitWord k)).getD 1 0) := by
  have hp' : z - translation k ∈ shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 0 0) := by
    apply mem_shift.mpr
    rw [← odd_relative]
    exact mem_shift.mp hp
  have hq' : z - translation k ∈ shift (evenTile (evenRun k)) ((evenQ (exitWord k)).getD 0 0) := by
    apply mem_shift.mpr
    rw [← even_relative]
    exact mem_shift.mp hq
  have h := ThreeTwoEvenSides.p0_sides k (z - translation k) hp' hq'
  rw [odd_relative, even_relative]
  exact h

/-- The two upper-component edges followed by the isolated terminal edge. -/
def edgeC (k : ℕ) : GInt × GInt := ((den k,den k + 1),(den k + 1,den k + 1))
def edgeB (k : ℕ) : GInt × GInt := ((den k + 1,den k + 1),(den k + 1,den k))
def edgeA (k : ℕ) : GInt × GInt := ((2 * den k - 2,3),(2 * den k - 2,2))
def physicalList (k : ℕ) : List (GInt × GInt) := [edgeC k,edgeB k,edgeA k]

/-- Exact cell membership next to the isolated edge. -/
theorem edgeA_adjacent (k : ℕ) :
    ((2 * den k - 2,2) : Site) ∈ oddCells k ∧
    ((2 * den k - 3,2) : Site) ∉ oddCells k ∧
    ((2 * den k - 3,2) : Site) ∈ evenCells k ∧
    ((2 * den k - 2,2) : Site) ∉ evenCells k := by
  have hd := den_ge k
  rw [odd_cell_iff, odd_cell_iff, even_cell_iff, even_cell_iff]
  dsimp [ladderInT,stairInT]
  omega

/-- Exact cell membership next to the two upper-component edges. -/
theorem upper_adjacent (k : ℕ) :
    ((den k + 1,den k) : Site) ∈ oddCells k ∧
    ((den k,den k) : Site) ∉ oddCells k ∧
    ((den k,den k) : Site) ∈ evenCells k ∧
    ((den k + 1,den k) : Site) ∉ evenCells k ∧
    ((den k,den k + 1) : Site) ∈ oddCells k ∧
    ((den k,den k + 1) : Site) ∉ evenCells k := by
  have hd := den_ge k
  rw [odd_cell_iff, odd_cell_iff, even_cell_iff, even_cell_iff, odd_cell_iff, even_cell_iff]
  dsimp [ladderInT,stairInT]
  omega

/-- Each of the three named edges is on both physical boundaries with opposite directions. -/
theorem listed_edges_physical (k : ℕ) (e : GInt × GInt) (he : e ∈ physicalList k) :
    e ∈ (oddCells k).boundaryEdges ∧ (e.2,e.1) ∈ (evenCells k).boundaryEdges := by
  have ha := edgeA_adjacent k
  have hb := upper_adjacent k
  simp only [physicalList, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · have h1 : den k + 1 - 1 = den k := by omega
    have ho := (bottom_mem (oddCells k) (den k) (den k + 1)).2
      (by simpa only [h1] using And.intro hb.2.2.2.2.1 hb.2.1)
    have he := (top_mem (evenCells k) (den k) (den k)).2
      (by simpa only using And.intro hb.2.2.1 hb.2.2.2.2.2)
    simpa only [edgeC, Prod.fst, Prod.snd] using And.intro ho he
  · have h1 : den k + 1 - 1 = den k := by omega
    have ho := (south_mem (oddCells k) (den k + 1) (den k)).2
      (by simpa only [h1] using And.intro hb.1 hb.2.1)
    have he := (north_mem (evenCells k) (den k + 1) (den k)).2
      (by simpa only [h1] using And.intro hb.2.2.1 hb.2.2.2.1)
    simpa only [edgeB, Prod.fst, Prod.snd] using And.intro ho he
  · have h1 : 2 * den k - 2 - 1 = 2 * den k - 3 := by omega
    have ho := (south_mem (oddCells k) (2 * den k - 2) 2).2
      (by simpa only [h1] using And.intro ha.1 ha.2.1)
    have he := (north_mem (evenCells k) (2 * den k - 2) 2).2
      (by simpa only [h1] using And.intro ha.2.2.1 ha.2.2.2)
    simpa [edgeA] using And.intro ho he

private theorem boundary_step (T : CellTile) (e : GInt × GInt) (he : e ∈ T.boundaryEdges) :
    e.2 = e.1 + gOne ∨ e.2 = e.1 + gI ∨ e.1 = e.2 + gOne ∨ e.1 = e.2 + gI := by
  obtain ⟨c, _, f, hf, _, rfl⟩ := (mem_boundaryEdges_iff T e).1 he
  simp only [cellEdgesWithOther, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> simp [gOne, gI, Prod.ext_iff]

/-- No other endpoint pairs are possible on the common placed site set. -/
theorem shared_edge_endpoints (k : ℕ) (e : GInt × GInt)
    (ho : e ∈ (oddCells k).boundaryEdges) (he : (e.2,e.1) ∈ (evenCells k).boundaryEdges) :
    e = edgeA k ∨ e = edgeB k ∨ e = edgeC k ∨
      e = ((edgeA k).2,(edgeA k).1) ∨ e = ((edgeB k).2,(edgeB k).1) ∨
        e = ((edgeC k).2,(edgeC k).1) := by
  have hp := AltItem5.mem_of_boundaryEdge (oddTile (oddRun k)) ((oddP (exitWord k)).getD 0 0) e ho
  have hq := AltItem5.mem_of_boundaryEdge (evenTile (evenRun k)) ((oddQ (exitWord k)).getD 1 0) (e.2,e.1) he
  have h1 := (shared_site_iff k e.1).1 ⟨hp.1,hq.2⟩
  have h2 := (shared_site_iff k e.2).1 ⟨hp.2,hq.1⟩
  have hs := boundary_step (oddCells k) e ho
  have hd := den_ge k
  rcases e with ⟨⟨x,y⟩,⟨x',y'⟩⟩
  simp only [Prod.mk.injEq] at h1 h2
  simp only [Prod.mk_add_mk, Prod.mk.injEq, gOne, gI] at hs
  simp only [edgeA,edgeB,edgeC,Prod.mk.injEq]
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
    rcases hs with hs | hs | hs | hs <;> omega

private theorem not_reverse_A (k : ℕ) : ((edgeA k).2,(edgeA k).1) ∉ (oddCells k).boundaryEdges := by
  intro h
  have h1 : 2 * den k - 2 - 1 = 2 * den k - 3 := by omega
  have hc := ((north_mem (oddCells k) (2 * den k - 2) 2).1 (by simpa [edgeA] using h)).1
  rw [h1] at hc
  exact (edgeA_adjacent k).2.1 hc
private theorem not_reverse_B (k : ℕ) : ((edgeB k).2,(edgeB k).1) ∉ (oddCells k).boundaryEdges := by
  intro h
  have hc := ((north_mem (oddCells k) (den k + 1) (den k)).1 (by simpa [edgeB] using h)).1
  have h1 : den k + 1 - 1 = den k := by omega
  rw [h1] at hc
  exact (upper_adjacent k).2.1 hc
private theorem not_reverse_C (k : ℕ) : ((edgeC k).2,(edgeC k).1) ∉ (oddCells k).boundaryEdges := by
  intro h
  have hc := ((top_mem (oddCells k) (den k) (den k)).1 (by simpa [edgeC] using h)).1
  exact (upper_adjacent k).2.1 hc

/-- The complete actual odd-directed physical list, retaining its two separated components. -/
theorem physical_list_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ physicalList k ↔ e ∈ (oddCells k).boundaryEdges ∧ (e.2,e.1) ∈ (evenCells k).boundaryEdges := by
  constructor
  · exact listed_edges_physical k e
  · rintro ⟨ho,he⟩
    rcases shared_edge_endpoints k e ho he with h | h | h | h | h | h
    · simp [physicalList,h]
    · simp [physicalList,h]
    · simp [physicalList,h]
    · exact (not_reverse_A k (h ▸ ho)).elim
    · exact (not_reverse_B k (h ▸ ho)).elim
    · exact (not_reverse_C k (h ▸ ho)).elim

/-- The actual odd parent's canonical boundary walk. -/
def oddBoundary (k : ℕ) : List (GInt × GInt) :=
  edgesFrom ((oddP (exitWord k)).getD 0 0) (boundaryWordOf (oddBottom (oddRun k)) (oddRight (oddRun k)))

/-- The actual even parent's canonical boundary walk. -/
def evenBoundary (k : ℕ) : List (GInt × GInt) :=
  edgesFrom ((oddQ (exitWord k)).getD 1 0) (boundaryWordOf (evenBottom (evenRun k)) (evenRight (evenRun k)))

/-- The odd-direction selected list in the order of its actual canonical walk. -/
def oddOrdered (k : ℕ) : List (GInt × GInt) :=
  (oddBoundary k).filter (fun e => decide ((e.2,e.1) ∈ (evenCells k).boundaryEdges))

/-- The even-direction selected list in the order of its actual canonical walk. -/
def evenOrdered (k : ℕ) : List (GInt × GInt) :=
  (evenBoundary k).filter (fun e => decide ((e.2,e.1) ∈ (oddCells k).boundaryEdges))

/-- Actual odd-boundary walk membership is exactly physical boundary membership. -/
theorem odd_boundary_member (k : ℕ) (e : GInt × GInt) :
    e ∈ oddBoundary k ↔ e ∈ (oddCells k).boundaryEdges := by
  have h := (isBoundaryWordAt_iff _ _ _).1 ((StandardAll.standardBoundaryWord_all (oddRun k)).1)
  have ht := isBoundaryFrom_translate _ _ ((oddP (exitWord k)).getD 0 0) _ h.2
  change IsBoundaryFrom (oddCells k) ((0,0) + (oddP (exitWord k)).getD 0 0) _ at ht
  have heq : (oddBoundary k).toFinset = (oddCells k).boundaryEdges := by
    simpa only [oddBoundary, Prod.mk_zero_zero, zero_add] using ht.2.2
  rw [← heq, List.mem_toFinset]

/-- Actual even-boundary walk membership is exactly physical boundary membership. -/
theorem even_boundary_member (k : ℕ) (e : GInt × GInt) :
    e ∈ evenBoundary k ↔ e ∈ (evenCells k).boundaryEdges := by
  have h := (isBoundaryWordAt_iff _ _ _).1 ((StandardAll.standardBoundaryWord_all (evenRun k)).2)
  have ht := isBoundaryFrom_translate _ _ ((oddQ (exitWord k)).getD 1 0) _ h.2
  change IsBoundaryFrom (evenCells k) ((0,0) + (oddQ (exitWord k)).getD 1 0) _ at ht
  have heq : (evenBoundary k).toFinset = (evenCells k).boundaryEdges := by
    simpa only [evenBoundary, Prod.mk_zero_zero, zero_add] using ht.2.2
  rw [← heq, List.mem_toFinset]

/-- Both ordered filters embed in the actual canonical parent walks and select the exact physical edges. -/
theorem canonical_filtered_interface (k : ℕ) :
    (oddOrdered k).Sublist (oddBoundary k) ∧ (evenOrdered k).Sublist (evenBoundary k) ∧
    (∀ e, e ∈ oddOrdered k ↔ e ∈ physicalList k) ∧
    (∀ e, e ∈ evenOrdered k ↔ (e.2,e.1) ∈ physicalList k) := by
  refine ⟨List.filter_sublist, List.filter_sublist, ?_, ?_⟩
  · intro e
    simp only [oddOrdered, List.mem_filter, decide_eq_true_eq, odd_boundary_member, physical_list_iff]
  · intro e
    simp only [evenOrdered, List.mem_filter, decide_eq_true_eq, even_boundary_member, physical_list_iff,
      Prod.mk.eta, and_comm]

/-- The printed physical edges and both actual registers at k=0. -/
theorem zero_case : oddRun 0 = [Digit.three] ∧ evenRun 0 = [] ∧
    (oddP (exitWord 0)).getD 0 0 = (6,2) ∧ (oddQ (exitWord 0)).getD 1 0 = (3,1) ∧
    physicalList 0 = [(((4,5),(5,5)) : GInt × GInt), ((5,5),(5,4)), ((6,3),(6,2))] := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · simpa [den,halfDen] using (translated_placements 0).1
  · simpa [den,halfDen] using (translated_placements 0).2.1
  · norm_num [physicalList,edgeC,edgeB,edgeA,den,halfDen]

/-- Any two directed word chunks preserve their order across an arbitrary gap. -/
private theorem two_chunks_pattern (c : GInt) (pre u gap v tail : F2Word) :
    (edgesFrom (c + F2Word.sum pre) u ++
      edgesFrom (c + F2Word.sum pre + F2Word.sum u + F2Word.sum gap) v).Sublist
      (edgesFrom c (pre ++ (u ++ (gap ++ (v ++ tail))))) := by
  rw [edgesFrom_append, edgesFrom_append, edgesFrom_append, edgesFrom_append]
  have hy : (edgesFrom (c + F2Word.sum pre + F2Word.sum u + F2Word.sum gap) v).Sublist
      (edgesFrom (c + F2Word.sum pre + F2Word.sum u) gap ++
        (edgesFrom (c + F2Word.sum pre + F2Word.sum u + F2Word.sum gap) v ++
          edgesFrom (c + F2Word.sum pre + F2Word.sum u + F2Word.sum gap + F2Word.sum v) tail)) := by
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  have hx := (List.Sublist.refl (edgesFrom (c + F2Word.sum pre) u)).append hy
  exact hx.trans (List.sublist_append_right _ _)

private def negZig (n : ℕ) : F2Word := (List.replicate n [Unit4.negI,Unit4.one]).flatten
private theorem negZig_sum (n : ℕ) : F2Word.sum (negZig n) = ((n : ℤ),-(n : ℤ)) := by
  have hm : (ThreeOneVerticalOrderedJ0.zig n).map Unit4.neg = negZig n := by
    simp [ThreeOneVerticalOrderedJ0.zig, negZig, List.map_flatten, List.map_replicate, Unit4.neg]
  rw [← hm, FourWalks.F2Word_sum_map_neg, ThreeOneVerticalOrderedJ0.zig_sum]
  simp

private def oddGap (k : ℕ) : F2Word := [Unit4.one] ++ negZig (2 * k) ++ [Unit4.negI]
private def evenGap (k : ℕ) : F2Word := [Unit4.negOne] ++ ThreeOneVerticalOrderedJ0.zig (2 * k) ++ [Unit4.i]

private theorem odd_word (k : ℕ) :
    (oddRight (oddRun k)).map Unit4.neg =
      [Unit4.negI,Unit4.negI] ++ ([Unit4.one,Unit4.negI] ++ (oddGap k ++ ([Unit4.negI] ++ []))) := by
  have hr : oddRight (oddRun k) = [Unit4.i] ++
      (List.replicate (2 * (k + 1)) [Unit4.i,Unit4.negOne]).flatten ++ [Unit4.i,Unit4.i] :=
    (ThreeOneVerticalOrderedJ0.right_words k).1
  rw [hr]
  have hn : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [hn, List.replicate_succ, List.replicate_succ]
  simp [oddGap, negZig, List.flatten_cons, List.map_append, List.map_flatten, List.map_replicate,
    Unit4.neg, List.append_assoc]

private theorem even_right_word (k : ℕ) :
    evenRight (evenRun k) = [Unit4.i] ++
      (List.replicate (2 * k + 1) [Unit4.i,Unit4.negOne]).flatten ++ [Unit4.i,Unit4.i] := by
  simp [evenRight, evenRun, List.map_replicate, Digit.swapTwoThree, StandardBaseWords.bottomEdges_two,
    baseTwoEdges, oneI, List.map_flatten, List.map_replicate, Unit4.mulI]

private theorem even_word (k : ℕ) :
    evenRight (evenRun k) ++ (evenBottom (evenRun k)).map Unit4.neg =
      [Unit4.i] ++ ([Unit4.i] ++ (evenGap k ++ ([Unit4.i,Unit4.negOne] ++
        (List.replicate (2 * (k + 1)) Unit4.one).map Unit4.neg))) := by
  have hb : evenBottom (evenRun k) = Unit4.one :: List.replicate (2 * (k + 1)) Unit4.one := by
    rw [(ThreeTwoOddLeftOrderedJ2.parent_words k).1]
    simp [ThreeTwoOddLeftOrderedJ2.blockWord, List.replicate_succ]
  rw [even_right_word, hb, List.replicate_succ]
  simp [evenGap, ThreeOneVerticalOrderedJ0.zig, List.flatten_cons, Unit4.neg, List.append_assoc]

/-- The complete odd-directed physical list in its actual canonical last side. -/
theorem odd_side_sublist (k : ℕ) :
    (physicalList k).Sublist
      (edgesFrom ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddRight (oddRun k)))
        ((oddRight (oddRun k)).map Unit4.neg)) := by
  rw [(ThreeTwoOddLeftOrderedJ2.path_starts k).1, odd_word]
  have h := two_chunks_pattern (den k,den k + 3) [Unit4.negI,Unit4.negI]
    [Unit4.one,Unit4.negI] (oddGap k) [Unit4.negI] []
  have hg : F2Word.sum (oddGap k) = (den k - 3,3 - den k) := by
    rw [oddGap, F2Word_sum_append, F2Word_sum_append, negZig_sum]
    ext <;> simp [F2Word.sum, Unit4.vec, den, halfDen, Nat.cast_mul] <;> ring
  have he : edgesFrom ((den k,den k + 3) + F2Word.sum [Unit4.negI,Unit4.negI]) [Unit4.one,Unit4.negI] ++
      edgesFrom ((den k,den k + 3) + F2Word.sum [Unit4.negI,Unit4.negI] +
        F2Word.sum [Unit4.one,Unit4.negI] + F2Word.sum (oddGap k)) [Unit4.negI] = physicalList k := by
    rw [hg]
    simp [edgesFrom, Unit4.vec, F2Word.sum, physicalList, edgeA, edgeB, edgeC, Prod.mk_add_mk, Prod.ext_iff]
    omega
  rw [he] at h
  exact h

/-- The exact reverse list occurs on the actual even parent's right/top canonical sides. -/
theorem even_side_sublist (k : ℕ) :
    (ThreeOneOddOrderedDispatch.reverseEdges (physicalList k)).Sublist
      (edgesFrom ((oddQ (exitWord k)).getD 1 0 + F2Word.sum (evenBottom (evenRun k)))
        (evenRight (evenRun k) ++ (evenBottom (evenRun k)).map Unit4.neg)) := by
  have hb : F2Word.sum (evenBottom (evenRun k)) = (den k - 1,0) := by
    rw [(ThreeTwoOddLeftOrderedJ2.parent_words k).1, ThreeTwoOddLeftOrderedJ2.blockWord, sum_rep_one]
    ext <;> simp [den,halfDen,Nat.cast_add,Nat.cast_mul]; ring
  have hc : (oddQ (exitWord k)).getD 1 0 + F2Word.sum (evenBottom (evenRun k)) = (2 * den k - 2,1) := by
    rw [(translated_placements k).2.1,hb]
    ext <;> simp; ring
  rw [hc, even_word]
  have h := two_chunks_pattern (2 * den k - 2,1) [Unit4.i] [Unit4.i] (evenGap k)
    [Unit4.i,Unit4.negOne] ((List.replicate (2 * (k + 1)) Unit4.one).map Unit4.neg)
  have hg : F2Word.sum (evenGap k) = (3 - den k,den k - 3) := by
    rw [evenGap, F2Word_sum_append, F2Word_sum_append, ThreeOneVerticalOrderedJ0.zig_sum]
    ext <;> simp [F2Word.sum, Unit4.vec, den, halfDen, Nat.cast_mul] <;> ring
  have he : edgesFrom ((2 * den k - 2,1) + F2Word.sum [Unit4.i]) [Unit4.i] ++
      edgesFrom ((2 * den k - 2,1) + F2Word.sum [Unit4.i] + F2Word.sum [Unit4.i] +
        F2Word.sum (evenGap k)) [Unit4.i,Unit4.negOne] =
          ThreeOneOddOrderedDispatch.reverseEdges (physicalList k) := by
    rw [hg]
    simp [edgesFrom, Unit4.vec, F2Word.sum, physicalList, edgeA, edgeB, edgeC,
      ThreeOneOddOrderedDispatch.reverseEdges, edgeRev, Prod.mk_add_mk, Prod.ext_iff]
    omega
  rw [he] at h
  exact h

/-- The exact actual ordered interface, including the gap and both parent directions. -/
theorem ordered_physical_interface (k : ℕ) :
    (physicalList k).Sublist
      (edgesFrom ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddRight (oddRun k)))
        ((oddRight (oddRun k)).map Unit4.neg)) ∧
    (ThreeOneOddOrderedDispatch.reverseEdges (physicalList k)).Sublist
      (edgesFrom ((oddQ (exitWord k)).getD 1 0 + F2Word.sum (evenBottom (evenRun k)))
        (evenRight (evenRun k) ++ (evenBottom (evenRun k)).map Unit4.neg)) ∧
    (∀ e, e ∈ physicalList k ↔ e ∈ (oddCells k).boundaryEdges ∧ (e.2,e.1) ∈ (evenCells k).boundaryEdges) := by
  exact ⟨odd_side_sublist k, even_side_sublist k, physical_list_iff k⟩

end FLatticePaper.Tiles.ThreeTwoOddVerticalJ1
