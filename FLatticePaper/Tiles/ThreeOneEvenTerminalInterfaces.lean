import FLatticePaper.Tiles.ThreeOneEvenGrade
import FLatticePaper.Tiles.BaseCellIdentities
import FLatticePaper.Tiles.FixedInterfaceExact
import FLatticePaper.Tiles.SubCriteria
import FLatticePaper.Tiles.WalkCover
import FLatticePaper.Tiles.StandardBaseWords
import FLatticePaper.Tiles.StandardSimple
import FLatticePaper.Tiles.SeamSymm
import FLatticePaper.Tiles.FourWalks
import FLatticePaper.Tiles.ThreeOneOddOrderedDispatch

/-! Physical shared edges of the first three-run even-child vertical contact. -/
namespace FLatticePaper.Tiles.Terra2E29ThreeRunPhysical

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue ThreeOneHorizontal FixedInterfaceExact

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def oddAnchor (k : ℕ) : Site := (evenP (exitWord k)).getD 1 0
def evenAnchor (k : ℕ) : Site := (evenQ (exitWord k)).getD 0 0
def oddCells (k : ℕ) : CellTile := shift (cellTileOf (oddTile (run k))) (oddAnchor k)
def evenCells (k : ℕ) : CellTile := shift (cellTileOf (evenTile (run k))) (evenAnchor k)
def lower (k : ℕ) (t : ℤ) : Site := (denominator k + 1, denominator k + 2 + t)
def upEdge (k : ℕ) (t : ℤ) : Site × Site := (lower k t, lower k t + gI)

/-- The two actual offsets from the printed even-child placement tables. -/
theorem anchors (k : ℕ) :
    oddAnchor k = (1 - denominator k, denominator k + 1) ∧
    evenAnchor k = (2 * denominator k, 2) := by
  constructor
  · simp [oddAnchor, ThreeOneEvenGrade.first_exit_p_offsets]
  · simp [evenAnchor, ThreeOneEvenGrade.first_exit_q_offsets]

theorem denominator_ge (k : ℕ) : 4 ≤ denominator k := by
  dsimp [denominator]
  omega

/-- The actual parent cells are exactly the ladder/stair cells. -/
theorem parent_cells (k : ℕ) :
    cellTileOf (oddTile (run k)) = ladderCells (denominator k) ∧
    cellTileOf (evenTile (run k)) = stairCells (denominator k + 1) := by
  have ho : oddTile (run k) = ladderF (denominator k) :=
    SiteBase.oddTile_rep_three (k + 1) (by omega)
  have he : evenTile (run k) = stairF (denominator k + 1) := by
    dsimp [run, denominator]
    rw [SiteBase.evenTile_rep_three]
    congr 1
  rw [ho, he, BaseCellIdentities.cellTileOf_ladderF _ (denominator_ge k),
    BaseCellIdentities.cellTileOf_stairF _ (by have := denominator_ge k; omega)]
  exact ⟨rfl, rfl⟩

/-- The four local cells deciding both directed boundary predicates. -/
theorem local_cell_tests (k : ℕ) (t : ℤ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((2 * denominator k - 1, 1 + t) : Site) ∈ cellTileOf (oddTile (run k)) ∧
    ((2 * denominator k, 1 + t) : Site) ∉ cellTileOf (oddTile (run k)) ∧
    ((1 - denominator k, denominator k + t) : Site) ∈ cellTileOf (evenTile (run k)) ∧
    ((-denominator k, denominator k + t) : Site) ∉ cellTileOf (evenTile (run k)) := by
  have hd := denominator_ge k
  rw [(parent_cells k).1, (parent_cells k).2,
    mem_ladderCells _ hd, mem_ladderCells _ hd,
    mem_stairCells _ (by omega), mem_stairCells _ (by omega)]
  simp only [ladderInT, stairInT]
  omega

/-- Both upward edges occur physically, with the opposite direction on the even boundary. -/
theorem upward_shared (k : ℕ) (t : ℤ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    upEdge k t ∈ sharedEdges (oddCells k) (evenCells k) := by
  obtain ⟨h1, h2, h3, h4⟩ := local_cell_tests k t ht0 ht1
  have ho : (((2 * denominator k, 1 + t) : Site),
      ((2 * denominator k, 1 + t) : Site) + gI) ∈
      (cellTileOf (oddTile (run k))).boundaryEdges := by
    rw [SubCriteria.north_mem_boundaryEdges_iff]
    simpa [gOne, Prod.mk_sub_mk] using And.intro h1 h2
  have he : (((1 - denominator k, denominator k + t) : Site) + gI,
      ((1 - denominator k, denominator k + t) : Site)) ∈
      (cellTileOf (evenTile (run k))).boundaryEdges := by
    have hs := (WalkCover.south_mem_boundaryEdges_iff (cellTileOf (evenTile (run k)))
      (((1 - denominator k, denominator k + t) : Site) + gI)).2 (by
        simpa [gOne, gI, Prod.mk_add_mk, Prod.mk_sub_mk] using And.intro h3 h4)
    simpa using hs
  change upEdge k t ∈ (oddCells k).boundaryEdges ∧
    ((upEdge k t).2,(upEdge k t).1) ∈ (evenCells k).boundaryEdges
  constructor
  · rw [oddCells, AltItem5.mem_boundaryEdges_shift, (anchors k).1]
    convert ho using 1
    simp [upEdge, lower, gI, Prod.mk_add_mk, Prod.mk_sub_mk]
    omega
  · rw [evenCells, AltItem5.mem_boundaryEdges_shift, (anchors k).2]
    convert he using 1
    simp [upEdge, lower, gI, Prod.mk_add_mk, Prod.mk_sub_mk]
    omega

/-- Every physical shared-edge endpoint is one of the three common sites. -/
theorem shared_endpoints (k : ℕ) (e : Site × Site)
    (he : e ∈ sharedEdges (oddCells k) (evenCells k)) :
    (e.1.1 = denominator k + 1 ∧ denominator k + 2 ≤ e.1.2 ∧ e.1.2 ≤ denominator k + 4) ∧
    (e.2.1 = denominator k + 1 ∧ denominator k + 2 ≤ e.2.2 ∧ e.2.2 ≤ denominator k + 4) := by
  have ho := AltItem5.mem_of_boundaryEdge (oddTile (run k)) (oddAnchor k) e he.1
  have hq := AltItem5.mem_of_boundaryEdge (evenTile (run k)) (evenAnchor k) (e.2,e.1) he.2
  exact ⟨(actual_vertical_overlap k e.1).1 ⟨ho.1, hq.2⟩,
    (actual_vertical_overlap k e.2).1 ⟨ho.2, hq.1⟩⟩

/-- The physical shared edges are precisely the two upward unit edges, for every rung. -/
theorem physical_shared_iff (k : ℕ) (e : Site × Site) :
    e ∈ sharedEdges (oddCells k) (evenCells k) ↔ e = upEdge k 0 ∨ e = upEdge k 1 := by
  constructor
  · intro he
    obtain ⟨⟨x,y⟩,⟨x',y'⟩⟩ := e
    have hpos := shared_endpoints k ((x,y),(x',y')) he
    change (x = denominator k + 1 ∧ denominator k + 2 ≤ y ∧ y ≤ denominator k + 4) ∧
      (x' = denominator k + 1 ∧ denominator k + 2 ≤ y' ∧ y' ≤ denominator k + 4) at hpos
    have hout := boundary_out (oddCells k) (x,y) (x',y') he.1
    rcases hout with ⟨hdir, _, _⟩ | ⟨hdir, _, _⟩ | ⟨hdir, _, _⟩ | ⟨hdir, _, _⟩
    · simp only [gOne, Prod.mk_add_mk, Prod.mk.injEq] at hdir
      omega
    · simp only [gI, Prod.mk_add_mk, Prod.mk.injEq] at hdir
      rcases hpos with ⟨⟨hx, hy0, hy1⟩, ⟨hx', hy'0, hy'1⟩⟩
      have hy : y = denominator k + 2 ∨ y = denominator k + 3 := by omega
      rcases hy with hy | hy
      · left
        simp only [upEdge, lower, gI, Prod.mk_add_mk, Prod.mk.injEq]
        omega
      · right
        simp only [upEdge, lower, gI, Prod.mk_add_mk, Prod.mk.injEq]
        omega
    · simp only [gOne, Prod.mk_sub_mk, Prod.mk.injEq] at hdir
      omega
    · simp only [gI, Prod.mk_sub_mk, Prod.mk.injEq] at hdir
      have ht0 : 0 ≤ y' - (denominator k + 2) := by omega
      have ht1 : y' - (denominator k + 2) ≤ 1 := by omega
      have hup := (upward_shared k (y' - (denominator k + 2)) ht0 ht1).1
      have hnext : ((x', y') : Site) + gI = (x, y) := by
        ext <;> simp [gI, Prod.mk_add_mk] <;> omega
      have hrev : ((x', y'), (x', y') + gI) ∈ (oddCells k).boundaryEdges := by
        rw [hnext]
        convert hup using 1
        simp [upEdge, lower, gI, Prod.mk_add_mk, Prod.ext_iff]
        omega
      have hdown : ((x, y), (x, y) - gI) ∈ (oddCells k).boundaryEdges := by
        have hprev : ((x, y) : Site) - gI = (x', y') := by
          rw [← hnext, add_sub_cancel_right]
        exact hprev.symm ▸ he.1
      have hn := (SubCriteria.north_mem_boundaryEdges_iff (oddCells k) (x', y')).mp hrev
      have hs := (WalkCover.south_mem_boundaryEdges_iff (oddCells k) (x, y)).mp hdown
      exact (hn.2 (by simpa only [← hnext, add_sub_cancel_right] using hs.1)).elim
  · rintro (rfl | rfl)
    · exact upward_shared k 0 (by omega) (by omega)
    · exact upward_shared k 1 (by omega) (by omega)

end FLatticePaper.Tiles.Terra2E29ThreeRunPhysical

/-! Canonical sublists for the uniform first-exit even-child interface. -/
namespace FLatticePaper.Tiles.Terra2E29ThreeRunCanonical

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause StandardBoundary ChildGlue FixedInterfaceExact
open ThreeOneHorizontal ThreeOneOddOrderedDispatch
open Terra2E29ThreeRunPhysical

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def oddBlock (k : ℕ) : List (GInt × GInt) := [upEdge k 0, upEdge k 1]
def oddRightPath (k : ℕ) : List (GInt × GInt) :=
  edgesFrom (oddAnchor k + F2Word.sum (oddBottom (run k))) (oddRight (run k))
def evenLeftPath (k : ℕ) : List (GInt × GInt) :=
  edgesFrom (evenAnchor k + F2Word.sum (evenRight (run k))) ((evenRight (run k)).map Unit4.neg)

/-- Both canonical right words start with two north steps. -/
theorem right_word_prefixes (k : ℕ) :
    (∃ tail, oddRight (run k) = Unit4.i :: Unit4.i :: tail) ∧
    (∃ tail, evenRight (run k) = Unit4.i :: Unit4.i :: tail) := by
  constructor
  · rw [run, StandardBaseWords.oddRight_rep_three, StandardBaseWords.M2_eq,
      StandardBaseWords.shift_mid]
    exact ⟨_, rfl⟩
  · rw [run, StandardBaseWords.evenRight_rep_three, StandardBaseWords.M1_eq,
      StandardBaseWords.shift_mid]
    exact ⟨_, rfl⟩

/-- The actual right and left sides start at the lower and upper common sites. -/
theorem side_anchors (k : ℕ) :
    oddAnchor k + F2Word.sum (oddBottom (run k)) = (denominator k + 1, denominator k + 2) ∧
    evenAnchor k + F2Word.sum (evenRight (run k)) = (denominator k + 1, denominator k + 4) := by
  have hodd : (parentsAt (run k)).current .odd = ⟨1, denominator k⟩ :=
    BaseTileProps.cur_odd_three (k + 1)
  have heven : fracEven (run k) = ⟨1, denominator k + 1⟩ := by
    dsimp [fracEven, run, denominator]
    rw [BaseTileProps.cur_even_three]
    congr 1
  have hsOdd := StandardSimple.sum_oddBottom (run k)
  rw [hodd] at hsOdd
  have hsEven := StandardBoundary.sum_evenRight (run k)
  rw [heven] at hsEven
  unfold almostV₂ at hsEven
  have hsEven' := sub_eq_iff_eq_add.mp hsEven
  rw [(anchors k).1, (anchors k).2, hsOdd, hsEven']
  simp [texV1Odd, texV2, gI, gOne, Prod.ext_iff]
  all_goals omega

/-- The explicit two-edge list is exactly the physical shared-edge set. -/
theorem odd_block_physical (k : ℕ) (e : GInt × GInt) :
    e ∈ oddBlock k ↔ e ∈ sharedEdges (oddCells k) (evenCells k) := by
  rw [physical_shared_iff]
  simp [oddBlock]

/-- The two physical upward edges occur on the actual odd-right boundary walk. -/
theorem odd_block_sublist (k : ℕ) : (oddBlock k).Sublist (oddRightPath k) := by
  obtain ⟨tail, htail⟩ := (right_word_prefixes k).1
  rw [oddRightPath, (side_anchors k).1, htail]
  simp [oddBlock, edgesFrom, upEdge, lower, gI, Unit4.vec, Prod.mk_add_mk, add_assoc]

/-- The opposite two edges occur in the actual even-left boundary walk. -/
theorem even_block_sublist (k : ℕ) : (reverseEdges (oddBlock k)).Sublist (evenLeftPath k) := by
  obtain ⟨tail, htail⟩ := (right_word_prefixes k).2
  rw [evenLeftPath, (side_anchors k).2, htail]
  simp [edgesFrom, reverseEdges, oddBlock, upEdge, lower, edgeRev, gI, Unit4.vec,
    Unit4.neg, Prod.mk_add_mk, add_assoc]

/-- Exact all-rung physical membership and the two actual canonical directed sublists. -/
theorem uniform_canonical_interface (k : ℕ) :
    (∀ e, e ∈ oddBlock k ↔ e ∈ sharedEdges (oddCells k) (evenCells k)) ∧
    (oddBlock k).Sublist (oddRightPath k) ∧
    (reverseEdges (oddBlock k)).Sublist (evenLeftPath k) :=
  ⟨odd_block_physical k, odd_block_sublist k, even_block_sublist k⟩

end FLatticePaper.Tiles.Terra2E29ThreeRunCanonical

/-! Uniform physical and canonical transport to the first-exit half-turn mate. -/
namespace FLatticePaper.Tiles.Terra2E29ThreeRunReflected

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause StandardBoundary SiteStrings ChildGlue FixedInterfaceExact FourWalks
open ThreeOneHorizontal ThreeOneOddOrderedDispatch
open Terra2E29ThreeRunPhysical Terra2E29ThreeRunCanonical

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def childCentre (k : ℕ) : Site := (4, 3 * denominator k + 6)
def targetOddAnchor (k : ℕ) : Site := (evenP (exitWord k)).getD 2 0
def targetEvenAnchor (k : ℕ) : Site := (evenQ (exitWord k)).getD 1 0
def targetOddCells (k : ℕ) : CellTile := shift (cellTileOf (oddTile (run k))) (targetOddAnchor k)
def targetEvenCells (k : ℕ) : CellTile := shift (cellTileOf (evenTile (run k))) (targetEvenAnchor k)

def reflectedBlock (k : ℕ) : List (GInt × GInt) :=
  (Terra2E29ThreeRunCanonical.oddBlock k).map (halfE (childCentre k))
def targetOddLeft (k : ℕ) : List (GInt × GInt) :=
  edgesFrom (targetOddAnchor k + F2Word.sum (oddRight (run k)))
    ((oddRight (run k)).map Unit4.neg)
def targetEvenRight (k : ℕ) : List (GInt × GInt) :=
  edgesFrom (targetEvenAnchor k + F2Word.sum (evenBottom (run k))) (evenRight (run k))

/-- These are the actual P[2] and Q[1] offsets at each first exit. -/
theorem target_anchors (k : ℕ) :
    targetOddAnchor k = (1, denominator k + 3) ∧
    targetEvenAnchor k = (2 - 2 * denominator k, 2 * denominator k + 2) := by
  constructor
  · simp [targetOddAnchor, ThreeOneEvenGrade.first_exit_p_offsets]
  · simp [targetEvenAnchor, ThreeOneEvenGrade.first_exit_q_offsets]

/-- The two actual indexed placement charts share the child half-turn. -/
theorem half_turn_placements (k : ℕ) :
    childCentre k - targetOddAnchor k = halfTurnCentre (oddTile (run k)) + oddAnchor k ∧
    childCentre k - targetEvenAnchor k = halfTurnCentre (evenTile (run k)) + evenAnchor k := by
  exact ⟨ThreeOneEvenGrade.first_exit_p_halfTurn k (⟨1, by decide⟩ : Fin 4),
    ThreeOneEvenGrade.first_exit_q_halfTurn k (⟨0, by decide⟩ : Fin 2)⟩

/-- Exact placed boundary transport using one center equation and parent symmetry. -/
theorem reflected_boundary_iff (T : CellTile) (a b c z : Site)
    (hchart : c - b = z + a)
    (hsym : ∀ e ∈ T.boundaryEdges, halfE z e ∈ T.boundaryEdges) (e : GInt × GInt) :
    halfE c e ∈ CellTile.boundaryEdges (shift T b) ↔ e ∈ CellTile.boundaryEdges (shift T a) := by
  rw [AltItem5.mem_boundaryEdges_shift, AltItem5.mem_boundaryEdges_shift]
  have hz : z = c - b - a := by rw [hchart]; abel
  have hmap : ((halfE c e).1 - b, (halfE c e).2 - b) =
      halfE z (e.1 - a, e.2 - a) := by
    rw [hz]
    apply Prod.ext <;> simp only [halfE] <;> abel
  rw [hmap]
  constructor
  · intro h
    have hh := hsym _ h
    simpa [halfE] using hh
  · intro h
    exact hsym _ h

/-- The physical shared-edge predicates are equivalent under the actual half-turn. -/
theorem reflected_shared_iff (k : ℕ) (e : GInt × GInt) :
    halfE (childCentre k) e ∈ sharedEdges (targetOddCells k) (targetEvenCells k) ↔
      e ∈ sharedEdges (Terra2E29ThreeRunPhysical.oddCells k) (Terra2E29ThreeRunPhysical.evenCells k) := by
  have hp := (half_turn_placements k).1
  have hq := (half_turn_placements k).2
  rw [← HorizontalPair.hP_odd] at hp
  rw [← HorizontalPair.hP_even] at hq
  have hodd := reflected_boundary_iff (cellTileOf (oddTile (run k))) (oddAnchor k)
    (targetOddAnchor k) (childCentre k) _ hp (SeamSymm.symm_odd (run k)) e
  have heven := reflected_boundary_iff (cellTileOf (evenTile (run k))) (evenAnchor k)
    (targetEvenAnchor k) (childCentre k) _ hq (SeamSymm.symm_even (run k)) (e.2,e.1)
  change halfE (childCentre k) e ∈ (targetOddCells k).boundaryEdges ↔
    e ∈ (Terra2E29ThreeRunPhysical.oddCells k).boundaryEdges at hodd
  change halfE (childCentre k) (e.2,e.1) ∈ (targetEvenCells k).boundaryEdges ↔
    (e.2,e.1) ∈ (Terra2E29ThreeRunPhysical.evenCells k).boundaryEdges at heven
  change (halfE (childCentre k) e ∈ (targetOddCells k).boundaryEdges ∧
      ((halfE (childCentre k) e).2,(halfE (childCentre k) e).1) ∈ (targetEvenCells k).boundaryEdges) ↔
    (e ∈ (Terra2E29ThreeRunPhysical.oddCells k).boundaryEdges ∧ (e.2,e.1) ∈ (Terra2E29ThreeRunPhysical.evenCells k).boundaryEdges)
  rw [show ((halfE (childCentre k) e).2,(halfE (childCentre k) e).1) =
      halfE (childCentre k) (e.2,e.1) from rfl, hodd, heven]

/-- The reflected list is exactly the complete physical target interface. -/
theorem mem_reflectedBlock (k : ℕ) (e : GInt × GInt) :
    e ∈ reflectedBlock k ↔ e ∈ sharedEdges (targetOddCells k) (targetEvenCells k) := by
  unfold reflectedBlock
  rw [List.mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact (reflected_shared_iff k f).2 ((odd_block_physical k f).1 hf)
  · intro he
    refine ⟨halfE (childCentre k) e, ?_, by simp [halfE]⟩
    apply (odd_block_physical k _).2
    apply (reflected_shared_iff k _).1
    simpa [halfE] using he

/-- The exact two reflected odd-directed edges. -/
theorem reflected_block_exact (k : ℕ) : reflectedBlock k =
    [((3 - denominator k, 2 * denominator k + 4), (3 - denominator k, 2 * denominator k + 3)),
     ((3 - denominator k, 2 * denominator k + 3), (3 - denominator k, 2 * denominator k + 2))] := by
  simp [reflectedBlock, Terra2E29ThreeRunCanonical.oddBlock, upEdge, lower, halfE,
    childCentre, gI, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.ext_iff]
  all_goals omega

/-- Reflection commutes with reversing list order and edge direction. -/
theorem half_reverse (k : ℕ) (xs : List (GInt × GInt)) :
    (reverseEdges xs).map (halfE (childCentre k)) = reverseEdges (xs.map (halfE (childCentre k))) := by
  simp [reverseEdges, List.map_reverse, List.map_map, Function.comp_def, halfE, edgeRev]

/-- The actual target side starts are the turned source side starts. -/
theorem turned_side_anchors (k : ℕ) :
    childCentre k - (oddAnchor k + F2Word.sum (oddBottom (run k))) =
      targetOddAnchor k + F2Word.sum (oddRight (run k)) ∧
    childCentre k - (evenAnchor k + F2Word.sum (evenRight (run k))) =
      targetEvenAnchor k + F2Word.sum (evenBottom (run k)) := by
  have hp := (half_turn_placements k).1
  have hq := (half_turn_placements k).2
  rw [← HorizontalPair.hP_odd] at hp
  rw [← HorizontalPair.hP_even] at hq
  have hp' := sub_eq_iff_eq_add.mp hp
  have hq' := sub_eq_iff_eq_add.mp hq
  constructor
  · rw [hp']
    abel
  · rw [hq']
    abel

/-- The literal starts of the target odd-left and even-right side words. -/
theorem target_side_anchors (k : ℕ) :
    targetOddAnchor k + F2Word.sum (oddRight (run k)) =
      (3 - denominator k, 2 * denominator k + 4) ∧
    targetEvenAnchor k + F2Word.sum (evenBottom (run k)) =
      (3 - denominator k, 2 * denominator k + 2) := by
  rw [← (turned_side_anchors k).1, ← (turned_side_anchors k).2,
    (side_anchors k).1, (side_anchors k).2]
  simp [childCentre, Prod.ext_iff]
  all_goals omega

/-- The mapped odd list is a sublist of the actual target odd-left walk. -/
theorem reflected_on_odd_left (k : ℕ) : (reflectedBlock k).Sublist (targetOddLeft k) := by
  have hm := (odd_block_sublist k).map (halfE (childCentre k))
  change (reflectedBlock k).Sublist ((edgesFrom (oddAnchor k + F2Word.sum (oddBottom (run k)))
    (oddRight (run k))).map (halfE (childCentre k))) at hm
  rw [← FourWalks.edgesFrom_neg_half, (turned_side_anchors k).1] at hm
  exact hm

/-- The reversed mapped list is a sublist of the actual target even-right walk. -/
theorem reflected_reverse_on_even_right (k : ℕ) :
    (reverseEdges (reflectedBlock k)).Sublist (targetEvenRight k) := by
  have hm := (even_block_sublist k).map (halfE (childCentre k))
  change ((reverseEdges (Terra2E29ThreeRunCanonical.oddBlock k)).map (halfE (childCentre k))).Sublist
    ((edgesFrom (evenAnchor k + F2Word.sum (evenRight (run k)))
      ((evenRight (run k)).map Unit4.neg)).map (halfE (childCentre k))) at hm
  rw [half_reverse, ← FourWalks.edgesFrom_neg_half, (turned_side_anchors k).2] at hm
  simp only [List.map_map, Function.comp_def, Unit4.neg_neg', List.map_id'] at hm
  exact hm

/-- Exact physical membership and both actual canonical sublists for every first-exit mate. -/
theorem uniform_reflected_interface (k : ℕ) :
    targetOddAnchor k = (1, denominator k + 3) ∧
    targetEvenAnchor k = (2 - 2 * denominator k, 2 * denominator k + 2) ∧
    (∀ e, e ∈ reflectedBlock k ↔ e ∈ sharedEdges (targetOddCells k) (targetEvenCells k)) ∧
    (reflectedBlock k).Sublist (targetOddLeft k) ∧
    (reverseEdges (reflectedBlock k)).Sublist (targetEvenRight k) :=
  ⟨(target_anchors k).1, (target_anchors k).2, mem_reflectedBlock k,
    reflected_on_odd_left k, reflected_reverse_on_even_right k⟩

end FLatticePaper.Tiles.Terra2E29ThreeRunReflected
