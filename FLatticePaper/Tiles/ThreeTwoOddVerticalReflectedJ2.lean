import FLatticePaper.Tiles.ThreeTwoOddVerticalJ1

/-! The actual child-half-turn mate P[1]/Q[2] of the second-exit vertical mixed row. -/
namespace FLatticePaper.Tiles.ThreeTwoOddVerticalReflectedJ2
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeTwoEven
open StandardBoundary StackedPaths BoundaryWalks FourWalks

/-- The checked second-exit child half-turn centre. -/
def childCentre (k : ℕ) : Site := ThreeTwoOddLeftReflectedJ1.childCentre k

/-- Literal target offsets and the two simultaneous half-turn placement charts. -/
theorem reflected_placements (k : ℕ) :
    (oddP (exitWord k)).getD 1 0 = (2 - den k, den k) ∧
    (oddQ (exitWord k)).getD 2 0 = (den k + 1, den k + 3) ∧
    childCentre k - (oddP (exitWord k)).getD 1 0 =
      halfTurnCentre (oddTile (oddRun k)) + (oddP (exitWord k)).getD 0 0 ∧
    childCentre k - (oddQ (exitWord k)).getD 2 0 =
      halfTurnCentre (evenTile (evenRun k)) + (oddQ (exitWord k)).getD 1 0 := by
  have h := ThreeTwoOddLeftReflectedJ1.reflected_placements k
  refine ⟨h.1, (ThreeTwoOddLeftOrderedJ2.actual_offsets k).2, h.2.2.1, ?_⟩
  have he := h.2.2.2
  change childCentre k - (oddQ (exitWord k)).getD 1 0 = _ at he
  have hh := sub_eq_iff_eq_add.mp he
  rw [hh]
  abel

/-- The actual P[1] and Q[2] placed parent cell tiles. -/
def oddCells (k : ℕ) : CellTile :=
  shift (cellTileOf (oddTile (oddRun k))) ((oddP (exitWord k)).getD 1 0)
def evenCells (k : ℕ) : CellTile :=
  shift (cellTileOf (evenTile (evenRun k))) ((oddQ (exitWord k)).getD 2 0)

/-- Each actual target boundary is exactly the turn of the corresponding source boundary. -/
theorem reflected_boundary_charts (k : ℕ) (e : GInt × GInt) :
    (halfE (childCentre k) e ∈ (oddCells k).boundaryEdges ↔
      e ∈ (ThreeTwoOddVerticalJ1.oddCells k).boundaryEdges) ∧
    (halfE (childCentre k) e ∈ (evenCells k).boundaryEdges ↔
      e ∈ (ThreeTwoOddVerticalJ1.evenCells k).boundaryEdges) := by
  constructor
  · exact (ThreeTwoOddLeftReflectedJ1.reflected_boundary_charts k e).1
  · have h := (ThreeTwoOddLeftReflectedJ1.reflected_boundary_charts k (halfE (childCentre k) e)).2
    change (halfE (childCentre k) (halfE (childCentre k) e) ∈
      (ThreeTwoOddVerticalJ1.evenCells k).boundaryEdges ↔
      halfE (childCentre k) e ∈ (evenCells k).boundaryEdges) at h
    have hi : halfE (childCentre k) (halfE (childCentre k) e) = e := by simp [halfE]
    rw [hi] at h
    exact h.symm

/-- The exact source odd-boundary list after the actual child half-turn. -/
def oddBlock (k : ℕ) : List (GInt × GInt) :=
  (ThreeTwoOddVerticalJ1.physicalList k).map (halfE (childCentre k))

/-- The source even-boundary list after the same half-turn. -/
def evenBlock (k : ℕ) : List (GInt × GInt) :=
  (ThreeOneOddOrderedDispatch.reverseEdges (ThreeTwoOddVerticalJ1.physicalList k)).map (halfE (childCentre k))

/-- The two directed boundary lists reverse both the order and the edge endpoints. -/
theorem opposite_block_order (k : ℕ) :
    evenBlock k = ThreeOneOddOrderedDispatch.reverseEdges (oddBlock k) := by
  simp [evenBlock, oddBlock, ThreeOneOddOrderedDispatch.reverseEdges, List.map_map,
    Function.comp_def, edgeRev, halfE]

/-- Exact complete physical membership of the reflected odd-boundary list. -/
theorem odd_block_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ oddBlock k ↔ e ∈ (oddCells k).boundaryEdges ∧
      (e.2,e.1) ∈ (evenCells k).boundaryEdges := by
  let pre := halfE (childCentre k) e
  have hpre : halfE (childCentre k) pre = e := by simp [pre, halfE]
  rw [← hpre, (reflected_boundary_charts k pre).1]
  have hrev : ((halfE (childCentre k) pre).2,(halfE (childCentre k) pre).1) =
      halfE (childCentre k) (pre.2,pre.1) := rfl
  rw [hrev, (reflected_boundary_charts k (pre.2,pre.1)).2]
  rw [← ThreeTwoOddVerticalJ1.physical_list_iff]
  unfold oddBlock
  rw [List.mem_map]
  constructor
  · rintro ⟨a,ha,h⟩
    have hinj : Function.Injective (halfE (childCentre k)) := by
      intro x y he
      have hh := congrArg (halfE (childCentre k)) he
      simpa [halfE] using hh
    exact hinj h ▸ ha
  · intro h
    exact ⟨pre,h,rfl⟩

/-- Exact complete physical membership in the even-boundary direction. -/
theorem even_block_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ evenBlock k ↔ e ∈ (evenCells k).boundaryEdges ∧
      (e.2,e.1) ∈ (oddCells k).boundaryEdges := by
  rw [opposite_block_order, ThreeOneOddOrderedDispatch.mem_reverseEdges, odd_block_iff]
  simp only [Prod.mk.eta, and_comm]

/-- Both actual canonical target side walks contain the complete directed lists. -/
theorem canonical_side_sublists (k : ℕ) :
    (oddBlock k).Sublist
      (edgesFrom ((oddP (exitWord k)).getD 1 0 + F2Word.sum (oddBottom (oddRun k)))
        (oddRight (oddRun k))) ∧
    (evenBlock k).Sublist
      (edgesFrom ((oddQ (exitWord k)).getD 2 0 + F2Word.sum (evenRight (evenRun k)))
        ((evenRight (evenRun k)).map Unit4.neg ++ evenBottom (evenRun k))) := by
  have hp : childCentre k - ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddRight (oddRun k))) =
      (oddP (exitWord k)).getD 1 0 + F2Word.sum (oddBottom (oddRun k)) := by
    have h := (reflected_placements k).2.2.1
    rw [← HorizontalPair.hP_odd] at h
    have hh := sub_eq_iff_eq_add.mp h
    rw [hh]
    abel
  have hq : childCentre k - ((oddQ (exitWord k)).getD 1 0 + F2Word.sum (evenBottom (evenRun k))) =
      (oddQ (exitWord k)).getD 2 0 + F2Word.sum (evenRight (evenRun k)) := by
    have h := (reflected_placements k).2.2.2
    rw [← HorizontalPair.hP_even] at h
    have hh := sub_eq_iff_eq_add.mp h
    rw [hh]
    abel
  constructor
  · rw [← hp]
    have h := (ThreeTwoOddVerticalJ1.odd_side_sublist k).map (halfE (childCentre k))
    rw [← FourWalks.edgesFrom_neg_half] at h
    simp only [List.map_map, Function.comp_def, Unit4.neg_neg'] at h
    change (oddBlock k).Sublist (edgesFrom
      (childCentre k - ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddRight (oddRun k))))
        ((oddRight (oddRun k)).map id)) at h
    rw [List.map_id] at h
    exact h
  · rw [← hq]
    have h := (ThreeTwoOddVerticalJ1.even_side_sublist k).map (halfE (childCentre k))
    rw [← FourWalks.edgesFrom_neg_half] at h
    simpa [evenBlock, List.map_append, List.map_map, Function.comp_def, Unit4.neg_neg'] using h

/-- Literal ordered reflected edges, preserving the gap between components. -/
theorem odd_block_literal (k : ℕ) :
    oddBlock k = [(((den k + 2,den k + 3),(den k + 1,den k + 3)) : GInt × GInt),
      ((den k + 1,den k + 3),(den k + 1,den k + 4)),
      ((4,2 * den k + 1),(4,2 * den k + 2))] := by
  simp [oddBlock, ThreeTwoOddVerticalJ1.physicalList, ThreeTwoOddVerticalJ1.edgeC,
    ThreeTwoOddVerticalJ1.edgeB, ThreeTwoOddVerticalJ1.edgeA, halfE, childCentre,
    ThreeTwoOddLeftReflectedJ1.childCentre, Prod.mk_sub_mk, Prod.ext_iff]
  omega

/-- Complete physical iff, opposite order, and both actual canonical side sublists. -/
theorem ordered_physical_interface (k : ℕ) :
    (oddBlock k).Sublist
      (edgesFrom ((oddP (exitWord k)).getD 1 0 + F2Word.sum (oddBottom (oddRun k)))
        (oddRight (oddRun k))) ∧
    (evenBlock k).Sublist
      (edgesFrom ((oddQ (exitWord k)).getD 2 0 + F2Word.sum (evenRight (evenRun k)))
        ((evenRight (evenRun k)).map Unit4.neg ++ evenBottom (evenRun k))) ∧
    evenBlock k = ThreeOneOddOrderedDispatch.reverseEdges (oddBlock k) ∧
    (∀ e, e ∈ oddBlock k ↔ e ∈ (oddCells k).boundaryEdges ∧ (e.2,e.1) ∈ (evenCells k).boundaryEdges) ∧
    (∀ e, e ∈ evenBlock k ↔ e ∈ (evenCells k).boundaryEdges ∧ (e.2,e.1) ∈ (oddCells k).boundaryEdges) := by
  exact ⟨(canonical_side_sublists k).1, (canonical_side_sublists k).2, opposite_block_order k,
    odd_block_iff k, even_block_iff k⟩

/-- Both actual registers, target offsets, and exact ordered components at k=0. -/
theorem zero_case : oddRun 0 = [Digit.three] ∧ evenRun 0 = [] ∧
    (oddP (exitWord 0)).getD 1 0 = (-2,4) ∧ (oddQ (exitWord 0)).getD 2 0 = (5,7) ∧
    oddBlock 0 = [(((6,7),(5,7)) : GInt × GInt), ((5,7),(5,8)), ((4,9),(4,10))] := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · simpa [den,halfDen] using (reflected_placements 0).1
  · simpa [den,halfDen] using (reflected_placements 0).2.1
  · simpa [den,halfDen] using odd_block_literal 0

end FLatticePaper.Tiles.ThreeTwoOddVerticalReflectedJ2
