import FLatticePaper.Tiles.TwoOneRightOrderedJ3
import FLatticePaper.Tiles.TwoOneVerticalReflectedJ1

/-! The child-half-turn mate P[2]/Q[1] of the swapped right contact. -/
namespace FLatticePaper.Tiles.TwoOneRightReflectedJ0
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak JointRot
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeOneHorizontal
open StandardBoundary StackedPaths BoundaryWalks FourWalks TwoOneOrderedPhysicalJ1

abbrev childCentre := TwoOneVerticalReflectedJ1.childCentre

def oddCells (k : ℕ) : CellTile := TwoOneVerticalOrderedJ0.targetOddCells k
def evenCells (k : ℕ) : CellTile := TwoOneVerticalReflectedJ1.evenCells k

/-- The actual placements and their simultaneous child half-turn chart. -/
theorem reflected_placements (k : ℕ) :
    (evenP (twoExit k)).getD 2 0 = (denominator k - 1,3 * denominator k - 1) ∧
    (evenQ (twoExit k)).getD 1 0 = (-2,2 * denominator k + 2) ∧
    childCentre k - (evenP (twoExit k)).getD 2 0 =
      halfTurnCentre (oddTile (swapW (run k))) + (evenP (twoExit k)).getD 1 0 ∧
    childCentre k - (evenQ (twoExit k)).getD 1 0 =
      halfTurnCentre (evenTile (swapW (run k))) + (evenQ (twoExit k)).getD 0 0 := by
  have h := (TwoOneVerticalReflectedJ1.reflected_placements k).2.2.1
  refine ⟨(TwoOneVerticalOrderedJ0.literal_placements k).1,
    (TwoOneVerticalReflectedJ1.reflected_placements k).2.1, ?_,
    (TwoOneVerticalReflectedJ1.reflected_placements k).2.2.2⟩
  have hh := sub_eq_iff_eq_add.mp h
  change childCentre k = _ at hh
  rw [hh]
  abel

/-- Both actual target boundaries are transported by the same child half-turn. -/
theorem reflected_boundary_charts (k : ℕ) (e : GInt × GInt) :
    (halfE (childCentre k) e ∈ (oddCells k).boundaryEdges ↔
      e ∈ (TwoOneRightOrderedJ3.targetOddCells k).boundaryEdges) ∧
    (halfE (childCentre k) e ∈ (evenCells k).boundaryEdges ↔
      e ∈ (TwoOneRightOrderedJ3.targetEvenCells k).boundaryEdges) := by
  constructor
  · have h := (TwoOneVerticalReflectedJ1.reflected_boundary_charts k (halfE (childCentre k) e)).1
    have hi : halfE (childCentre k) (halfE (childCentre k) e) = e := by simp [halfE]
    rw [hi] at h
    exact h.symm
  · exact (TwoOneVerticalReflectedJ1.reflected_boundary_charts k e).2

def oddBlock (k : ℕ) : List (GInt × GInt) :=
  (TwoOneRightOrderedJ3.oddBlock k).map (halfE (childCentre k))
def evenBlock (k : ℕ) : List (GInt × GInt) :=
  (TwoOneRightOrderedJ3.evenBlock k).map (halfE (childCentre k))

/-- Opposite directions reverse the entire order as well as each edge. -/
theorem opposite_block_order (k : ℕ) :
    evenBlock k = ThreeOneOddOrderedDispatch.reverseEdges (oddBlock k) := by
  simp [evenBlock, oddBlock, TwoOneRightOrderedJ3.evenBlock,
    ThreeOneOddOrderedDispatch.reverseEdges, List.map_map,
    Function.comp_def, edgeRev, halfE]

/-- Complete physical shared edges in the odd-copy direction. -/
theorem odd_block_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ oddBlock k ↔ e ∈ (oddCells k).boundaryEdges ∧ edgeRev e ∈ (evenCells k).boundaryEdges := by
  let pre := halfE (childCentre k) e
  have hpre : halfE (childCentre k) pre = e := by simp [pre,halfE]
  rw [← hpre, (reflected_boundary_charts k pre).1]
  have hrev : edgeRev (halfE (childCentre k) pre) = halfE (childCentre k) (edgeRev pre) := rfl
  rw [hrev, (reflected_boundary_charts k (edgeRev pre)).2]
  rw [← TwoOneRightOrderedJ3.odd_block_iff]
  unfold oddBlock
  rw [List.mem_map]
  constructor
  · rintro ⟨a,ha,h⟩
    have hi : Function.Injective (halfE (childCentre k)) := by
      intro x y he
      have hh := congrArg (halfE (childCentre k)) he
      simpa [halfE] using hh
    exact hi h ▸ ha
  · intro h
    exact ⟨pre,h,rfl⟩

theorem even_block_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ evenBlock k ↔ e ∈ (evenCells k).boundaryEdges ∧ edgeRev e ∈ (oddCells k).boundaryEdges := by
  rw [opposite_block_order, ThreeOneOddOrderedDispatch.mem_reverseEdges, odd_block_iff]
  simp only [edgeRev, Prod.mk.eta, and_comm]

/-- Both transported lists embed in the actual canonical target side paths. -/
theorem canonical_sublists (k : ℕ) :
    (oddBlock k).Sublist
      (edgesFrom ((evenP (twoExit k)).getD  2 0 + F2Word.sum (oddRight (swapW (run k))))
        ((oddRight (swapW (run k))).map Unit4.neg)) ∧
    (evenBlock k).Sublist
      (edgesFrom ((evenQ (twoExit k)).getD 1 0 + F2Word.sum (evenBottom (swapW (run k))))
        (evenRight (swapW (run k)))) := by
  have hp : childCentre k - ((evenP (twoExit k)).getD 1 0 +
      F2Word.sum (oddBottom (swapW (run k)))) =
      (evenP (twoExit k)).getD 2 0 + F2Word.sum (oddRight (swapW (run k))) := by
    have h := (reflected_placements k).2.2.1
    rw [← HorizontalPair.hP_odd] at h
    have hh := sub_eq_iff_eq_add.mp h
    rw [hh]
    abel
  have hq : childCentre k - ((evenQ (twoExit k)).getD 0 0 +
      F2Word.sum (evenRight (swapW (run k)))) =
      (evenQ (twoExit k)).getD 1 0 + F2Word.sum (evenBottom (swapW (run k))) := by
    have h := (reflected_placements k).2.2.2
    rw [← HorizontalPair.hP_even] at h
    have hh := sub_eq_iff_eq_add.mp h
    rw [hh]
    abel
  constructor
  · rw [← hp, FourWalks.edgesFrom_neg_half]
    exact (TwoOneRightOrderedJ3.canonical_sublists k).1.map _
  · rw [← hq]
    have h := (TwoOneRightOrderedJ3.canonical_sublists k).2.map (halfE (childCentre k))
    rw [← FourWalks.edgesFrom_neg_half] at h
    simpa [evenBlock, List.map_map, Function.comp_def, Unit4.neg_neg'] using h

/-- Exact complete odd-directed interval, in descending order along the list. -/
theorem odd_block_interval (k : ℕ) (e : GInt × GInt) :
    e ∈ oddBlock k ↔ ∃ y : ℤ, 3 * denominator k ≤ y ∧ y ≤ 4 * denominator k - 2 ∧
      e = (((denominator k - 1,y + 1),(denominator k - 1,y)) : GInt × GInt) := by
  have ht (y : ℤ) :
      halfE (childCentre k) (((denominator k + 1,y),(denominator k + 1,y + 1)) : GInt × GInt) =
        (((denominator k - 1,6 * denominator k - y),
          (denominator k - 1,6 * denominator k - y - 1)) : GInt × GInt) := by
    ext <;> simp [halfE, childCentre, TwoOneVerticalReflectedJ1.childCentre,
      TwoOneReflectedPhysicalJ1.targetCentre] <;> ring
  rw [oddBlock,List.mem_map]
  constructor
  · rintro ⟨a,ha,h⟩
    obtain ⟨y,hy,hy',rfl⟩ := (TwoOneRightOrderedJ3.odd_block_interval k a).1 ha
    refine ⟨6 * denominator k - y - 1,by omega,by omega,?_⟩
    rw [ht] at h
    have hh : 6 * denominator k - y - 1 + 1 = 6 * denominator k - y := by omega
    rw [hh]
    exact h.symm
  · rintro ⟨y,hy,hy',rfl⟩
    let x : ℤ := 6 * denominator k - y - 1
    refine ⟨(((denominator k + 1,x),(denominator k + 1,x + 1)) : GInt × GInt),?_,?_⟩
    · apply (TwoOneRightOrderedJ3.odd_block_interval k _).2
      exact ⟨x,by dsimp [x]; omega,by dsimp [x]; omega,rfl⟩
    · rw [ht]
      dsimp [x]
      congr 2 <;> omega

/-- Complete directed membership, order, and both actual canonical side embeddings. -/
theorem ordered_physical_interface (k : ℕ) :
    (oddBlock k).Sublist
      (edgesFrom ((evenP (twoExit k)).getD 2 0 + F2Word.sum (oddRight (swapW (run k))))
        ((oddRight (swapW (run k))).map Unit4.neg)) ∧
    (evenBlock k).Sublist
      (edgesFrom ((evenQ (twoExit k)).getD 1 0 + F2Word.sum (evenBottom (swapW (run k))))
        (evenRight (swapW (run k)))) ∧
    evenBlock k = ThreeOneOddOrderedDispatch.reverseEdges (oddBlock k) ∧
    (∀ e, e ∈ oddBlock k ↔ e ∈ (oddCells k).boundaryEdges ∧ edgeRev e ∈ (evenCells k).boundaryEdges) ∧
    (∀ e, e ∈ evenBlock k ↔ e ∈ (evenCells k).boundaryEdges ∧ edgeRev e ∈ (oddCells k).boundaryEdges) := by
  exact ⟨(canonical_sublists k).1,(canonical_sublists k).2,opposite_block_order k,
    odd_block_iff k,even_block_iff k⟩

theorem zero_case :
    (evenP (twoExit 0)).getD 2 0 = (3,11) ∧ (evenQ (twoExit 0)).getD 1 0 = (-2,10) ∧
    oddBlock 0 = [(((3,15),(3,14)) : GInt × GInt), ((3,14),(3,13)), ((3,13),(3,12))] := by
  refine ⟨?_,?_,?_⟩
  · simpa [denominator] using (reflected_placements 0).1
  · simpa [denominator] using (reflected_placements 0).2.1
  · rw [oddBlock,TwoOneRightOrderedJ3.zero_case.2.2]
    norm_num [halfE,childCentre,TwoOneVerticalReflectedJ1.childCentre,
      TwoOneReflectedPhysicalJ1.targetCentre,denominator]

end FLatticePaper.Tiles.TwoOneRightReflectedJ0
