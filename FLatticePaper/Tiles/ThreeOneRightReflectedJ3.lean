import FLatticePaper.Tiles.ThreeOneRightBoundaryJ3

/-! The actual child-half-turn mate P[1]/Q[0] of the first-exit right contact. -/
namespace FLatticePaper.Tiles.ThreeOneRightReflectedJ3
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeOneHorizontal
open StandardBoundary StackedPaths BoundaryWalks FourWalks

/-- The established first-exit child half-turn centre. -/
def childCentre (k : ℕ) : Site := ThreeOneVerticalReflectedJ0.childCentre k

/-- The actual target offsets and both literal source-to-target placement charts. -/
theorem reflected_placements (k : ℕ) :
    (oddP (exitWord k)).getD 1 0 = (denominator k + 2, denominator k + 4) ∧
    (oddQ (exitWord k)).getD 0 0 = (2 * denominator k, 2) ∧
    childCentre k - (oddP (exitWord k)).getD 1 0 =
      halfTurnCentre (oddTile (run k)) + (oddP (exitWord k)).getD 0 0 ∧
    childCentre k - (oddQ (exitWord k)).getD 0 0 =
      halfTurnCentre (evenTile (run k)) + (oddQ (exitWord k)).getD 3 0 := by
  have h := ThreeOneVerticalReflectedJ0.reflected_placements k
  refine ⟨h.1, (ThreeOneVerticalPhysicalJ0.actual_offsets k).2, h.2.2.1, ?_⟩
  have he := h.2.2.2
  change childCentre k - (oddQ (exitWord k)).getD 3 0 = _ at he
  have hh := sub_eq_iff_eq_add.mp he
  rw [hh]
  abel

/-- The actual P[1] odd and Q[0] even placed cell tiles. -/
def oddCells (k : ℕ) : CellTile :=
  shift (cellTileOf (oddTile (run k))) ((oddP (exitWord k)).getD 1 0)

def evenCells (k : ℕ) : CellTile :=
  shift (cellTileOf (evenTile (run k))) ((oddQ (exitWord k)).getD 0 0)

/-- Exact transport of each of the two placed physical boundaries. -/
theorem reflected_boundary_charts (k : ℕ) (e : GInt × GInt) :
    (halfE (childCentre k) e ∈ (oddCells k).boundaryEdges ↔
      e ∈ (ThreeOneRightOrderedJ3.oddCells k).boundaryEdges) ∧
    (halfE (childCentre k) e ∈ (evenCells k).boundaryEdges ↔
      e ∈ (ThreeOneRightOrderedJ3.evenCells k).boundaryEdges) := by
  constructor
  · exact (ThreeOneVerticalReflectedJ0.reflected_boundary_charts k e).1
  · have h := (ThreeOneVerticalReflectedJ0.reflected_boundary_charts k (halfE (childCentre k) e)).2
    change (halfE (childCentre k) (halfE (childCentre k) e) ∈
      (ThreeOneRightOrderedJ3.evenCells k).boundaryEdges ↔
      halfE (childCentre k) e ∈ (evenCells k).boundaryEdges) at h
    have hi : halfE (childCentre k) (halfE (childCentre k) e) = e := by simp [halfE]
    rw [hi] at h
    change (e ∈ (ThreeOneRightOrderedJ3.evenCells k).boundaryEdges ↔
      halfE (childCentre k) e ∈ (evenCells k).boundaryEdges) at h
    exact h.symm

/-- The exact half-turn image in the even-boundary direction. -/
def evenBlock (k : ℕ) : List (GInt × GInt) :=
  (ThreeOneRightOrderedJ3.physicalBlock k).map (halfE (childCentre k))

/-- The exact half-turn image in the odd-boundary direction. -/
def oddBlock (k : ℕ) : List (GInt × GInt) :=
  (ThreeOneRightBoundaryJ3.oddBlock k).map (halfE (childCentre k))

/-- The two actual boundary directions reverse both edge order and endpoints. -/
theorem opposite_block_order (k : ℕ) :
    oddBlock k = ((evenBlock k).reverse).map edgeRev := by
  simp [oddBlock, evenBlock, ThreeOneRightBoundaryJ3.oddBlock, List.map_map,
    Function.comp_def, edgeRev, halfE]

/-- The mapped even-directed list is the complete physical interface. -/
theorem even_block_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ evenBlock k ↔ e ∈ (evenCells k).boundaryEdges ∧
      (e.2, e.1) ∈ (oddCells k).boundaryEdges := by
  let pre := halfE (childCentre k) e
  have hpre : halfE (childCentre k) pre = e := by simp [pre, halfE]
  rw [← hpre, (reflected_boundary_charts k pre).2]
  have hrev : ((halfE (childCentre k) pre).2, (halfE (childCentre k) pre).1) =
      halfE (childCentre k) (pre.2, pre.1) := rfl
  rw [hrev, (reflected_boundary_charts k (pre.2, pre.1)).1]
  rw [and_comm, ← ThreeOneRightOrderedJ3.block_physical_iff]
  unfold evenBlock
  rw [List.mem_map]
  constructor
  · rintro ⟨a, ha, h⟩
    have hinj : Function.Injective (halfE (childCentre k)) := by
      intro x y he
      have hh := congrArg (halfE (childCentre k)) he
      simpa [halfE] using hh
    exact hinj h ▸ ha
  · intro h
    exact ⟨pre, h, rfl⟩

/-- The reverse ordered image is the complete interface in odd-boundary direction. -/
theorem odd_block_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ oddBlock k ↔ e ∈ (oddCells k).boundaryEdges ∧
      (e.2, e.1) ∈ (evenCells k).boundaryEdges := by
  cases e with
  | mk a b =>
    constructor
    · intro hm
      rw [opposite_block_order] at hm
      obtain ⟨f, hf, he⟩ := List.mem_map.mp hm
      have hf' := (even_block_iff k f).1 (List.mem_reverse.mp hf)
      cases f with
      | mk x y =>
        simp only [edgeRev, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨hf'.2, hf'.1⟩
    · intro h
      rw [opposite_block_order]
      apply List.mem_map.mpr
      refine ⟨(b,a), List.mem_reverse.mpr ?_, rfl⟩
      exact (even_block_iff k (b,a)).2 ⟨h.2, h.1⟩

/-- Both transported lists embed in the actual canonical directed side walks. -/
theorem canonical_side_sublists (k : ℕ) :
    (evenBlock k).Sublist
      (edgesFrom ((oddQ (exitWord k)).getD 0 0 +
        (F2Word.sum (evenBottom (run k)) + F2Word.sum (evenRight (run k))))
        ((evenBottom (run k)).map Unit4.neg)) ∧
    (oddBlock k).Sublist
      (edgesFrom ((oddP (exitWord k)).getD 1 0) (oddBottom (run k))) := by
  have hp : childCentre k - ((oddP (exitWord k)).getD 0 0 +
      F2Word.sum (oddBottom (run k)) + F2Word.sum (oddRight (run k))) =
      (oddP (exitWord k)).getD 1 0 := by
    have h := (reflected_placements k).2.2.1
    rw [← HorizontalPair.hP_odd] at h
    have hh := sub_eq_iff_eq_add.mp h
    rw [hh]
    abel
  have hq : childCentre k - (oddQ (exitWord k)).getD 3 0 =
      (oddQ (exitWord k)).getD 0 0 +
        (F2Word.sum (evenBottom (run k)) + F2Word.sum (evenRight (run k))) := by
    have h := (ThreeOneVerticalReflectedJ0.reflected_placements k).2.2.2
    change childCentre k - (oddQ (exitWord k)).getD 3 0 = _ at h
    rw [← HorizontalPair.hP_even] at h
    have hh := sub_eq_iff_eq_add.mp h
    rw [hh]
    abel
  constructor
  · rw [← hq, FourWalks.edgesFrom_neg_half]
    exact (ThreeOneRightBoundaryJ3.directed_canonical_interface k).1.map _
  · rw [← hp]
    have h := (ThreeOneRightBoundaryJ3.odd_canonical_sublist k).map (halfE (childCentre k))
    rw [← FourWalks.edgesFrom_neg_half] at h
    simp only [List.map_map, Function.comp_def, Unit4.neg_neg'] at h
    change (oddBlock k).Sublist (edgesFrom
      (childCentre k - ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddBottom (run k)) +
        F2Word.sum (oddRight (run k)))) ((oddBottom (run k)).map id)) at h
    rw [List.map_id] at h
    exact h

/-- The actual oriented paths and complete opposite-directed physical interfaces. -/
theorem directed_canonical_interface (k : ℕ) :
    (evenBlock k).Sublist
      (edgesFrom ((oddQ (exitWord k)).getD 0 0 +
        (F2Word.sum (evenBottom (run k)) + F2Word.sum (evenRight (run k))))
        ((evenBottom (run k)).map Unit4.neg)) ∧
    (oddBlock k).Sublist (edgesFrom ((oddP (exitWord k)).getD 1 0) (oddBottom (run k))) ∧
    (∀ e, e ∈ evenBlock k ↔ e ∈ (evenCells k).boundaryEdges ∧
      (e.2, e.1) ∈ (oddCells k).boundaryEdges) ∧
    (∀ e, e ∈ oddBlock k ↔ e ∈ (oddCells k).boundaryEdges ∧
      (e.2, e.1) ∈ (evenCells k).boundaryEdges) := by
  exact ⟨(canonical_side_sublists k).1, (canonical_side_sublists k).2, even_block_iff k, odd_block_iff k⟩

/-- Actual placements and both oriented edge lists at the smallest run. -/
theorem zero_case :
    (oddP (exitWord 0)).getD 1 0 = (6, 8) ∧ (oddQ (exitWord 0)).getD 0 0 = (8, 2) ∧
    evenBlock 0 = [(((9,8),(8,8)) : GInt × GInt), ((8,8),(7,8)), ((7,8),(6,8))] ∧
    oddBlock 0 = [(((6,8),(7,8)) : GInt × GInt), ((7,8),(8,8)), ((8,8),(9,8))] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [denominator] using (reflected_placements 0).1
  · simpa [denominator] using (reflected_placements 0).2.1
  · rw [evenBlock, ThreeOneRightOrderedJ3.zero_case.2.2]
    norm_num [halfE, childCentre, ThreeOneVerticalReflectedJ0.childCentre,
      ThreeOneReflectedPhysicalJ1.childCentre, denominator]
  · rw [oddBlock, ThreeOneRightBoundaryJ3.zero_case]
    norm_num [halfE, childCentre, ThreeOneVerticalReflectedJ0.childCentre,
      ThreeOneReflectedPhysicalJ1.childCentre, denominator]

end FLatticePaper.Tiles.ThreeOneRightReflectedJ3
