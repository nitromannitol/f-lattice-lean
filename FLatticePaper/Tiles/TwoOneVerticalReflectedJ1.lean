import FLatticePaper.Tiles.TwoOneVerticalOrderedJ0
import FLatticePaper.Tiles.TwoOneReflectedPhysicalJ1
import FLatticePaper.Tiles.ThreeOneVerticalReflectedJ0

/-! The actual child-half-turn mate P[1]/Q[1] of the first swapped vertical contact. -/
namespace FLatticePaper.Tiles.TwoOneVerticalReflectedJ1
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak JointRot
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeOneHorizontal
open StandardBoundary StackedPaths BoundaryWalks FourWalks
open TwoOneOrderedPhysicalJ1

/-- The checked swapped even-child half-turn centre. -/
def childCentre (k : ℕ) : Site := TwoOneReflectedPhysicalJ1.targetCentre k

private theorem phase_exit (k : ℕ) : phase (exitWord k) = 1 := by
  simp [exitWord, run, phase, List.count_replicate]

/-- The actual source Q[3] and target P[1] offset equation from the rotation table. -/
theorem rotated_p1 (k : ℕ) :
    (evenP (twoExit k)).getD 1 0 =
      mulI ((oddQ (exitWord k)).getD 3 0) + tF (parentsAt (exitWord k)).even -
        tF ((parentsAt (exitWord k)).current .odd) := by
  simpa [swapped_exit, phase_exit, RotationOffsets.oddQToEvenP] using
    RotationOffsets.oddQ_to_evenP (exitWord k) ⟨3,by decide⟩

/-- The literal target offsets and simultaneous target-child half-turn equations. -/
theorem reflected_placements (k : ℕ) :
    (evenP (twoExit k)).getD 1 0 = (-1, denominator k + 1) ∧
    (evenQ (twoExit k)).getD 1 0 = (-2, 2 * denominator k + 2) ∧
    childCentre k - (evenP (twoExit k)).getD 1 0 =
      halfTurnCentre (oddTile (swapW (run k))) + (evenP (twoExit k)).getD 2 0 ∧
    childCentre k - (evenQ (twoExit k)).getD 1 0 =
      halfTurnCentre (evenTile (swapW (run k))) + (evenQ (twoExit k)).getD 0 0 := by
  have hp : mulI ((oddQ (exitWord k)).getD 3 0) + tF (parentsAt (exitWord k)).even -
      tF ((parentsAt (exitWord k)).current .odd) =
      mulI ((oddQ (exitWord k)).getD 3 0) - mulI ((oddQ (exitWord k)).getD 2 0) +
        (evenP (twoExit k)).getD 0 0 := by
    rw [(TwoOneOrderedPhysicalJ1.rotated_offsets k).1]
    abel
  have hp1 : (evenP (twoExit k)).getD 1 0 = (-1, denominator k + 1) := by
    rw [rotated_p1, hp, (ThreeOneVerticalReflectedJ0.reflected_placements k).2.1,
      (ThreeOnePhysicalJ1.actual_offsets k).2, (TwoOneOrderedPhysicalJ1.target_placements k).1]
    ext <;> simp [mulI]; ring
  have chart := TwoOneReflectedPhysicalJ1.target_halfturn_chart k
  refine ⟨hp1, (TwoOneReflectedPhysicalJ1.target_placements k).2, ?_, chart.2⟩
  have hc := chart.1
  change childCentre k - (evenP (twoExit k)).getD 3 0 =
    halfTurnCentre (oddTile (swapW (run k))) + (evenP (twoExit k)).getD 0 0 at hc
  rw [(TwoOneOrderedPhysicalJ1.target_placements k).1, add_zero] at hc
  rw [← hc, hp1, (TwoOneVerticalOrderedJ0.literal_placements k).1,
    (TwoOneReflectedPhysicalJ1.target_placements k).1]
  ext <;> simp [childCentre, TwoOneReflectedPhysicalJ1.targetCentre] <;> ring

/-- The actual P[1] odd and Q[1] even placed cell tiles. -/
def oddCells (k : ℕ) : CellTile :=
  shift (cellTileOf (oddTile (swapW (run k)))) ((evenP (twoExit k)).getD 1 0)
def evenCells (k : ℕ) : CellTile :=
  shift (cellTileOf (evenTile (swapW (run k)))) ((evenQ (twoExit k)).getD 1 0)

private theorem reflected_boundary_iff (T : CellTile) (a b c z : Site)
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

/-- The two target boundaries are exactly the turns of the checked P[2]/Q[0] boundaries. -/
theorem reflected_boundary_charts (k : ℕ) (e : GInt × GInt) :
    (halfE (childCentre k) e ∈ (oddCells k).boundaryEdges ↔
      e ∈ (TwoOneVerticalOrderedJ0.targetOddCells k).boundaryEdges) ∧
    (halfE (childCentre k) e ∈ (evenCells k).boundaryEdges ↔
      e ∈ (TwoOneVerticalOrderedJ0.targetEvenCells k).boundaryEdges) := by
  constructor
  · apply reflected_boundary_iff (cellTileOf (oddTile (swapW (run k)))) _ _ _
      (halfTurnCentre (oddTile (swapW (run k)))) (reflected_placements k).2.2.1
    rw [← HorizontalPair.hP_odd]
    exact SeamSymm.symm_odd (swapW (run k))
  · apply reflected_boundary_iff (cellTileOf (evenTile (swapW (run k)))) _ _ _
      (halfTurnCentre (evenTile (swapW (run k)))) (reflected_placements k).2.2.2
    rw [← HorizontalPair.hP_even]
    exact SeamSymm.symm_even (swapW (run k))

/-- The exact source directed lists under the target child half-turn. -/
def oddBlock (k : ℕ) : List (GInt × GInt) :=
  (TwoOneVerticalOrderedJ0.oddBlock k).map (halfE (childCentre k))
def evenBlock (k : ℕ) : List (GInt × GInt) :=
  (TwoOneVerticalOrderedJ0.evenBlock k).map (halfE (childCentre k))

/-- The actual boundary directions reverse both order and endpoints. -/
theorem opposite_block_order (k : ℕ) :
    evenBlock k = ThreeOneOddOrderedDispatch.reverseEdges (oddBlock k) := by
  simp [evenBlock, oddBlock, TwoOneVerticalOrderedJ0.oddBlock,
    ThreeOneOddOrderedDispatch.reverseEdges, List.map_map,
    Function.comp_def, edgeRev, halfE]

/-- The image is exactly the complete odd-directed target physical interface. -/
theorem odd_block_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ oddBlock k ↔ e ∈ (oddCells k).boundaryEdges ∧ edgeRev e ∈ (evenCells k).boundaryEdges := by
  let pre := halfE (childCentre k) e
  have hpre : halfE (childCentre k) pre = e := by simp [pre,halfE]
  rw [← hpre, (reflected_boundary_charts k pre).1]
  have hrev : edgeRev (halfE (childCentre k) pre) = halfE (childCentre k) (edgeRev pre) := rfl
  rw [hrev, (reflected_boundary_charts k (edgeRev pre)).2]
  rw [← TwoOneVerticalOrderedJ0.odd_block_iff]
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

/-- The reflected even-directed list is complete in its actual physical orientation. -/
theorem even_block_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ evenBlock k ↔ e ∈ (evenCells k).boundaryEdges ∧ edgeRev e ∈ (oddCells k).boundaryEdges := by
  rw [opposite_block_order, ThreeOneOddOrderedDispatch.mem_reverseEdges, odd_block_iff]
  simp only [edgeRev, Prod.mk.eta, and_comm]

/-- Both actual target canonical side walks contain their complete directed lists. -/
theorem canonical_side_sublists (k : ℕ) :
    (oddBlock k).Sublist
      (edgesFrom ((evenP (twoExit k)).getD 1 0 +
        (F2Word.sum (oddBottom (swapW (run k))) + F2Word.sum (oddRight (swapW (run k)))))
        ((oddBottom (swapW (run k))).map Unit4.neg)) ∧
    (evenBlock k).Sublist
      (edgesFrom ((evenQ (twoExit k)).getD 1 0)
        (evenBottom (swapW (run k)) ++ evenRight (swapW (run k)))) := by
  have hp : childCentre k - (evenP (twoExit k)).getD 2 0 =
      (evenP (twoExit k)).getD 1 0 +
        (F2Word.sum (oddBottom (swapW (run k))) + F2Word.sum (oddRight (swapW (run k)))) := by
    have h := (reflected_placements k).2.2.1
    rw [← HorizontalPair.hP_odd] at h
    have hh := sub_eq_iff_eq_add.mp h
    rw [hh]
    abel
  have hq : childCentre k - ((evenQ (twoExit k)).getD 0 0 +
      F2Word.sum (evenBottom (swapW (run k))) + F2Word.sum (evenRight (swapW (run k)))) =
      (evenQ (twoExit k)).getD 1 0 := by
    have h := (reflected_placements k).2.2.2
    rw [← HorizontalPair.hP_even] at h
    have hh := sub_eq_iff_eq_add.mp h
    rw [hh]
    abel
  constructor
  · rw [← hp, FourWalks.edgesFrom_neg_half]
    exact (TwoOneVerticalOrderedJ0.canonical_sublists k).1.map _
  · rw [← hq]
    have h := (TwoOneVerticalOrderedJ0.canonical_sublists k).2.map (halfE (childCentre k))
    rw [← FourWalks.edgesFrom_neg_half] at h
    simpa [evenBlock, List.map_append, List.map_map, Function.comp_def, Unit4.neg_neg',
      add_assoc] using h

/-- The ordered reflected list, with both components and their gap explicit. -/
theorem odd_block_literal (k : ℕ) :
    oddBlock k = [(((denominator k - 1,3 * denominator k + 1),
        (denominator k - 1,3 * denominator k)) : GInt × GInt),
      ((denominator k - 1,3 * denominator k),(denominator k - 2,3 * denominator k)),
      ((0,2 * denominator k + 2),(-1,2 * denominator k + 2))] := by
  rw [oddBlock, TwoOneVerticalOrderedJ0.oddBlock,
    TwoOneVerticalOrderedJ0.even_block_literal]
  simp [ThreeOneOddOrderedDispatch.reverseEdges, edgeRev, halfE, childCentre,
    TwoOneReflectedPhysicalJ1.targetCentre, Prod.mk_sub_mk, Prod.ext_iff]
  omega

/-- Full physical iff, opposite order, and both actual canonical target side sublists. -/
theorem ordered_physical_interface (k : ℕ) :
    (oddBlock k).Sublist
      (edgesFrom ((evenP (twoExit k)).getD 1 0 +
        (F2Word.sum (oddBottom (swapW (run k))) + F2Word.sum (oddRight (swapW (run k)))))
        ((oddBottom (swapW (run k))).map Unit4.neg)) ∧
    (evenBlock k).Sublist
      (edgesFrom ((evenQ (twoExit k)).getD 1 0)
        (evenBottom (swapW (run k)) ++ evenRight (swapW (run k)))) ∧
    evenBlock k = ThreeOneOddOrderedDispatch.reverseEdges (oddBlock k) ∧
    (∀ e, e ∈ oddBlock k ↔ e ∈ (oddCells k).boundaryEdges ∧ edgeRev e ∈ (evenCells k).boundaryEdges) ∧
    (∀ e, e ∈ evenBlock k ↔ e ∈ (evenCells k).boundaryEdges ∧ edgeRev e ∈ (oddCells k).boundaryEdges) := by
  exact ⟨(canonical_side_sublists k).1,(canonical_side_sublists k).2,opposite_block_order k,
    odd_block_iff k,even_block_iff k⟩

/-- Actual target placements and the complete odd-directed list for k=0. -/
theorem zero_case :
    (evenP (twoExit 0)).getD 1 0 = (-1,5) ∧ (evenQ (twoExit 0)).getD 1 0 = (-2,10) ∧
    oddBlock 0 = [(((3,13),(3,12)) : GInt × GInt), ((3,12),(2,12)), ((0,10),(-1,10))] := by
  refine ⟨?_,?_,?_⟩
  · simpa [denominator] using (reflected_placements 0).1
  · simpa [denominator] using (reflected_placements 0).2.1
  · simpa [denominator] using odd_block_literal 0

end FLatticePaper.Tiles.TwoOneVerticalReflectedJ1
