import FLatticePaper.Tiles.ThreeOneVerticalOrderedJ0
import FLatticePaper.Tiles.ThreeOneReflectedPhysicalJ1

/-! The child-half-turn mate P[1]/Q[3] of the first ordinary vertical pair. -/

namespace FLatticePaper.Tiles.ThreeOneVerticalReflectedJ0

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeOneHorizontal
open StandardBoundary StackedPaths BoundaryWalks FourWalks

/-- The actual half-turn centre from the first-exit dispatch chart. -/
def childCentre (k : ℕ) : Site := ThreeOneReflectedPhysicalJ1.childCentre k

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

private theorem even_center (k : ℕ) :
    halfTurnCentre (evenTile (run k)) = (2, denominator k + 2) := by
  rw [SiteHullEven.centre_even]
  have hf : curE (run k) = ⟨1, denominator k + 1⟩ := by
    dsimp [curE, run, denominator]
    rw [BaseTileProps.cur_even_three]
    congr 1
  rw [hf]
  ext
  · simp
  · simp
    omega

/-- Actual P[1]/Q[3] offsets and the two simultaneous child half-turn equations. -/
theorem reflected_placements (k : ℕ) :
    (oddP (exitWord k)).getD 1 0 = (denominator k + 2, denominator k + 4) ∧
    (oddQ (exitWord k)).getD 3 0 = (2, denominator k + 2) ∧
    childCentre k - (oddP (exitWord k)).getD 1 0 =
      halfTurnCentre (oddTile (run k)) + (oddP (exitWord k)).getD 0 0 ∧
    childCentre k - (oddQ (exitWord k)).getD 3 0 =
      halfTurnCentre (evenTile (run k)) + (oddQ (exitWord k)).getD 0 0 := by
  have hp := ThreeOneReflectedPhysicalJ1.reflected_placements k
  have hq : (oddQ (exitWord k)).getD 3 0 = (2, denominator k + 2) := by
    simp [oddQ, qOffsetsOdd, phase_exit, parent_odd, parent_even, texV1Odd, texV1Even, texV2,
      Prod.ext_iff]
    omega
  refine ⟨hp.1, hq, hp.2.2.1, ?_⟩
  rw [hq, even_center, (ThreeOneVerticalPhysicalJ0.actual_offsets k).2]
  simp [childCentre, ThreeOneReflectedPhysicalJ1.childCentre, Prod.ext_iff]
  omega

/-- The actual P[1] and Q[3] placed parent cell tiles. -/
def oddCells (k : ℕ) : CellTile :=
  shift (cellTileOf (oddTile (run k))) ((oddP (exitWord k)).getD 1 0)

def evenCells (k : ℕ) : CellTile :=
  shift (cellTileOf (evenTile (run k))) ((oddQ (exitWord k)).getD 3 0)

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


/-- Both target boundaries are exactly the turns of the checked source boundaries. -/
theorem reflected_boundary_charts (k : ℕ) (e : GInt × GInt) :
    (halfE (childCentre k) e ∈ (oddCells k).boundaryEdges ↔
      e ∈ (ThreeOneVerticalPhysicalJ0.oddCells k).boundaryEdges) ∧
    (halfE (childCentre k) e ∈ (evenCells k).boundaryEdges ↔
      e ∈ (ThreeOneVerticalPhysicalJ0.evenCells k).boundaryEdges) := by
  constructor
  · exact (ThreeOneReflectedPhysicalJ1.reflected_boundary_charts k e).1
  · apply reflected_boundary_iff (cellTileOf (evenTile (run k))) _ _ _
      (halfTurnCentre (evenTile (run k))) (reflected_placements k).2.2.2
    rw [← HorizontalPair.hP_even]
    exact SeamSymm.symm_even (run k)

/-- The source boundary-ordered list under the actual child half-turn. -/
def reflectedBlock (k : ℕ) : List (GInt × GInt) :=
  (ThreeOneVerticalPhysicalJ0.orderedPhysical k).map (halfE (childCentre k))

/-- The mapped list is exactly the complete common physical edge set in odd orientation. -/
theorem reflected_block_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ reflectedBlock k ↔ e ∈ (oddCells k).boundaryEdges ∧
      (e.2, e.1) ∈ (evenCells k).boundaryEdges := by
  let pre := halfE (childCentre k) e
  have hpre : halfE (childCentre k) pre = e := by simp [pre, halfE]
  rw [← hpre, (reflected_boundary_charts k pre).1]
  have hrev : ((halfE (childCentre k) pre).2, (halfE (childCentre k) pre).1) =
      halfE (childCentre k) (pre.2, pre.1) := rfl
  rw [hrev, (reflected_boundary_charts k (pre.2, pre.1)).2]
  rw [← (ThreeOneVerticalOrderedJ0.ordered_physical_interface k).2.2]
  unfold reflectedBlock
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

/-- The complete mapped list appears in both actual half-turned source side paths. -/
theorem reflected_side_sublists (k : ℕ) :
    (reflectedBlock k).Sublist
      (edgesFrom (childCentre k - ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddBottom (run k))))
        ((oddRight (run k) ++ (oddBottom (run k)).map Unit4.neg).map Unit4.neg)) ∧
    (reflectedBlock k).Sublist
      (edgesFrom (childCentre k - (oddQ (exitWord k)).getD 0 0)
        (((evenRight (run k)).reverse).map Unit4.neg)) := by
  constructor
  · rw [FourWalks.edgesFrom_neg_half]
    exact (ThreeOneVerticalOrderedJ0.ordered_side_sublists k).1.map _
  · rw [FourWalks.edgesFrom_neg_half]
    exact (ThreeOneVerticalOrderedJ0.ordered_side_sublists k).2.map _

/-- Literal canonical side words and actual P[1]/Q[3] boundary anchors. -/
theorem canonical_side_sublists (k : ℕ) :
    (reflectedBlock k).Sublist
      (edgesFrom ((oddP (exitWord k)).getD 1 0 + F2Word.sum (oddRight (run k)))
        ((oddRight (run k)).map Unit4.neg ++ oddBottom (run k))) ∧
    (reflectedBlock k).Sublist
      (edgesFrom ((oddQ (exitWord k)).getD 3 0 +
        (F2Word.sum (evenBottom (run k)) + F2Word.sum (evenRight (run k))))
        (((evenRight (run k)).reverse).map Unit4.neg)) := by
  have hp : childCentre k - ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddBottom (run k))) =
      (oddP (exitWord k)).getD 1 0 + F2Word.sum (oddRight (run k)) := by
    have h := (reflected_placements k).2.2.1
    rw [← HorizontalPair.hP_odd] at h
    have hh := sub_eq_iff_eq_add.mp h
    rw [hh]
    abel
  have hq : childCentre k - (oddQ (exitWord k)).getD 0 0 =
      (oddQ (exitWord k)).getD 3 0 +
        (F2Word.sum (evenBottom (run k)) + F2Word.sum (evenRight (run k))) := by
    rw [HorizontalPair.hP_even]
    have h := (reflected_placements k).2.2.2
    have hh := sub_eq_iff_eq_add.mp h
    rw [hh]
    abel
  have h := reflected_side_sublists k
  rw [hp, hq] at h
  simpa [List.map_append, List.map_map, Function.comp_def, Unit4.neg_neg'] using h

/-- The reflected edges have these literal coordinates, preserving the gap and order. -/
theorem reflected_block_literal (k : ℕ) :
    reflectedBlock k = [(((4, 2 * denominator k + 4), (4, 2 * denominator k + 3)) : GInt × GInt),
      ((denominator k + 2, denominator k + 5), (denominator k + 2, denominator k + 4)),
      ((denominator k + 2, denominator k + 4), (denominator k + 3, denominator k + 4))] := by
  rw [reflectedBlock, ThreeOneVerticalOrderedJ0.ordered_physical_eq]
  simp [ThreeOneVerticalPhysicalJ0.physicalList, ThreeOneVerticalPhysicalJ0.edgeA,
    ThreeOneVerticalPhysicalJ0.edgeB, ThreeOneVerticalPhysicalJ0.edgeC, halfE, childCentre,
    ThreeOneReflectedPhysicalJ1.childCentre, Prod.mk_sub_mk, Prod.ext_iff]
  omega

/-- Exact placed offsets and ordered reflected edges at the smallest run. -/
theorem zero_case :
    (oddP (exitWord 0)).getD 1 0 = (6, 8) ∧ (oddQ (exitWord 0)).getD 3 0 = (2, 6) ∧
    reflectedBlock 0 = [(((4, 12), (4, 11)) : GInt × GInt), ((6, 9), (6, 8)), ((6, 8), (7, 8))] := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [denominator] using (reflected_placements 0).1
  · simpa [denominator] using (reflected_placements 0).2.1
  · simpa [denominator] using reflected_block_literal 0

end FLatticePaper.Tiles.ThreeOneVerticalReflectedJ0
