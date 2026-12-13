import FLatticePaper.Tiles.ThreeTwoOrderedPhysicalJ1
import FLatticePaper.Tiles.ThreeOneReflectedPhysicalJ1

/-! The simultaneous child-half-turn mate P[1]/Q[1] of the second ordinary pair. -/

namespace FLatticePaper.Tiles.ThreeTwoReflectedPhysicalJ1

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeTwoEven
open StandardBoundary StackedPaths BoundaryWalks FourWalks

/-- The exact second-exit even-child centre used in `FixedThreeEven`. -/
def childCentre (k : ℕ) : Site := (4, 3 * den k + 4)

private theorem odd_center (k : ℕ) :
    halfTurnCentre (oddTile (oddRun k)) = (den k + 2, den k + 2) := by
  rw [SiteHullOdd.centre_odd]
  have hf : curO (oddRun k) = ⟨1, den k⟩ := by
    dsimp [curO, oddRun, den, halfDen]
    rw [BaseTileProps.cur_odd_three]
    congr 1
  rw [hf]
  ext <;> simp <;> ring

private theorem even_center (k : ℕ) :
    halfTurnCentre (evenTile (evenRun k)) = (2, den k) := by
  rw [SiteHullEven.centre_even]
  have hf : curE (evenRun k) = ⟨1, den k - 1⟩ := by
    dsimp [curE, evenRun, den, halfDen]
    rw [BaseTileProps.cur_even_three]
    congr 1
    ring
  rw [hf]
  ext
  · simp
  · simp
    omega

/-- The actual reflected offsets and the two simultaneous child half-turn equations. -/
theorem reflected_placements (k : ℕ) :
    (evenP (exitWord k)).getD 1 0 = (0, den k + 2) ∧
    (evenQ (exitWord k)).getD 1 0 = (2, 2 * den k + 4) ∧
    childCentre k - (evenP (exitWord k)).getD 1 0 =
      halfTurnCentre (oddTile (oddRun k)) + (evenP (exitWord k)).getD 2 0 ∧
    childCentre k - (evenQ (exitWord k)).getD 1 0 =
      halfTurnCentre (evenTile (evenRun k)) + (evenQ (exitWord k)).getD 0 0 := by
  rw [ThreeTwoEven.p1, ThreeTwoEven.p2, ThreeTwoEven.q1, ThreeTwoEven.q0, odd_center, even_center]
  simp [childCentre, Prod.ext_iff]
  omega

/-- The actual odd-parent P[1] and even-parent Q[1] cell copies. -/
def oddCells (k : ℕ) : CellTile :=
  shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 1 0)

def evenCells (k : ℕ) : CellTile :=
  shift (cellTileOf (evenTile (evenRun k))) ((evenQ (exitWord k)).getD 1 0)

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


/-- Each target cell boundary is exactly the turn of its checked source boundary. -/
theorem reflected_boundary_charts (k : ℕ) (e : GInt × GInt) :
    (halfE (childCentre k) e ∈ (oddCells k).boundaryEdges ↔
      e ∈ (ThreeTwoPhysicalJ1.oddCells k).boundaryEdges) ∧
    (halfE (childCentre k) e ∈ (evenCells k).boundaryEdges ↔
      e ∈ (ThreeTwoPhysicalJ1.evenCells k).boundaryEdges) := by
  constructor
  · apply reflected_boundary_iff (cellTileOf (oddTile (oddRun k))) _ _ _
      (halfTurnCentre (oddTile (oddRun k))) (reflected_placements k).2.2.1
    rw [← HorizontalPair.hP_odd]
    exact SeamSymm.symm_odd (oddRun k)
  · apply reflected_boundary_iff (cellTileOf (evenTile (evenRun k))) _ _ _
      (halfTurnCentre (evenTile (evenRun k))) (reflected_placements k).2.2.2
    rw [← HorizontalPair.hP_even]
    exact SeamSymm.symm_even (evenRun k)

/-- The source eastward block after the child half-turn, ordered westwards. -/
def reflectedBlock (k : ℕ) : List (GInt × GInt) :=
  (ThreeTwoOrderedPhysicalJ1.physicalBlock k).map (halfE (childCentre k))

/-- The image is the complete directed physical interface of the actual P[1]/Q[1] pair. -/
theorem reflected_block_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ reflectedBlock k ↔ e ∈ (oddCells k).boundaryEdges ∧
      (e.2, e.1) ∈ (evenCells k).boundaryEdges := by
  let pre := halfE (childCentre k) e
  have hpre : halfE (childCentre k) pre = e := by simp [pre, halfE]
  rw [← hpre, (reflected_boundary_charts k pre).1]
  have hrev : ((halfE (childCentre k) pre).2, (halfE (childCentre k) pre).1) =
      halfE (childCentre k) (pre.2, pre.1) := rfl
  rw [hrev, (reflected_boundary_charts k (pre.2, pre.1)).2]
  rw [← ThreeTwoOrderedPhysicalJ1.block_physical_iff]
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

/-- Both actual half-turned parent side walks contain the same directed list in order. -/
theorem reflected_side_sublists (k : ℕ) :
    (reflectedBlock k).Sublist
      (edgesFrom (childCentre k - (evenP (exitWord k)).getD 2 0)
        ((Bp (hWordOf (oddRun k) false)).map Unit4.neg)) ∧
    (reflectedBlock k).Sublist
      (edgesFrom (childCentre k - ((evenQ (exitWord k)).getD 0 0 + F2Word.sum (evenRight (evenRun k))))
        ((Dp (hWordOf (evenRun k) true)).map Unit4.neg)) := by
  constructor
  · rw [FourWalks.edgesFrom_neg_half]
    exact (ThreeTwoOrderedPhysicalJ1.physical_block_sublists k).1.map _
  · rw [FourWalks.edgesFrom_neg_half]
    exact (ThreeTwoOrderedPhysicalJ1.physical_block_sublists k).2.map _

/-- Literal P[1] canonical top and Q[1] reverse-bottom side paths. -/
theorem canonical_side_sublists (k : ℕ) :
    (reflectedBlock k).Sublist
      (edgesFrom ((evenP (exitWord k)).getD 1 0 +
        (F2Word.sum (oddBottom (oddRun k)) + F2Word.sum (oddRight (oddRun k))))
        ((oddBottom (oddRun k)).map Unit4.neg)) ∧
    (reflectedBlock k).Sublist
      (edgesFrom ((evenQ (exitWord k)).getD 1 0 + F2Word.sum (evenBottom (evenRun k)))
        ((evenBottom (evenRun k)).reverse.map Unit4.neg)) := by
  have hp : childCentre k - (evenP (exitWord k)).getD 2 0 =
      (evenP (exitWord k)).getD 1 0 +
        (F2Word.sum (oddBottom (oddRun k)) + F2Word.sum (oddRight (oddRun k))) := by
    rw [HorizontalPair.hP_odd]
    have h := (reflected_placements k).2.2.1
    have hh := sub_eq_iff_eq_add.mp h
    rw [hh]
    abel
  have hq : childCentre k - ((evenQ (exitWord k)).getD 0 0 + F2Word.sum (evenRight (evenRun k))) =
      (evenQ (exitWord k)).getD 1 0 + F2Word.sum (evenBottom (evenRun k)) := by
    have h := (reflected_placements k).2.2.2
    rw [← HorizontalPair.hP_even] at h
    have hh := sub_eq_iff_eq_add.mp h
    rw [hh]
    abel
  have ho : oddBottom (oddRun k) = gH (hWordOf (oddRun k) false) := RegisterLink.oddBottom_eq_gH (oddRun k)
  have he : evenBottom (evenRun k) = gH (hWordOf (evenRun k) true) := RegisterLink.evenBottom_eq_gH (evenRun k)
  have hh := reflected_side_sublists k
  rw [hp, hq] at hh
  simp only [Bp, Dp] at hh
  rw [← ho, ← he] at hh
  exact hh

/-- The second source register is empty in the smallest reflected instance. -/
theorem zero_registers : regsAt (exitWord 0) = (some [Digit.three], some []) := by
  simpa [oddRun, evenRun] using ThreeTwoEven.registers_exit 0

end FLatticePaper.Tiles.ThreeTwoReflectedPhysicalJ1
