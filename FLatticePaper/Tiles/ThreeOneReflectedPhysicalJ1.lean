import FLatticePaper.Tiles.ThreeOneOrderedPhysicalJ1
import FLatticePaper.Tiles.HorizontalPair
import FLatticePaper.Tiles.SeamSymm
import FLatticePaper.Tiles.ThreeOneOddDispatch

/-! The child-half-turn mate P[1]/Q[1] of the first ordinary horizontal pair. -/

namespace FLatticePaper.Tiles.ThreeOneReflectedPhysicalJ1

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeOneHorizontal
open StandardBoundary StackedPaths BoundaryWalks FourWalks

/-- The child-site centre from the exact first-exit dispatch chart. -/
def childCentre (k : ℕ) : Site := (2 * denominator k + 4, 2 * denominator k + 6)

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

private theorem p_table (k : ℕ) :
    oddP (exitWord k) = [0, (denominator k + 2, denominator k + 4)] := by
  simp [oddP, pOffsetsOdd, phase_exit, parent_even, texV1Even, texV2, Prod.ext_iff]; omega

private theorem q_table (k : ℕ) :
    oddQ (exitWord k) = [(2 * denominator k, 2), (3 * denominator k + 1, 3),
      (1 - denominator k, denominator k + 1), (2, denominator k + 2)] := by
  simp [oddQ, qOffsetsOdd, phase_exit, parent_odd, parent_even, texV1Odd, texV1Even, texV2,
    Prod.ext_iff]; omega

private theorem odd_center (k : ℕ) :
    halfTurnCentre (oddTile (run k)) = (denominator k + 2, denominator k + 2) := by
  rw [SiteHullOdd.centre_odd]
  have hf : curO (run k) = ⟨1, denominator k⟩ := BaseTileProps.cur_odd_three (k + 1)
  rw [hf]
  ext <;> simp <;> ring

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

/-- The actual reflected offsets and the dispatch's two child half-turn equations. -/
theorem reflected_placements (k : ℕ) :
    (oddP (exitWord k)).getD 1 0 = (denominator k + 2, denominator k + 4) ∧
    (oddQ (exitWord k)).getD 1 0 = (3 * denominator k + 1, 3) ∧
    childCentre k - (oddP (exitWord k)).getD 1 0 =
      halfTurnCentre (oddTile (run k)) + (oddP (exitWord k)).getD 0 0 ∧
    childCentre k - (oddQ (exitWord k)).getD 1 0 =
      halfTurnCentre (evenTile (run k)) + (oddQ (exitWord k)).getD 2 0 := by
  rw [p_table, q_table, odd_center, even_center]
  simp [childCentre, Prod.ext_iff]
  omega

/-- The actual odd and even placed cells in the reflected pair. -/
def oddCells (k : ℕ) : CellTile :=
  shift (cellTileOf (oddTile (run k))) ((oddP (exitWord k)).getD 1 0)

def evenCells (k : ℕ) : CellTile :=
  shift (cellTileOf (evenTile (run k))) ((oddQ (exitWord k)).getD 1 0)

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

/-- Both actual target boundaries are exactly the half-turns of the checked source boundaries. -/
theorem reflected_boundary_charts (k : ℕ) (e : GInt × GInt) :
    (halfE (childCentre k) e ∈ (oddCells k).boundaryEdges ↔
      e ∈ (ThreeOnePhysicalJ1.oddCells k).boundaryEdges) ∧
    (halfE (childCentre k) e ∈ (evenCells k).boundaryEdges ↔
      e ∈ (ThreeOnePhysicalJ1.evenCells k).boundaryEdges) := by
  constructor
  · apply reflected_boundary_iff (cellTileOf (oddTile (run k))) _ _ _
      (halfTurnCentre (oddTile (run k))) (reflected_placements k).2.2.1
    rw [← HorizontalPair.hP_odd]
    exact SeamSymm.symm_odd (run k)
  · apply reflected_boundary_iff (cellTileOf (evenTile (run k))) _ _ _
      (halfTurnCentre (evenTile (run k))) (reflected_placements k).2.2.2
    rw [← HorizontalPair.hP_even]
    exact SeamSymm.symm_even (run k)

/-- The reflected ordered list, oriented westwards as the reflected even copy. -/
def reflectedBlock (k : ℕ) : List (GInt × GInt) :=
  (ThreeOneOrderedPhysicalJ1.physicalBlock k).map (halfE (childCentre k))

/-- The image is exactly the complete shared directed boundary of the actual P[1]/Q[1] copies. -/
theorem reflected_block_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ reflectedBlock k ↔ e ∈ (evenCells k).boundaryEdges ∧
      (e.2, e.1) ∈ (oddCells k).boundaryEdges := by
  let pre := halfE (childCentre k) e
  have hpre : halfE (childCentre k) pre = e := by simp [pre, halfE]
  rw [← hpre, (reflected_boundary_charts k pre).2]
  have hrev : ((halfE (childCentre k) pre).2, (halfE (childCentre k) pre).1) =
      halfE (childCentre k) (pre.2, pre.1) := rfl
  rw [hrev, (reflected_boundary_charts k (pre.2, pre.1)).1]
  rw [and_comm, ← ThreeOneOrderedPhysicalJ1.block_physical_iff]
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

/-- The reflected list embeds in both actual half-turned parent side walks. -/
theorem reflected_side_sublists (k : ℕ) :
    (reflectedBlock k).Sublist
      (edgesFrom (childCentre k - (oddQ (exitWord k)).getD 2 0)
        ((Bp (hWordOf (run k) true)).map Unit4.neg)) ∧
    (reflectedBlock k).Sublist
      (edgesFrom (childCentre k - ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddRight (run k))))
        ((Dp (hWordOf (run k) false)).map Unit4.neg)) := by
  constructor
  · rw [FourWalks.edgesFrom_neg_half]
    exact (ThreeOneOrderedPhysicalJ1.physical_block_sublists k).1.map _
  · rw [FourWalks.edgesFrom_neg_half]
    exact (ThreeOneOrderedPhysicalJ1.physical_block_sublists k).2.map _

/-- The two side paths use the literal P[1]/Q[1] canonical boundary anchors and words. -/
theorem canonical_side_sublists (k : ℕ) :
    (reflectedBlock k).Sublist
      (edgesFrom ((oddQ (exitWord k)).getD 1 0 +
        (F2Word.sum (evenBottom (run k)) + F2Word.sum (evenRight (run k))))
        ((evenBottom (run k)).map Unit4.neg)) ∧
    (reflectedBlock k).Sublist
      (edgesFrom ((oddP (exitWord k)).getD 1 0 + F2Word.sum (oddBottom (run k)))
        ((oddBottom (run k)).reverse.map Unit4.neg)) := by
  have hq : childCentre k - (oddQ (exitWord k)).getD 2 0 =
      (oddQ (exitWord k)).getD 1 0 +
        (F2Word.sum (evenBottom (run k)) + F2Word.sum (evenRight (run k))) := by
    rw [HorizontalPair.hP_even]
    have h := (reflected_placements k).2.2.2
    have hh := sub_eq_iff_eq_add.mp h
    rw [hh]
    abel
  have hp : childCentre k - ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddRight (run k))) =
      (oddP (exitWord k)).getD 1 0 + F2Word.sum (oddBottom (run k)) := by
    have h := (reflected_placements k).2.2.1
    rw [← HorizontalPair.hP_odd] at h
    have hh := sub_eq_iff_eq_add.mp h
    rw [hh]
    abel
  have he : evenBottom (run k) = gH (hWordOf (run k) true) := RegisterLink.evenBottom_eq_gH (run k)
  have ho : oddBottom (run k) = gH (hWordOf (run k) false) := RegisterLink.oddBottom_eq_gH (run k)
  have hh := reflected_side_sublists k
  rw [hq, hp] at hh
  simp only [Bp, Dp] at hh
  rw [← he, ← ho] at hh
  exact hh

end FLatticePaper.Tiles.ThreeOneReflectedPhysicalJ1
