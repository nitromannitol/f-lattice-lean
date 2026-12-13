import FLatticePaper.Tiles.ThreeOneOddDispatch
import FLatticePaper.Tiles.StackedPaths
import FLatticePaper.Tiles.SpecialCells
import FLatticePaper.Tiles.StandardAll
import FLatticePaper.Tiles.BaseWalkSums
import FLatticePaper.Tiles.FamilyWalks
import FLatticePaper.Tiles.WalkRows

/-! # The odd-first horizontal j=1 contact at a first three-run exit

The actual odd copy is P-plus at index 0 and the actual even copy is
Q-minus-1 at index 2. After translating by the negative Q offset, its
bottom path B(Q) starts at zero and P's top path D(P) starts at one.
-/

namespace FLatticePaper.Tiles.ThreeOneOrderedJ1

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeOneHorizontal
open StandardBoundary StackedPaths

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

/-- The actual P-plus and Q-minus-1 offsets in the odd child. -/
theorem actual_offsets (k : ℕ) :
    (oddP (exitWord k)).getD 0 0 = 0 ∧
      (oddQ (exitWord k)).getD 2 0 = texV2 (fracOdd (run k)) := by
  constructor
  · rw [p_table]
    rfl
  · rw [q_table]
    change (1 - denominator k, denominator k + 1) = texV2 (fracOdd (run k))
    rw [show fracOdd (run k) = ⟨1, denominator k⟩ from BaseTileProps.cur_odd_three (k + 1)]
    ext <;> simp [texV2, add_comm]

/-- The true register words and full boundary words of the actual parent copies. -/
theorem actual_parent_boundaries (k : ℕ) :
    regsAt (exitWord k) = (some (run k), some (run k)) ∧
    IsBoundaryWordAt (cellTileOf (oddTile (run k))) 0
      (boundaryWordOf (gH (hWordOf (run k) false)) (oddRight (run k))) ∧
    IsBoundaryWordAt (cellTileOf (evenTile (run k))) 0
      (boundaryWordOf (gH (hWordOf (run k) true)) (evenRight (run k))) ∧
    hWordOf (run k) false =
      [Letter.q] ++ List.replicate (k + 1) Letter.p ++ [Letter.q] ++ List.replicate (k + 2) Letter.p ∧
    hWordOf (run k) true = [Letter.q] ++ List.replicate (k + 2) Letter.p := by
  refine ⟨registers_exit k, ?_, ?_, ?_, ?_⟩
  · have hb : oddBottom (run k) = gH (hWordOf (run k) false) := RegisterLink.oddBottom_eq_gH (run k)
    have h := (StandardAll.standardBoundaryWord_all (run k)).1
    change IsBoundaryWordAt (cellTileOf (oddTile (run k))) (0, 0)
      (boundaryWordOf (oddBottom (run k)) (oddRight (run k))) at h
    rw [hb] at h
    simpa only [Prod.mk_zero_zero] using h
  · have hb : evenBottom (run k) = gH (hWordOf (run k) true) := RegisterLink.evenBottom_eq_gH (run k)
    have h := (StandardAll.standardBoundaryWord_all (run k)).2
    change IsBoundaryWordAt (cellTileOf (evenTile (run k))) (0, 0)
      (boundaryWordOf (evenBottom (run k)) (evenRight (run k))) at h
    rw [hb] at h
    simpa only [Prod.mk_zero_zero] using h
  · simpa only [run, Nat.add_assoc] using SpecialCells.hWord_three_false (k + 1)
  · simpa only [run, Nat.add_assoc] using SpecialCells.hWord_three_true (k + 1)

/-- The right-side displacement identifies the start of the top path read forwards. -/
theorem top_start (k : ℕ) :
    F2Word.sum (oddRight (run k)) = texV2 (fracOdd (run k)) + gOne := by
  have h := sum_oddRight (run k)
  change F2Word.sum (oddRight (run k)) - gOne = texV2 (fracOdd (run k)) at h
  exact sub_eq_iff_eq_add.mp h

/-- After the common translation by minus the Q offset, B(Q) starts at 0 and D(P) at 1. -/
theorem normalized_starts (k : ℕ) :
    ((oddQ (exitWord k)).getD 2 0 - (oddQ (exitWord k)).getD 2 0) = 0 ∧
    ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddRight (run k)) -
      (oddQ (exitWord k)).getD 2 0) = gOne := by
  obtain ⟨hp, hq⟩ := actual_offsets k
  constructor
  · exact sub_self _
  · rw [hp, hq, top_start]
    abel

/-- The two oriented path vertex lists have the manuscript's literal normalized starts. -/
theorem normalized_walk_starts (k : ℕ) :
    (F2Word.walk ((oddQ (exitWord k)).getD 2 0 - (oddQ (exitWord k)).getD 2 0)
      (Bp (hWordOf (run k) true))).getD 0 0 = 0 ∧
    (F2Word.walk ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddRight (run k)) -
      (oddQ (exitWord k)).getD 2 0) (Dp (hWordOf (run k) false))).getD 0 0 = gOne := by
  simp only [F2Word_walk_getD_zero]
  exact normalized_starts k

/-- The normalized lower Q walk, in its forward direction. -/
def lowerEdges (k : ℕ) : List (GInt × GInt) :=
  edgesFrom ((oddQ (exitWord k)).getD 2 0 - (oddQ (exitWord k)).getD 2 0)
    (Bp (hWordOf (run k) true))

/-- The normalized upper P walk, read forwards using the reversed bottom word. -/
def upperEdges (k : ℕ) : List (GInt × GInt) :=
  edgesFrom ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddRight (run k)) -
    (oddQ (exitWord k)).getD 2 0) (Dp (hWordOf (run k) false))

/-- Common directed path edges in the order they occur along the Q path. -/
def commonEdges (k : ℕ) : List (GInt × GInt) :=
  (lowerEdges k).filter (fun e => decide (e ∈ upperEdges k))

/-- The filter preserves the order even when the common edges have gaps. -/
theorem common_edges_order (k : ℕ) :
    (commonEdges k).Sublist (edgesFrom 0 (Bp (hWordOf (run k) true))) ∧
    ∀ e, e ∈ commonEdges k ↔
      e ∈ edgesFrom 0 (Bp (hWordOf (run k) true)) ∧
      e ∈ edgesFrom gOne (Dp (hWordOf (run k) false)) := by
  obtain ⟨hQ, hP⟩ := normalized_starts k
  simp only [commonEdges, lowerEdges, upperEdges, hQ, hP]
  constructor
  · exact List.filter_sublist
  · intro e
    simp

end FLatticePaper.Tiles.ThreeOneOrderedJ1
