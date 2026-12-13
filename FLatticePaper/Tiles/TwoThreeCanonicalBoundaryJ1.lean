import FLatticePaper.Tiles.TwoOneCanonicalBoundaryJ1
import FLatticePaper.Tiles.TwoThreeOrderedPhysicalJ1

/-! Canonical word and start normalization for the second swapped ordinary pair. -/

namespace FLatticePaper.Tiles.TwoThreeCanonicalBoundaryJ1

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak JointRot
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeTwoEven
open BoundaryTransport BoundaryWalks StandardBoundary StackedPaths TwoThreeOrderedPhysicalJ1

/-- The source odd and even cuts after the first three sides. -/
def oddCut (k : ℕ) : ℕ :=
  (oddBottom (oddRun k)).length + (oddRight (oddRun k)).length + (oddBottom (oddRun k)).length

def evenCut (k : ℕ) : ℕ :=
  (evenBottom (evenRun k)).length + (evenRight (evenRun k)).length + (evenBottom (evenRun k)).length

/-- The two source boundary words under the common quarter turn. -/
def oddRotWord (k : ℕ) : F2Word :=
  (boundaryWordOf (oddBottom (oddRun k)) (oddRight (oddRun k))).map Unit4.mulI

def evenRotWord (k : ℕ) : F2Word :=
  (boundaryWordOf (evenBottom (evenRun k)) (evenRight (evenRun k))).map Unit4.mulI

/-- The target even Q[1] canonical word is the precise source odd cyclic cut. -/
theorem canonical_even_word (k : ℕ) :
    boundaryWordOf (evenBottom (swapW (oddRun k))) (evenRight (swapW (oddRun k))) =
      (oddRotWord k).rotate (oddCut k) := by
  have h := pseudoBoundaryWord_rotation (oddBottom (oddRun k)) (oddRight (oddRun k))
  change boundaryWordOf ((oddRight (oddRun k)).map Unit4.mulNegI)
    ((oddBottom (oddRun k)).map Unit4.mulI) = (oddRotWord k).rotate (oddCut k) at h
  rw [(TwoOneCanonicalBoundaryJ1.exchanged_words (oddRun k)).2.2.1, (TwoOneCanonicalBoundaryJ1.exchanged_words (oddRun k)).2.2.2] at h
  exact h

/-- The target odd P[0] canonical word is the precise source even cyclic cut. -/
theorem canonical_odd_word (k : ℕ) :
    boundaryWordOf (oddBottom (swapW (evenRun k))) (oddRight (swapW (evenRun k))) =
      (evenRotWord k).rotate (evenCut k) := by
  have h := pseudoBoundaryWord_rotation (evenBottom (evenRun k)) (evenRight (evenRun k))
  change boundaryWordOf ((evenRight (evenRun k)).map Unit4.mulNegI)
    ((evenBottom (evenRun k)).map Unit4.mulI) = (evenRotWord k).rotate (evenCut k) at h
  rw [(TwoOneCanonicalBoundaryJ1.exchanged_words (evenRun k)).1, (TwoOneCanonicalBoundaryJ1.exchanged_words (evenRun k)).2.1] at h
  exact h

/-- Both cut displacements give the actual target Q[1] and P[0] placements. -/
theorem canonical_starts (k : ℕ) :
    rotI ((evenP (exitWord k)).getD 2 0) + turnOffset k + F2Word.sum ((oddRotWord k).take (oddCut k)) =
      (oddQ (twoExit k)).getD 1 0 ∧
    rotI ((evenQ (exitWord k)).getD 0 0) + turnOffset k + F2Word.sum ((evenRotWord k).take (evenCut k)) =
      (oddP (twoExit k)).getD 0 0 := by
  have ho := sum_oddRight (oddRun k)
  have he := sum_evenRight (evenRun k)
  change F2Word.sum (oddRight (oddRun k)) - gOne = texV2 (fracOdd (oddRun k)) at ho
  change F2Word.sum (evenRight (evenRun k)) - gOne = texV2 (fracEven (evenRun k)) at he
  have ho' := sub_eq_iff_eq_add.mp ho
  have he' := sub_eq_iff_eq_add.mp he
  have hfo : fracOdd (oddRun k) = ⟨1, den k⟩ := by
    dsimp [fracOdd, oddRun, den, halfDen]
    rw [BaseTileProps.cur_odd_three]
    congr 1
  have hfe : fracEven (evenRun k) = ⟨1, den k - 1⟩ := by
    dsimp [fracEven, evenRun, den, halfDen]
    rw [BaseTileProps.cur_even_three]
    congr 1
    ring
  rw [show F2Word.sum ((oddRotWord k).take (oddCut k)) = rotI (F2Word.sum (oddRight (oddRun k))) from TwoOneCanonicalBoundaryJ1.cut_sum _ _]
  rw [show F2Word.sum ((evenRotWord k).take (evenCut k)) = rotI (F2Word.sum (evenRight (evenRun k))) from TwoOneCanonicalBoundaryJ1.cut_sum _ _]
  rw [ho', he', hfo, hfe]
  rw [(literal_placements k).1, (literal_placements k).2.1,
    (target_placements k).1, (target_placements k).2.1, (target_placements k).2.2]
  constructor <;> ext <;> simp [rotI, texV2, gOne] <;> ring

/-- The empty-register case of the actual swapped register table. -/
theorem zero_registers : regsAt (twoExit 0) = (some [], some [Digit.two]) := by
  simpa using target_registers 0

/-- Both canonical words are boundary walks from the actual Q[1] and P[0] offsets. -/
theorem canonical_placed_boundaries (k : ℕ) :
    IsBoundaryFrom (targetEvenCells k) ((oddQ (twoExit k)).getD 1 0)
      (boundaryWordOf (evenBottom (swapW (oddRun k))) (evenRight (swapW (oddRun k)))) ∧
    IsBoundaryFrom (targetOddCells k) ((oddP (twoExit k)).getD 0 0)
      (boundaryWordOf (oddBottom (swapW (evenRun k))) (oddRight (swapW (evenRun k)))) := by
  have hbO : IsBoundaryFrom (targetEvenCells k) (rotI ((evenP (exitWord k)).getD 2 0) + turnOffset k)
      (oddRotWord k) := by
    have h : oddBottom (oddRun k) = gH (hWordOf (oddRun k) false) := RegisterLink.oddBottom_eq_gH (oddRun k)
    rw [oddRotWord, h]
    exact (target_boundary_words k).1
  have hbE : IsBoundaryFrom (targetOddCells k) (rotI ((evenQ (exitWord k)).getD 0 0) + turnOffset k)
      (evenRotWord k) := by
    have h : evenBottom (evenRun k) = gH (hWordOf (evenRun k) true) := RegisterLink.evenBottom_eq_gH (evenRun k)
    rw [evenRotWord, h]
    exact (target_boundary_words k).2
  have hlo : oddCut k ≤ (oddRotWord k).length := by
    simp only [oddCut, oddRotWord, List.length_map, boundaryWordOf, List.length_append,
      F2Word.hat, F2Word.rev, List.length_reverse]
    omega
  have hle : evenCut k ≤ (evenRotWord k).length := by
    simp only [evenCut, evenRotWord, List.length_map, boundaryWordOf, List.length_append,
      F2Word.hat, F2Word.rev, List.length_reverse]
    omega
  have ho := isBoundaryFrom_rotate _ _ _ hbO (oddCut k) hlo
  have he := isBoundaryFrom_rotate _ _ _ hbE (evenCut k) hle
  rw [← canonical_even_word, (canonical_starts k).1] at ho
  rw [← canonical_odd_word, (canonical_starts k).2] at he
  exact ⟨ho, he⟩

/-- The checked block on target Q[1]'s canonical even right and P[0]'s reversed odd right paths. -/
theorem canonical_side_sublists (k : ℕ) :
    (targetBlock k).Sublist
      (edgesFrom ((oddQ (twoExit k)).getD 1 0 + F2Word.sum (evenBottom (swapW (oddRun k))))
        (evenRight (swapW (oddRun k)))) ∧
    (targetBlock k).Sublist
      (edgesFrom ((oddP (twoExit k)).getD 0 0) ((oddRight (swapW (evenRun k))).reverse)) := by
  have heq : F2Word.sum (evenBottom (swapW (oddRun k))) = -rotI (F2Word.sum (oddRight (oddRun k))) := by
    rw [← (TwoOneCanonicalBoundaryJ1.exchanged_words (oddRun k)).2.2.1]
    ext <;> simp [sum_fst_mulNegI, sum_snd_mulNegI, rotI]
  have hstart : rotI ((evenP (exitWord k)).getD 2 0) + turnOffset k =
      (oddQ (twoExit k)).getD 1 0 + F2Word.sum (evenBottom (swapW (oddRun k))) := by
    rw [heq]
    have h := (canonical_starts k).1
    rw [show F2Word.sum ((oddRotWord k).take (oddCut k)) =
      rotI (F2Word.sum (oddRight (oddRun k))) from TwoOneCanonicalBoundaryJ1.cut_sum _ _] at h
    rw [← h]
    abel
  have hend : rotI ((evenQ (exitWord k)).getD 0 0 + F2Word.sum (evenRight (evenRun k))) + turnOffset k =
      (oddP (twoExit k)).getD 0 0 := by
    rw [(target_path_starts k).2, (target_placements k).2.1]
  have ho : oddBottom (oddRun k) = gH (hWordOf (oddRun k) false) := RegisterLink.oddBottom_eq_gH (oddRun k)
  have he : evenBottom (evenRun k) = gH (hWordOf (evenRun k) true) := RegisterLink.evenBottom_eq_gH (evenRun k)
  have hq := (target_ordered_sublists k).1
  have hp := (target_ordered_sublists k).2
  rw [hstart] at hq
  rw [hend] at hp
  rw [← (TwoOneCanonicalBoundaryJ1.exchanged_words (oddRun k)).2.2.2, ho, ← (TwoOneCanonicalBoundaryJ1.exchanged_words (evenRun k)).2.1, he]
  simpa only [Bp, Dp, List.map_reverse] using And.intro hq hp

end FLatticePaper.Tiles.TwoThreeCanonicalBoundaryJ1
