import FLatticePaper.Tiles.TwoOneOrderedPhysicalJ1
import FLatticePaper.Tiles.PackRotate
import FLatticePaper.Tiles.BaseWalkSums

/-! Canonical word and start normalization for the first swapped ordinary pair. -/

namespace FLatticePaper.Tiles.TwoOneCanonicalBoundaryJ1

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak JointRot
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeOneHorizontal
open BoundaryTransport BoundaryWalks StandardBoundary StackedPaths TwoOneOrderedPhysicalJ1

/-- The source-even and source-odd cuts after the first three sides. -/
def evenCut (k : ℕ) : ℕ :=
  (evenBottom (run k)).length + (evenRight (run k)).length + (evenBottom (run k)).length

def oddCut (k : ℕ) : ℕ :=
  (oddBottom (run k)).length + (oddRight (run k)).length + (oddBottom (run k)).length

/-- The full source boundary words, read after the common quarter turn. -/
def evenRotWord (k : ℕ) : F2Word :=
  (boundaryWordOf (evenBottom (run k)) (evenRight (run k))).map Unit4.mulI

def oddRotWord (k : ℕ) : F2Word :=
  (boundaryWordOf (oddBottom (run k)) (oddRight (run k))).map Unit4.mulI

/-- Standard bottom and right words exchange exactly under word swapping. -/
theorem exchanged_words (w : Word) :
    (evenRight w).map Unit4.mulNegI = oddBottom (swapW w) ∧
    (evenBottom w).map Unit4.mulI = oddRight (swapW w) ∧
    (oddRight w).map Unit4.mulNegI = evenBottom (swapW w) ∧
    (oddBottom w).map Unit4.mulI = evenRight (swapW w) := by
  constructor
  · change (((bottomEdges (swapW w)).1).map Unit4.mulI).map Unit4.mulNegI = _
    exact map_mulI_mulNegI _
  constructor
  · change ((bottomEdges w).2).map Unit4.mulI = ((bottomEdges (swapW (swapW w))).2).map Unit4.mulI
    rw [swapW_swapW']
  constructor
  · change (((bottomEdges (swapW w)).2).map Unit4.mulI).map Unit4.mulNegI = _
    exact map_mulI_mulNegI _
  · change ((bottomEdges w).1).map Unit4.mulI = ((bottomEdges (swapW (swapW w))).1).map Unit4.mulI
    rw [swapW_swapW']

/-- The actual target P[0] odd word is the exact indicated cyclic cut. -/
theorem canonical_odd_word (k : ℕ) :
    boundaryWordOf (oddBottom (swapW (run k))) (oddRight (swapW (run k))) =
      (evenRotWord k).rotate (evenCut k) := by
  have h := pseudoBoundaryWord_rotation (evenBottom (run k)) (evenRight (run k))
  change boundaryWordOf ((evenRight (run k)).map Unit4.mulNegI)
    ((evenBottom (run k)).map Unit4.mulI) = (evenRotWord k).rotate (evenCut k) at h
  rw [(exchanged_words (run k)).1, (exchanged_words (run k)).2.1] at h
  exact h

/-- The actual target Q[0] even word is the exact indicated cyclic cut. -/
theorem canonical_even_word (k : ℕ) :
    boundaryWordOf (evenBottom (swapW (run k))) (evenRight (swapW (run k))) =
      (oddRotWord k).rotate (oddCut k) := by
  have h := pseudoBoundaryWord_rotation (oddBottom (run k)) (oddRight (run k))
  change boundaryWordOf ((oddRight (run k)).map Unit4.mulNegI)
    ((oddBottom (run k)).map Unit4.mulI) = (oddRotWord k).rotate (oddCut k) at h
  rw [(exchanged_words (run k)).2.2.1, (exchanged_words (run k)).2.2.2] at h
  exact h

/-- The cut displacement is the quarter turn of the original right-side sum. -/
theorem cut_sum (w1 w2 : F2Word) :
    F2Word.sum (((boundaryWordOf w1 w2).map Unit4.mulI).take (w1.length + w2.length + w1.length)) =
      rotI (F2Word.sum w2) := by
  have hlen : w1.length + w2.length + w1.length =
      (w1 ++ w2 ++ F2Word.hat (F2Word.rev w1)).length := by
    simp [F2Word.hat, F2Word.rev, Nat.add_assoc]
  rw [hlen]
  have ht : (boundaryWordOf w1 w2).take (w1 ++ w2 ++ F2Word.hat (F2Word.rev w1)).length =
      w1 ++ w2 ++ F2Word.hat (F2Word.rev w1) := by
    have hw : boundaryWordOf w1 w2 =
        (w1 ++ w2 ++ F2Word.hat (F2Word.rev w1)) ++ F2Word.hat (F2Word.rev w2) := by
      simp [boundaryWordOf, List.append_assoc]
    rw [hw, List.take_left' rfl]
  rw [← List.map_take, ht, F2Word_sum_map_mulI]
  rw [F2Word_sum_append, F2Word_sum_append, F2Word_sum_hat, F2Word_sum_rev]
  congr 1
  abel

/-- The two cyclic-cut starts are exactly the placed target P[0] and Q[0] starts. -/
theorem canonical_starts (k : ℕ) :
    rotI ((oddQ (exitWord k)).getD 2 0) + turnOffset k + F2Word.sum ((evenRotWord k).take (evenCut k)) =
      (evenP (twoExit k)).getD 0 0 ∧
    rotI ((oddP (exitWord k)).getD 0 0) + turnOffset k + F2Word.sum ((oddRotWord k).take (oddCut k)) =
      (evenQ (twoExit k)).getD 0 0 := by
  have he := sum_evenRight (run k)
  have ho := sum_oddRight (run k)
  change F2Word.sum (evenRight (run k)) - gOne = texV2 (fracEven (run k)) at he
  change F2Word.sum (oddRight (run k)) - gOne = texV2 (fracOdd (run k)) at ho
  have he' := sub_eq_iff_eq_add.mp he
  have ho' := sub_eq_iff_eq_add.mp ho
  have hfe : fracEven (run k) = ⟨1, denominator k + 1⟩ := by
    dsimp [fracEven, run, denominator]
    rw [BaseTileProps.cur_even_three]
    congr 1
  have hfo : fracOdd (run k) = ⟨1, denominator k⟩ := BaseTileProps.cur_odd_three (k + 1)
  rw [show F2Word.sum ((evenRotWord k).take (evenCut k)) = rotI (F2Word.sum (evenRight (run k))) from cut_sum _ _]
  rw [show F2Word.sum ((oddRotWord k).take (oddCut k)) = rotI (F2Word.sum (oddRight (run k))) from cut_sum _ _]
  rw [he', ho', hfe, hfo]
  rw [(literal_placements k).1, (literal_placements k).2.1,
    (target_placements k).1, (target_placements k).2.1, (target_placements k).2.2]
  constructor <;> ext <;> simp [rotI, texV2, gOne] <;> ring

/-- The generic rotated-boundary theorem applies to both actual source parents. -/
theorem canonical_unplaced_exists (k : ℕ) :
    (∃ c, IsBoundaryFrom (rotCells (cellTileOf (evenTile (run k)))) c
      (boundaryWordOf (oddBottom (swapW (run k))) (oddRight (swapW (run k))))) ∧
    (∃ c, IsBoundaryFrom (rotCells (cellTileOf (oddTile (run k)))) c
      (boundaryWordOf (evenBottom (swapW (run k))) (evenRight (swapW (run k))))) := by
  have he := (isBoundaryWordAt_iff _ _ _).1 ((StandardAll.standardBoundaryWord_all (run k)).2)
  have ho := (isBoundaryWordAt_iff _ _ _).1 ((StandardAll.standardBoundaryWord_all (run k)).1)
  obtain ⟨ce, he'⟩ := isBoundaryFrom_rotCells_word _ _ _ _ he.2
  obtain ⟨co, ho'⟩ := isBoundaryFrom_rotCells_word _ _ _ _ ho.2
  rw [(exchanged_words (run k)).1, (exchanged_words (run k)).2.1] at he'
  rw [(exchanged_words (run k)).2.2.1, (exchanged_words (run k)).2.2.2] at ho'
  exact ⟨⟨ce, he'⟩, ⟨co, ho'⟩⟩

/-- The changed starts give the canonical words on the actual P[0] and Q[0] target copies. -/
theorem canonical_placed_boundaries (k : ℕ) :
    IsBoundaryFrom (targetOddCells k) ((evenP (twoExit k)).getD 0 0)
      (boundaryWordOf (oddBottom (swapW (run k))) (oddRight (swapW (run k)))) ∧
    IsBoundaryFrom (targetEvenCells k) ((evenQ (twoExit k)).getD 0 0)
      (boundaryWordOf (evenBottom (swapW (run k))) (evenRight (swapW (run k)))) := by
  have hbE : IsBoundaryFrom (targetOddCells k) (rotI ((oddQ (exitWord k)).getD 2 0) + turnOffset k)
      (evenRotWord k) := by
    have h : evenBottom (run k) = gH (hWordOf (run k) true) := RegisterLink.evenBottom_eq_gH (run k)
    rw [evenRotWord, h]
    exact (target_boundary_words k).1
  have hbO : IsBoundaryFrom (targetEvenCells k) (rotI ((oddP (exitWord k)).getD 0 0) + turnOffset k)
      (oddRotWord k) := by
    have h : oddBottom (run k) = gH (hWordOf (run k) false) := RegisterLink.oddBottom_eq_gH (run k)
    rw [oddRotWord, h]
    exact (target_boundary_words k).2
  have hle : evenCut k ≤ (evenRotWord k).length := by
    simp only [evenCut, evenRotWord, List.length_map, boundaryWordOf, List.length_append,
      F2Word.hat, F2Word.rev, List.length_reverse]
    omega
  have hlo : oddCut k ≤ (oddRotWord k).length := by
    simp only [oddCut, oddRotWord, List.length_map, boundaryWordOf, List.length_append,
      F2Word.hat, F2Word.rev, List.length_reverse]
    omega
  have he := isBoundaryFrom_rotate _ _ _ hbE (evenCut k) hle
  have ho := isBoundaryFrom_rotate _ _ _ hbO (oddCut k) hlo
  rw [← canonical_odd_word, (canonical_starts k).1] at he
  rw [← canonical_even_word, (canonical_starts k).2] at ho
  exact ⟨he, ho⟩

/-- The checked common block on the canonical odd right side and reversed even right side. -/
theorem canonical_side_sublists (k : ℕ) :
    (targetBlock k).Sublist
      (edgesFrom ((evenP (twoExit k)).getD 0 0 + F2Word.sum (oddBottom (swapW (run k))))
        (oddRight (swapW (run k)))) ∧
    (targetBlock k).Sublist
      (edgesFrom ((evenQ (twoExit k)).getD 0 0) ((evenRight (swapW (run k))).reverse)) := by
  have heq : F2Word.sum (oddBottom (swapW (run k))) = -rotI (F2Word.sum (evenRight (run k))) := by
    rw [← (exchanged_words (run k)).1]
    ext <;> simp [sum_fst_mulNegI, sum_snd_mulNegI, rotI]
  have hstart : rotI ((oddQ (exitWord k)).getD 2 0) + turnOffset k =
      (evenP (twoExit k)).getD 0 0 + F2Word.sum (oddBottom (swapW (run k))) := by
    rw [heq]
    have h := (canonical_starts k).1
    rw [show F2Word.sum ((evenRotWord k).take (evenCut k)) =
      rotI (F2Word.sum (evenRight (run k))) from cut_sum _ _] at h
    rw [← h]
    abel
  have hend : rotI ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddRight (run k))) + turnOffset k =
      (evenQ (twoExit k)).getD 0 0 := by
    rw [(target_path_starts k).2, (target_placements k).2.1]
  have he : evenBottom (run k) = gH (hWordOf (run k) true) := RegisterLink.evenBottom_eq_gH (run k)
  have ho : oddBottom (run k) = gH (hWordOf (run k) false) := RegisterLink.oddBottom_eq_gH (run k)
  have hq := (target_ordered_sublists k).1
  have hp := (target_ordered_sublists k).2
  rw [hstart] at hq
  rw [hend] at hp
  rw [← (exchanged_words (run k)).2.1, he, ← (exchanged_words (run k)).2.2.2, ho]
  simpa only [Bp, Dp, List.map_reverse] using And.intro hq hp

end FLatticePaper.Tiles.TwoOneCanonicalBoundaryJ1
