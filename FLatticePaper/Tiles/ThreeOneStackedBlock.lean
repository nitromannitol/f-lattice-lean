import FLatticePaper.Tiles.ThreeOneHorizontal
import FLatticePaper.Tiles.SpecialCells
import FLatticePaper.Tiles.StackedPaths
import FLatticePaper.Tiles.FamilyWalks
import FLatticePaper.Tiles.WalkRows
import FLatticePaper.Tiles.StandardBoundary

/-! # The common block at the first three-run exit

For the odd-first horizontal `j=1` pair, the manuscript's two non-reversed
binary strings are `QQ` and `vQ`; the stacked binary word is `(QQ)(vQ)`.
The boundary words of the two selected copies have a common eastward block.
-/

namespace FLatticePaper.Tiles.ThreeOneStackedBlock

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeOneHorizontal
open StandardBoundary StackedPaths

/-- The degenerate parent word `v = q p^(k+1)`. -/
def vWord (k : ℕ) : BinaryWord := Letter.q :: List.replicate (k + 1) Letter.p

/-- The even parent's horizontal word `Q = q p^(k+2)`. -/
def qWord (k : ℕ) : BinaryWord := Letter.q :: List.replicate (k + 2) Letter.p

/-- The odd parent's horizontal word `P = vQ`. -/
def pWord (k : ℕ) : BinaryWord := vWord k ++ qWord k

/-- The odd-first manuscript table's stacked binary word `(QQ)(vQ)`. -/
def stackedWord (k : ℕ) : BinaryWord := (qWord k ++ qWord k) ++ pWord k

/-- The horizontal common unit-step block. -/
def commonBlock (k : ℕ) : F2Word := List.replicate (2 * (k + 2)) Unit4.one

/-- The actual parent register words are exactly `P = vQ` and `Q`. -/
theorem register_words (k : ℕ) :
    hWordOf (run k) false = pWord k ∧ hWordOf (run k) true = qWord k := by
  constructor
  · simpa [run, pWord, vWord, qWord, List.append_assoc, Nat.add_assoc] using
      SpecialCells.hWord_three_false (k + 1)
  · simpa [run, qWord, Nat.add_assoc] using SpecialCells.hWord_three_true (k + 1)

private theorem v_last (k : ℕ) : (vWord k).getLast? = some Letter.p := by
  apply List.getLast?_eq_some_iff.mpr
  refine ⟨Letter.q :: List.replicate k Letter.p, ?_⟩
  simp only [vWord, List.replicate_succ', List.cons_append]

private theorem q_last (k : ℕ) : (qWord k).getLast? = some Letter.p := by
  apply List.getLast?_eq_some_iff.mpr
  refine ⟨Letter.q :: List.replicate (k + 1) Letter.p, ?_⟩
  simp only [qWord, List.replicate_succ', List.cons_append]

private theorem append_last (a b : BinaryWord) (hb : b.getLast? = some Letter.p) :
    (a ++ b).getLast? = some Letter.p := by
  obtain ⟨b', hb'⟩ := List.getLast?_eq_some_iff.mp hb
  apply List.getLast?_eq_some_iff.mpr
  refine ⟨a ++ b', ?_⟩
  rw [hb', List.append_assoc]

private theorem q_head (k : ℕ) : (qWord k).head? = some Letter.q := by
  simp [qWord]

/-- Both orientations of `Q` and the reversed `v` are horizontal unit words. -/
theorem q_and_v_steps (k : ℕ) :
    Bp (qWord k) = List.replicate (2 * (k + 2) + 1) Unit4.one ∧
    Dp (qWord k) = List.replicate (2 * (k + 2) + 1) Unit4.one ∧
    Dp (vWord k) = List.replicate (2 * (k + 1) + 1) Unit4.one := by
  simp [Bp, Dp, qWord, vWord, FamilyWalks.gH_q_p_pow]

/-- The `vQ` join puts the reversed `Q` at the start of the odd parent's path. -/
theorem p_reverse_join (k : ℕ) :
    Dp (pWord k) = Dp (qWord k) ++ [Unit4.i] ++ Dp (vWord k) := by
  exact Dp_join (vWord k) (qWord k) (v_last k) (q_head k)

/-- The exact common block occurs after one step in `B(Q)` and at the start of `D(P)`. -/
theorem parent_path_blocks (k : ℕ) :
    Bp (qWord k) = [Unit4.one] ++ commonBlock k ∧
    Dp (pWord k) = commonBlock k ++ [Unit4.one] ++ [Unit4.i] ++ Dp (vWord k) := by
  obtain ⟨hb, hd, _⟩ := q_and_v_steps k
  constructor
  · rw [hb]
    simp [commonBlock, List.replicate_succ]
  · rw [p_reverse_join, hd]
    simp [commonBlock, List.replicate_succ', List.append_assoc]

/-- The first `Q` and last `P` occurrences in the manuscript's stacked word. -/
theorem stacked_binary_placements (k : ℕ) :
    stackedWord k = qWord k ++ (qWord k ++ pWord k) ∧
    stackedWord k = (qWord k ++ qWord k) ++ (vWord k ++ qWord k) := by
  simp [stackedWord, pWord, List.append_assoc]

/-- Joining `QQ` to `vQ` locates both relevant paths in the stacked word. -/
theorem stacked_path_joins (k : ℕ) :
    Bp (stackedWord k) = Bp (qWord k) ++ [Unit4.i] ++ Bp (qWord k ++ pWord k) ∧
    Dp (stackedWord k) = Dp (pWord k) ++ [Unit4.i] ++ Dp (qWord k ++ qWord k) := by
  constructor
  · rw [(stacked_binary_placements k).1]
    apply Bp_join
    · exact q_last k
    · simp [qWord]
  · rw [stackedWord]
    apply Dp_join
    · exact append_last (qWord k) (qWord k) (q_last k)
    · simp [pWord, vWord]

/-- The same literal common block occurs in both oriented paths of the stacked word. -/
theorem stacked_path_blocks (k : ℕ) :
    Bp (stackedWord k) = [Unit4.one] ++ commonBlock k ++ [Unit4.i] ++ Bp (qWord k ++ pWord k) ∧
    Dp (stackedWord k) = commonBlock k ++ [Unit4.one] ++ [Unit4.i] ++ Dp (vWord k) ++
      [Unit4.i] ++ Dp (qWord k ++ qWord k) := by
  rw [(stacked_path_joins k).1, (stacked_path_joins k).2,
    (parent_path_blocks k).1, (parent_path_blocks k).2]
  simp [List.append_assoc]

/-- In normalized coordinates the same block of edges is a sublist of both parent walks. -/
theorem common_edge_block (k : ℕ) :
    (edgesFrom gOne (commonBlock k)).Sublist (edgesFrom 0 (Bp (qWord k))) ∧
    (edgesFrom gOne (commonBlock k)).Sublist (edgesFrom gOne (Dp (pWord k))) := by
  constructor
  · rw [(parent_path_blocks k).1, edgesFrom_append]
    have hsum : (0 : GInt) + F2Word.sum [Unit4.one] = gOne := by
      simp [F2Word.sum, Unit4.vec, gOne]
    rw [hsum]
    exact List.sublist_append_right _ _
  · have hword : Dp (pWord k) =
        commonBlock k ++ ([Unit4.one] ++ ([Unit4.i] ++ Dp (vWord k))) := by
      simpa only [List.append_assoc] using (parent_path_blocks k).2
    rw [hword, edgesFrom_append]
    exact List.sublist_append_left _ _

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

private theorem odd_right_sum (k : ℕ) :
    F2Word.sum (oddRight (run k)) = texV2 (fracOdd (run k)) + gOne := by
  have h := sum_oddRight (run k)
  change F2Word.sum (oddRight (run k)) - gOne = texV2 (fracOdd (run k)) at h
  exact sub_eq_iff_eq_add.mp h

/-- The matched block starts at `Q[2] + 1`, exactly the top-path anchor of `P[0]`. -/
theorem actual_block_start (k : ℕ) :
    (oddQ (exitWord k)).getD 2 0 + gOne =
      (oddP (exitWord k)).getD 0 0 + F2Word.sum (oddRight (run k)) ∧
    (oddQ (exitWord k)).getD 2 0 + gOne = (2 - denominator k, denominator k + 1) := by
  rw [p_table, q_table, odd_right_sum]
  have hfrac : fracOdd (run k) = ⟨1, denominator k⟩ := BaseTileProps.cur_odd_three (k + 1)
  rw [hfrac]
  constructor <;> ext <;> simp [texV2, gOne] <;> ring

end FLatticePaper.Tiles.ThreeOneStackedBlock
