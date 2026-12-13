import FLatticePaper.Tiles.ThreeTwoEven
import FLatticePaper.Tiles.SpecialCells
import FLatticePaper.Tiles.StackedPaths
import FLatticePaper.Tiles.FamilyWalks
import FLatticePaper.Tiles.WalkRows
import FLatticePaper.Tiles.StandardBoundary

/-! # The common block at the second three-run exit

For the even child of `3^(k+1)2`, the horizontal pair uses P[2] and Q[0].
The even-first manuscript table gives the binary strings `QQp` and `QQ`.
The source below identifies their first horizontal common unit-step block.
-/

namespace FLatticePaper.Tiles.ThreeTwoStackedBlock

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeTwoEven
open StandardBoundary StackedPaths

/-- The even parent's horizontal word `Q = q p^(k+1)`. -/
def qWord (k : ℕ) : BinaryWord := Letter.q :: List.replicate (k + 1) Letter.p

/-- The word `Qp = q p^(k+2)`. -/
def qpWord (k : ℕ) : BinaryWord := Letter.q :: List.replicate (k + 2) Letter.p

/-- The odd parent's horizontal word `P = Q(Qp)`. -/
def pWord (k : ℕ) : BinaryWord := qWord k ++ qpWord k

/-- The even-first manuscript table's stacked word `(QQp)(QQ)`. -/
def stackedWord (k : ℕ) : BinaryWord := pWord k ++ (qWord k ++ qWord k)

/-- The block has `d - 2 = 2(k+1)` eastward steps. -/
def commonBlock (k : ℕ) : F2Word := List.replicate (2 * (k + 1)) Unit4.one

/-- The two actual registers and their literal horizontal binary words. -/
theorem register_words (k : ℕ) :
    regsAt (exitWord k) = (some (oddRun k), some (evenRun k)) ∧
    hWordOf (oddRun k) false = pWord k ∧ hWordOf (evenRun k) true = qWord k := by
  refine ⟨ThreeTwoEven.registers_exit k, ?_, ?_⟩
  · simpa [oddRun, pWord, qWord, qpWord, List.append_assoc, Nat.add_assoc] using
      SpecialCells.hWord_three_false (k + 1)
  · simpa [evenRun, qWord] using SpecialCells.hWord_three_true k

/-- `Qp` is literally `Q` followed by one binary `p`. -/
theorem qp_word (k : ℕ) : qpWord k = qWord k ++ [Letter.p] := by
  simp [qpWord, qWord, List.replicate_succ', List.append_assoc]

/-- The block's step count is the actual denominator minus two. -/
theorem common_block_length (k : ℕ) : ((2 * (k + 1) : ℕ) : ℤ) = den k - 2 := by
  simp [den, halfDen, Nat.cast_add, Nat.cast_mul]
  ring

private theorem q_last (k : ℕ) : (qWord k).getLast? = some Letter.p := by
  apply List.getLast?_eq_some_iff.mpr
  refine ⟨Letter.q :: List.replicate k Letter.p, ?_⟩
  simp only [qWord, List.replicate_succ', List.cons_append]

private theorem qp_last (k : ℕ) : (qpWord k).getLast? = some Letter.p := by
  rw [qp_word]
  exact List.getLast?_concat

private theorem append_last (a b : BinaryWord) (hb : b.getLast? = some Letter.p) :
    (a ++ b).getLast? = some Letter.p := by
  obtain ⟨b', hb'⟩ := List.getLast?_eq_some_iff.mp hb
  apply List.getLast?_eq_some_iff.mpr
  refine ⟨a ++ b', ?_⟩
  rw [hb', List.append_assoc]

private theorem qp_head (k : ℕ) : (qpWord k).head? = some Letter.q := by
  simp [qpWord]

/-- `B(Q)` and `D(Q)` are the same horizontal unit-step word. -/
theorem q_steps (k : ℕ) :
    Bp (qWord k) = List.replicate (2 * (k + 1) + 1) Unit4.one ∧
    Dp (qWord k) = List.replicate (2 * (k + 1) + 1) Unit4.one := by
  simp [Bp, Dp, qWord, FamilyWalks.gH_q_p_pow]

/-- The first `Q` block in `P = Q(Qp)` precedes the join's vertical step. -/
theorem p_forward_join (k : ℕ) :
    Bp (pWord k) = Bp (qWord k) ++ [Unit4.i] ++ Bp (qpWord k) := by
  exact Bp_join (qWord k) (qpWord k) (q_last k) (qp_head k)

/-- The common block starts after one unit in `B(P)` and at the start of `D(Q)`. -/
theorem parent_path_blocks (k : ℕ) :
    Bp (pWord k) = [Unit4.one] ++ commonBlock k ++ [Unit4.i] ++ Bp (qpWord k) ∧
    Dp (qWord k) = commonBlock k ++ [Unit4.one] := by
  obtain ⟨hb, hd⟩ := q_steps k
  constructor
  · rw [p_forward_join, hb]
    simp [commonBlock, List.replicate_succ, List.append_assoc]
  · rw [hd]
    simp [commonBlock, List.replicate_succ']

/-- The manuscript's binary word has the literal `QQp` and `QQ` factors. -/
theorem stacked_binary_placements (k : ℕ) :
    stackedWord k = (qWord k ++ qWord k ++ [Letter.p]) ++ (qWord k ++ qWord k) ∧
    stackedWord k = (pWord k ++ qWord k) ++ qWord k := by
  simp [stackedWord, pWord, qp_word, List.append_assoc]

/-- Both oriented stacked-word paths begin with the relevant parent path. -/
theorem stacked_path_joins (k : ℕ) :
    Bp (stackedWord k) = Bp (pWord k) ++ [Unit4.i] ++ Bp (qWord k ++ qWord k) ∧
    Dp (stackedWord k) = Dp (qWord k) ++ [Unit4.i] ++ Dp (pWord k ++ qWord k) := by
  constructor
  · rw [stackedWord]
    apply Bp_join
    · exact append_last (qWord k) (qpWord k) (qp_last k)
    · simp [qWord]
  · rw [(stacked_binary_placements k).2]
    apply Dp_join
    · exact append_last (pWord k) (qWord k) (q_last k)
    · simp [qWord]

/-- The common block appears in both unit-step paths of the stacked word. -/
theorem stacked_path_blocks (k : ℕ) :
    Bp (stackedWord k) = [Unit4.one] ++ commonBlock k ++ [Unit4.i] ++ Bp (qpWord k) ++
      [Unit4.i] ++ Bp (qWord k ++ qWord k) ∧
    Dp (stackedWord k) = commonBlock k ++ [Unit4.one] ++ [Unit4.i] ++ Dp (pWord k ++ qWord k) := by
  rw [(stacked_path_joins k).1, (stacked_path_joins k).2,
    (parent_path_blocks k).1, (parent_path_blocks k).2]
  simp [List.append_assoc]

/-- In the normalized pair, this same ordered edge block is a sublist of both walks. -/
theorem common_edge_block (k : ℕ) :
    (edgesFrom gOne (commonBlock k)).Sublist (edgesFrom 0 (Bp (pWord k))) ∧
    (edgesFrom gOne (commonBlock k)).Sublist (edgesFrom gOne (Dp (qWord k))) := by
  constructor
  · have hword : Bp (pWord k) =
        [Unit4.one] ++ (commonBlock k ++ ([Unit4.i] ++ Bp (qpWord k))) := by
      simpa only [List.append_assoc] using (parent_path_blocks k).1
    rw [hword, edgesFrom_append]
    have htail : (edgesFrom gOne (commonBlock k)).Sublist
        (edgesFrom gOne (commonBlock k ++ ([Unit4.i] ++ Bp (qpWord k)))) := by
      rw [edgesFrom_append]
      exact List.sublist_append_left _ _
    have h := htail.trans (List.sublist_append_right (edgesFrom 0 [Unit4.one])
      (edgesFrom gOne (commonBlock k ++ ([Unit4.i] ++ Bp (qpWord k)))))
    simpa [F2Word.sum, Unit4.vec, gOne] using h
  · rw [(parent_path_blocks k).2, edgesFrom_append]
    exact List.sublist_append_left _ _

/-- The same sublists use the literal horizontal words of the actual two registers. -/
theorem actual_normalized_edge_block (k : ℕ) :
    (edgesFrom gOne (commonBlock k)).Sublist
      (edgesFrom 0 (Bp (hWordOf (oddRun k) false))) ∧
    (edgesFrom gOne (commonBlock k)).Sublist
      (edgesFrom gOne (Dp (hWordOf (evenRun k) true))) := by
  rw [(register_words k).2.1, (register_words k).2.2]
  exact common_edge_block k

private theorem even_right_sum (k : ℕ) :
    F2Word.sum (evenRight (evenRun k)) = texV2 (fracEven (evenRun k)) + gOne := by
  have h := sum_evenRight (evenRun k)
  change F2Word.sum (evenRight (evenRun k)) - gOne = texV2 (fracEven (evenRun k)) at h
  exact sub_eq_iff_eq_add.mp h

private theorem even_fraction (k : ℕ) : fracEven (evenRun k) = ⟨1, den k - 1⟩ := by
  dsimp [fracEven, evenRun, den, halfDen]
  rw [BaseTileProps.cur_even_three]
  congr 1
  ring

/-- The matched block starts one unit after P[2], exactly at Q[0]'s top-path anchor. -/
theorem actual_block_start (k : ℕ) :
    (evenP (exitWord k)).getD 2 0 + gOne =
      (evenQ (exitWord k)).getD 0 0 + F2Word.sum (evenRight (evenRun k)) ∧
    (evenP (exitWord k)).getD 2 0 + gOne = (3 - den k, den k) := by
  rw [ThreeTwoEven.p2, ThreeTwoEven.q0, even_right_sum, even_fraction]
  constructor <;> ext <;> simp [texV2, gOne] <;> ring

end FLatticePaper.Tiles.ThreeTwoStackedBlock
