import FLatticePaper.Tiles.StackedFormD
import FLatticePaper.Tiles.FamilyWalks
import FLatticePaper.Tiles.StackedPaths
import FLatticePaper.Tiles.WalkDecomp

/-! # Mixed stacked contacts at the first base-prefix exit

The first nonbase word has two standard children whose mixed contacts lie on
opposite strands. The horizontal walks of the pure staircase family use the
facing displacement `(1, 0)`.
-/

namespace FLatticePaper.Tiles.StackedFormDBase

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open ChildGlue ClosedPathAssembly ClosedPathCycle MixedOverlapStrings

private def oneRow (a b : Site) : Prop :=
  ∀ x ∈ oddTile [], x + a - b ∈ evenTile [] →
    StackedFormD.StackedAt [] [] x (x + a - b)

private instance (a b : Site) : Decidable (oneRow a b) := by
  unfold oneRow StackedFormD.StackedAt oddStr evenStr strSet
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem odd_one_rows (i : Fin 2) (j : Fin 4) :
    oneRow ((oddP [Digit.one]).getD i 0) ((oddQ [Digit.one]).getD j 0) := by
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem even_one_rows (i : Fin 4) (j : Fin 2) :
    oneRow ((evenP [Digit.one]).getD i 0) ((evenQ [Digit.one]).getD j 0) := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem on_stacked_of_one_row (a b z : Site) (h : oneRow a b)
    (hp : z ∈ shift (oddTile []) a) (hq : z ∈ shift (evenTile []) b) :
    AltItem5.OnStackedPair [] [] a b z := by
  rw [Standard.mem_shift] at hp hq
  have hs := h (z - a) hp (by simpa only [sub_add_cancel] using hq)
  simpa only [StackedFormD.StackedAt, AltItem5.OnStackedPair,
    AltItem5.mem_shiftS_iff', sub_add_cancel] using hs

/-- Mixed contacts of the odd standard child at the first nonbase word. -/
theorem stackedMixedOdd_one : AltItem5.StackedMixedOdd [Digit.one] := by
  intro u v hr _ _ a ha b hb z hz
  simp only [regsAt, regRun, regStep, Prod.mk.injEq, Option.some.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨i, hi, rfl⟩ := exists_getD_of_mem _ ha
  obtain ⟨j, hj, rfl⟩ := exists_getD_of_mem _ hb
  change i < (oddP [Digit.one]).length at hi
  change j < (oddQ [Digit.one]).length at hj
  rw [oddP_length] at hi
  rw [oddQ_length] at hj
  obtain ⟨hp, hq⟩ := AltItem5.sharedVerts_mem _ _ _ _ z hz
  exact on_stacked_of_one_row _ _ z (odd_one_rows ⟨i, hi⟩ ⟨j, hj⟩) hp hq

/-- Mixed contacts of the even standard child at the first nonbase word. -/
theorem stackedMixedEven_one :
    ∀ u v : Word, regsAt [Digit.one] = (some u, some v) →
      (stateAt [Digit.one]).tOdd = oddTile u → (stateAt [Digit.one]).tEven = evenTile v →
      ∀ a ∈ MixedPieces.pOffsetsEven (phase [Digit.one] == 1)
        (parentsAt [Digit.one]).odd (parentsAt [Digit.one]).even,
      ∀ b ∈ MixedPieces.qOffsetsEven (phase [Digit.one] == 1)
        (parentsAt [Digit.one]).odd (parentsAt [Digit.one]).even,
      ∀ z ∈ AltItem5.sharedVerts (shift (cellTileOf (oddTile u)) a)
          (shift (cellTileOf (evenTile v)) b), AltItem5.OnStackedPair u v a b z := by
  intro u v hr _ _ a ha b hb z hz
  simp only [regsAt, regRun, regStep, Prod.mk.injEq, Option.some.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨i, hi, rfl⟩ := exists_getD_of_mem _ ha
  obtain ⟨j, hj, rfl⟩ := exists_getD_of_mem _ hb
  change i < (evenP [Digit.one]).length at hi
  change j < (evenQ [Digit.one]).length at hj
  rw [evenP_length] at hi
  rw [evenQ_length] at hj
  obtain ⟨hp, hq⟩ := AltItem5.sharedVerts_mem _ _ _ _ z hz
  exact on_stacked_of_one_row _ _ z (even_one_rows ⟨i, hi⟩ ⟨j, hj⟩) hp hq

/-- After a run of threes followed by one, both registers come from that run. -/
theorem registers_three_run_one (k : ℕ) :
    regsAt (List.replicate k Digit.three ++ [Digit.one]) =
      (some (List.replicate k Digit.three), some (List.replicate k Digit.three)) := by
  rw [WeakStepPaper.regsAt_snoc]
  rfl

/-- After a positive run of threes followed by two, the even register is the preceding run. -/
theorem registers_three_run_two (k : ℕ) :
    regsAt (List.replicate (k + 1) Digit.three ++ [Digit.two]) =
      (some (List.replicate (k + 1) Digit.three), some (List.replicate k Digit.three)) := by
  have prev : (regsAt (List.replicate (k + 1) Digit.three)).2 =
      some (List.replicate k Digit.three) := by
    rw [List.replicate_succ', WeakStepPaper.regsAt_snoc]
    rfl
  rw [WeakStepPaper.regsAt_snoc]
  simp only [regStep, prev]

/-- Swapping two and three carries the first exit from a three-run to the corresponding two-run. -/
theorem swap_three_run_one (k : ℕ) :
    swapW (List.replicate k Digit.three ++ [Digit.one]) =
      List.replicate k Digit.two ++ [Digit.one] := by
  simp [swapW, Digit.swapTwoThree, List.map_replicate]

/-- Swapping two and three carries the second exit from a three-run to the corresponding two-run. -/
theorem swap_three_run_two (k : ℕ) :
    swapW (List.replicate (k + 1) Digit.three ++ [Digit.two]) =
      List.replicate (k + 1) Digit.two ++ [Digit.three] := by
  simp [swapW, Digit.swapTwoThree, List.map_replicate]

/-- The vertices of a horizontal eastward walk form the corresponding interval. -/
theorem mem_walk_replicate_one (n : ℕ) (c z : Site) :
    z ∈ F2Word.walk c (List.replicate n Unit4.one) ↔
      z.2 = c.2 ∧ c.1 ≤ z.1 ∧ z.1 ≤ c.1 + n := by
  induction n generalizing c with
  | zero =>
    simp only [List.replicate_zero, WalkDecomp.walk_nil, List.mem_singleton,
      Prod.ext_iff, Nat.cast_zero, add_zero]
    omega
  | succ n ih =>
    rw [List.replicate_succ, WalkDecomp.walk_cons, List.mem_cons, ih]
    simp only [Unit4.vec, Prod.fst_add, Prod.snd_add, Prod.ext_iff, Nat.cast_succ]
    omega

/-- The facing intersection for `q p^k`, with starts separated by `(1, 0)`. -/
theorem staircase_facing_intersection (k : ℕ) (z : Site) :
    z ∈ F2Word.walk 0 (StackedPaths.Bp (Letter.q :: List.replicate k Letter.p)) ∧
      z - (1, 0) ∈ F2Word.walk 0 (StackedPaths.Dp (Letter.q :: List.replicate k Letter.p)) ↔
    z.2 = 0 ∧ 1 ≤ z.1 ∧ z.1 ≤ 2 * (k : ℤ) + 1 := by
  simp only [StackedPaths.Bp, StackedPaths.Dp, FamilyWalks.gH_q_p_pow,
    List.reverse_replicate, mem_walk_replicate_one, Prod.fst_zero, Prod.snd_zero,
    Prod.fst_sub, Prod.snd_sub, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat]
  omega

end FLatticePaper.Tiles.StackedFormDBase
