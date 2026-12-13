import FLatticePaper.Tiles.PairedGradeStrips
import FLatticePaper.Tiles.StackedMixedReflection
import FLatticePaper.Tiles.ThreeOneOddGeometry
import FLatticePaper.Tiles.ThreeOneVerticalSides

/-! # Mixed odd-child dispatch at the first exit from a three-run -/

namespace FLatticePaper.Tiles.ThreeOneOddDispatch

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeOneHorizontal

private abbrev p (k i : ℕ) : Site := (oddP (exitWord k)).getD i 0
private abbrev q (k j : ℕ) : Site := (oddQ (exitWord k)).getD j 0
private abbrev childCentre (k : ℕ) : Site := (2 * denominator k + 4, 2 * denominator k + 6)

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

private theorem p_turn (k : ℕ) (i : Fin 2) :
    childCentre k - p k (1 - i.val) = halfTurnCentre (oddTile (run k)) + p k i.val := by
  fin_cases i <;> simp [p, p_table, childCentre, odd_center, Prod.ext_iff] <;> omega

private theorem q_turn (k : ℕ) (j : Fin 4) :
    childCentre k - q k (3 - j.val) = halfTurnCentre (evenTile (run k)) + q k j.val := by
  fin_cases j <;> simp [q, q_table, childCentre, even_center, Prod.ext_iff] <;> omega



private theorem representative00_paired (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (run k)) (p k 0))
    (hq : z ∈ shift (evenTile (run k)) (q k 0)) :
    PairedGradeStrips.Paired (run k) (run k) (z - p k 0) (z - q k 0) := by
  have hden : 2 * denominator k = 4 * ((k : ℤ) + 2) := by
    simp only [denominator, Nat.cast_add, Nat.cast_one]
    ring
  have hp' : z ∈ oddTile (run k) := by
    have h := mem_shift.mp hp
    simpa [p, p_table] using h
  have hq' : z - (4 * ((k : ℤ) + 2), 2) ∈ evenTile (run k) := by
    have h := mem_shift.mp hq
    simpa [q, q_table, hden] using h
  have sides := ThreeOneVerticalSides.positive_vertical_sides k z hp' hq'
  have hs : PairedGradeStrips.Paired (run k) (run k) z (z - (4 * ((k : ℤ) + 2), 2)) :=
    ⟨.vPlus, sides.1, sides.2⟩
  simpa [p, q, p_table, q_table, hden, run] using hs

private theorem representative01_paired (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (run k)) (p k 0))
    (hq : z ∈ shift (evenTile (run k)) (q k 1)) :
    PairedGradeStrips.Paired (run k) (run k) (z - p k 0) (z - q k 1) := by
  have hp' : z ∈ oddTile (run k) := by
    have h := mem_shift.mp hp
    simpa [p, p_table] using h
  have hq' : z - (3 * denominator k + 1, 3) ∈ evenTile (run k) := by
    have h := mem_shift.mp hq
    simpa [q, q_table] using h
  exact (ThreeOneOddGeometry.right_empty k z hp' hq').elim

private theorem representative02_paired (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (run k)) (p k 0))
    (hq : z ∈ shift (evenTile (run k)) (q k 2)) :
    PairedGradeStrips.Paired (run k) (run k) (z - p k 0) (z - q k 2) := by
  have hp' : z ∈ oddTile (run k) := by
    have h := mem_shift.mp hp
    simpa [p, p_table] using h
  have hq' : z - (1 - denominator k, denominator k + 1) ∈ evenTile (run k) := by
    have h := mem_shift.mp hq
    simpa [q, q_table] using h
  have hs := ThreeOneOddGeometry.horizontal_left_paired k z hp' hq'
  simpa [p, q, p_table, q_table] using hs

private theorem representative03_paired (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (run k)) (p k 0))
    (hq : z ∈ shift (evenTile (run k)) (q k 3)) :
    PairedGradeStrips.Paired (run k) (run k) (z - p k 0) (z - q k 3) := by
  have hp' : z ∈ oddTile (run k) := by
    have h := mem_shift.mp hp
    simpa [p, p_table] using h
  have hq' : z - (2, denominator k + 2) ∈ evenTile (run k) := by
    have h := mem_shift.mp hq
    simpa [q, q_table] using h
  have hs := ThreeOneOddGeometry.horizontal_right_paired k z hp' hq'
  simpa [p, q, p_table, q_table] using hs

private theorem all_paired_pairs (k : ℕ) (i : Fin 2) (j : Fin 4) (z : Site)
    (hp : z ∈ shift (oddTile (run k)) (p k i.val))
    (hq : z ∈ shift (evenTile (run k)) (q k j.val)) :
    PairedGradeStrips.Paired (run k) (run k) (z - p k i.val) (z - q k j.val) := by
  fin_cases i <;> fin_cases j
  · exact representative00_paired k z hp hq
  · exact representative01_paired k z hp hq
  · exact representative02_paired k z hp hq
  · exact representative03_paired k z hp hq
  · exact StackedMixedReflection.paired_reflected_pair (run k) (run k) (childCentre k) (p k 0) (q k 3) (p k 1) (q k 0)
      (by simpa using p_turn k (0 : Fin 2)) (by simpa using q_turn k (3 : Fin 4))
      (representative03_paired k) z hp hq
  · exact StackedMixedReflection.paired_reflected_pair (run k) (run k) (childCentre k) (p k 0) (q k 2) (p k 1) (q k 1)
      (by simpa using p_turn k (0 : Fin 2)) (by simpa using q_turn k (2 : Fin 4))
      (representative02_paired k) z hp hq
  · exact StackedMixedReflection.paired_reflected_pair (run k) (run k) (childCentre k) (p k 0) (q k 1) (p k 1) (q k 2)
      (by simpa using p_turn k (0 : Fin 2)) (by simpa using q_turn k (1 : Fin 4))
      (representative01_paired k) z hp hq
  · exact StackedMixedReflection.paired_reflected_pair (run k) (run k) (childCentre k) (p k 0) (q k 0) (p k 1) (q k 3)
      (by simpa using p_turn k (0 : Fin 2)) (by simpa using q_turn k (0 : Fin 4))
      (representative00_paired k) z hp hq


/-- Every actual full-site odd-child mixed pair at a first exit lies in opposite grade strips. -/
theorem odd_mixed_paired_three_one (k : ℕ) :
    ∀ a ∈ oddP (exitWord k), ∀ b ∈ oddQ (exitWord k), ∀ z,
      z ∈ shift (oddTile (run k)) a → z ∈ shift (evenTile (run k)) b →
      PairedGradeStrips.Paired (run k) (run k) (z - a) (z - b) := by
  intro a ha b hb z hp hq
  obtain ⟨i, hi, rfl⟩ := exists_getD_of_mem _ ha
  obtain ⟨j, hj, rfl⟩ := exists_getD_of_mem _ hb
  change i < (oddP (exitWord k)).length at hi
  change j < (oddQ (exitWord k)).length at hj
  rw [oddP_length] at hi
  rw [oddQ_length] at hj
  exact all_paired_pairs k ⟨i, hi⟩ ⟨j, hj⟩ z hp hq


/-- The actual odd standard child at the first exit has its mixed contacts on paired strands. -/
theorem stackedMixedOdd_three_one (k : ℕ) :
    AltItem5.StackedMixedOdd (List.replicate (k + 1) Digit.three ++ [Digit.one]) := by
  intro u v hr _ _ a ha b hb z hz
  change regsAt (exitWord k) = (some u, some v) at hr
  rw [registers_exit] at hr
  simp only [Prod.mk.injEq, Option.some.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨hp, hq⟩ := AltItem5.sharedVerts_mem _ _ _ _ z hz
  have h := odd_mixed_paired_three_one k a ha b hb z hp hq
  have hs := PairedGradeStrips.stacked_of_paired h
  change AltItem5.OnStackedPair (run k) (run k) a b z
  unfold AltItem5.OnStackedPair
  simp only [AltItem5.mem_shiftS_iff']
  exact hs

end FLatticePaper.Tiles.ThreeOneOddDispatch
