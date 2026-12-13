import FLatticePaper.Tiles.PairedGradeStrips
import FLatticePaper.Tiles.ThreeTwoOddGeometry
import FLatticePaper.Tiles.ThreeTwoEvenSides
import FLatticePaper.Tiles.StackedMixedReflection

/-! # Mixed standard-child contacts at an exit from a three-run by two -/

namespace FLatticePaper.Tiles.ThreeTwoOddDispatch

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeTwoEven

private abbrev ep (k i : ℕ) : Site := (evenP (exitWord k)).getD i 0
private abbrev eqv (k j : ℕ) : Site := (evenQ (exitWord k)).getD j 0
private abbrev op (k i : ℕ) : Site := (oddP (exitWord k)).getD i 0
private abbrev oq (k j : ℕ) : Site := (oddQ (exitWord k)).getD j 0
private abbrev oddCentre (k : ℕ) : Site := (2 * den k + 2, 2 * den k + 4)

private theorem parent_odd (k : ℕ) : (parentsAt (exitWord k)).odd = ⟨1, den k⟩ := by
  dsimp [exitWord, oddRun, den, halfDen]
  rw [parentsAt_append_singleton]
  change (parentsAt (List.replicate (k + 1) Digit.three)).current .odd = _
  rw [BaseTileProps.cur_odd_three]
  congr 1

private theorem parent_even (k : ℕ) : (parentsAt (exitWord k)).even = ⟨1, den k - 1⟩ := by
  dsimp [exitWord, oddRun, den, halfDen]
  rw [parentsAt_append_singleton]
  change (parentsAt (List.replicate (k + 1) Digit.three)).even = _
  rw [BaseTileProps.parents_three]
  push_cast
  ring

private theorem op_table (k : ℕ) :
    oddP (exitWord k) = [(2 * den k - 2, 2), (2 - den k, den k)] := by
  simp [oddP, pOffsetsOdd, ThreeTwoEven.phase_exit, parent_even, texV1Even, texV2,
    Prod.ext_iff]; omega

private theorem oq_table (k : ℕ) :
    oddQ (exitWord k) = [0, (den k - 1, 1), (den k + 1, den k + 3),
      (2 * den k, den k + 4)] := by
  simp [oddQ, qOffsetsOdd, ThreeTwoEven.phase_exit, parent_odd, parent_even, texV1Odd, texV1Even, texV2,
    Prod.ext_iff]; omega

private theorem odd_parent_centre (k : ℕ) :
    halfTurnCentre (oddTile (oddRun k)) = (den k + 2, den k + 2) := by
  rw [SiteHullOdd.centre_odd]
  have hf : curO (oddRun k) = ⟨1, den k⟩ := by
    dsimp [curO, oddRun, den, halfDen]
    rw [BaseTileProps.cur_odd_three]
    congr 1
  rw [hf]
  ext <;> simp <;> ring

private theorem even_parent_centre (k : ℕ) :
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

private theorem op_turn (k : ℕ) (i : Fin 2) :
    oddCentre k - op k (1 - i.val) = halfTurnCentre (oddTile (oddRun k)) + op k i.val := by
  fin_cases i <;> simp [op, op_table, oddCentre, odd_parent_centre, Prod.ext_iff] <;> omega

private theorem oq_turn (k : ℕ) (j : Fin 4) :
    oddCentre k - oq k (3 - j.val) = halfTurnCentre (evenTile (evenRun k)) + oq k j.val := by
  fin_cases j <;> simp [oq, oq_table, oddCentre, even_parent_centre, Prod.ext_iff] <;> omega

private theorem odd_rep0_paired (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (oddRun k)) (op k 0))
    (hq : z ∈ shift (evenTile (evenRun k)) (oq k 0)) :
    PairedGradeStrips.Paired (oddRun k) (evenRun k) (z - op k 0) (z - oq k 0) := by
  have hp' : z - (2 * den k - 2, 2) ∈ oddTile (oddRun k) := by
    have h := mem_shift.mp hp
    simpa [op, op_table] using h
  have hq' : z ∈ evenTile (evenRun k) := by
    have h := mem_shift.mp hq
    simpa [oq, oq_table] using h
  exact (ThreeTwoOddGeometry.first_empty k z hp' hq').elim

private theorem odd_rep1_paired (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (oddRun k)) (op k 0))
    (hq : z ∈ shift (evenTile (evenRun k)) (oq k 1)) :
    PairedGradeStrips.Paired (oddRun k) (evenRun k) (z - op k 0) (z - oq k 1) := by
  let t : Site := (den k - 1, 1)
  have hp0 : z - t ∈ shift (oddTile (oddRun k)) (ep k 0) := by
    apply mem_shift.mpr
    have h := mem_shift.mp hp
    have e : z - t - ep k 0 = z - op k 0 := by
      rw [show ep k 0 = (den k - 1, 1) from ThreeTwoEven.p0 k]
      simp only [op, op_table, List.getD_cons_zero]
      dsimp [t]
      ext <;> simp <;> ring
    rw [e]
    exact h
  have hq0 : z - t ∈ shift (evenTile (evenRun k)) (eqv k 0) := by
    apply mem_shift.mpr
    have h := mem_shift.mp hq
    rw [show eqv k 0 = 0 from ThreeTwoEven.q0 k]
    simpa [oq, oq_table, t] using h
  have sides := ThreeTwoEvenSides.p0_sides k (z - t) hp0 hq0
  have hs : PairedGradeStrips.Paired (oddRun k) (evenRun k)
      (z - t - ep k 0) (z - t - eqv k 0) := ⟨.vMinus, sides.1, sides.2⟩
  have eP : z - t - ep k 0 = z - op k 0 := by
    rw [show ep k 0 = (den k - 1, 1) from ThreeTwoEven.p0 k]
    simp only [op, op_table, List.getD_cons_zero]
    dsimp [t]
    ext <;> simp <;> ring
  have eQ : z - t - eqv k 0 = z - oq k 1 := by
    rw [show eqv k 0 = 0 from ThreeTwoEven.q0 k]
    simp [oq, oq_table, t]
  rw [eP, eQ] at hs
  exact hs

private theorem odd_rep2_paired (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (oddRun k)) (op k 0))
    (hq : z ∈ shift (evenTile (evenRun k)) (oq k 2)) :
    PairedGradeStrips.Paired (oddRun k) (evenRun k) (z - op k 0) (z - oq k 2) := by
  have hp' : z - (2 * den k - 2, 2) ∈ oddTile (oddRun k) := by
    have h := mem_shift.mp hp
    simpa [op, op_table] using h
  have hq' : z - (den k + 1, den k + 3) ∈ evenTile (evenRun k) := by
    have h := mem_shift.mp hq
    simpa [oq, oq_table] using h
  have hs := ThreeTwoOddGeometry.horizontal_left_paired k z hp' hq'
  simpa [op, oq, op_table, oq_table] using hs

private theorem odd_rep3_paired (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (oddRun k)) (op k 0))
    (hq : z ∈ shift (evenTile (evenRun k)) (oq k 3)) :
    PairedGradeStrips.Paired (oddRun k) (evenRun k) (z - op k 0) (z - oq k 3) := by
  have hp' : z - (2 * den k - 2, 2) ∈ oddTile (oddRun k) := by
    have h := mem_shift.mp hp
    simpa [op, op_table] using h
  have hq' : z - (2 * den k, den k + 4) ∈ evenTile (evenRun k) := by
    have h := mem_shift.mp hq
    simpa [oq, oq_table] using h
  have hs := ThreeTwoOddGeometry.horizontal_right_paired k z hp' hq'
  simpa [op, oq, op_table, oq_table] using hs

private theorem all_odd_paired_pairs (k : ℕ) (i : Fin 2) (j : Fin 4) (z : Site)
    (hp : z ∈ shift (oddTile (oddRun k)) (op k i.val))
    (hq : z ∈ shift (evenTile (evenRun k)) (oq k j.val)) :
    PairedGradeStrips.Paired (oddRun k) (evenRun k) (z - op k i.val) (z - oq k j.val) := by
  fin_cases i <;> fin_cases j
  · exact odd_rep0_paired k z hp hq
  · exact odd_rep1_paired k z hp hq
  · exact odd_rep2_paired k z hp hq
  · exact odd_rep3_paired k z hp hq
  · exact StackedMixedReflection.paired_reflected_pair (oddRun k) (evenRun k) (oddCentre k)
      (op k 0) (oq k 3) (op k 1) (oq k 0)
      (by simpa using op_turn k (0 : Fin 2)) (by simpa using oq_turn k (3 : Fin 4)) (odd_rep3_paired k) z hp hq
  · exact StackedMixedReflection.paired_reflected_pair (oddRun k) (evenRun k) (oddCentre k)
      (op k 0) (oq k 2) (op k 1) (oq k 1)
      (by simpa using op_turn k (0 : Fin 2)) (by simpa using oq_turn k (2 : Fin 4)) (odd_rep2_paired k) z hp hq
  · exact StackedMixedReflection.paired_reflected_pair (oddRun k) (evenRun k) (oddCentre k)
      (op k 0) (oq k 1) (op k 1) (oq k 2)
      (by simpa using op_turn k (0 : Fin 2)) (by simpa using oq_turn k (1 : Fin 4)) (odd_rep1_paired k) z hp hq
  · exact StackedMixedReflection.paired_reflected_pair (oddRun k) (evenRun k) (oddCentre k)
      (op k 0) (oq k 0) (op k 1) (oq k 3)
      (by simpa using op_turn k (0 : Fin 2)) (by simpa using oq_turn k (0 : Fin 4)) (odd_rep0_paired k) z hp hq


/-- Every actual full-site odd-child mixed pair at a second exit lies in opposite grade strips. -/
theorem odd_mixed_paired_three_two (k : ℕ) :
    ∀ a ∈ oddP (exitWord k), ∀ b ∈ oddQ (exitWord k), ∀ z,
      z ∈ shift (oddTile (oddRun k)) a → z ∈ shift (evenTile (evenRun k)) b →
      PairedGradeStrips.Paired (oddRun k) (evenRun k) (z - a) (z - b) := by
  intro a ha b hb z hp hq
  obtain ⟨i, hi, rfl⟩ := exists_getD_of_mem _ ha
  obtain ⟨j, hj, rfl⟩ := exists_getD_of_mem _ hb
  change i < (oddP (exitWord k)).length at hi
  change j < (oddQ (exitWord k)).length at hj
  rw [oddP_length] at hi
  rw [oddQ_length] at hj
  exact all_odd_paired_pairs k ⟨i, hi⟩ ⟨j, hj⟩ z hp hq


/-- Odd mixed shared vertices at the first exit from a three-run by two. -/
theorem stackedMixedOdd_three_two (k : ℕ) :
    AltItem5.StackedMixedOdd (List.replicate (k + 1) Digit.three ++ [Digit.two]) := by
  intro u v hr _ _ a ha b hb z hz
  change regsAt (exitWord k) = (some u, some v) at hr
  rw [registers_exit] at hr
  simp only [Prod.mk.injEq, Option.some.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨hp, hq⟩ := AltItem5.sharedVerts_mem _ _ _ _ z hz
  have h := odd_mixed_paired_three_two k a ha b hb z hp hq
  have hs := PairedGradeStrips.stacked_of_paired h
  change AltItem5.OnStackedPair (oddRun k) (evenRun k) a b z
  unfold AltItem5.OnStackedPair
  simp only [AltItem5.mem_shiftS_iff']
  exact hs

end FLatticePaper.Tiles.ThreeTwoOddDispatch
