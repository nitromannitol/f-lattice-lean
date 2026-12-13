import FLatticePaper.Tiles.ThreeOneHorizontal
import FLatticePaper.Tiles.ThreeOneVerticalGeometry
import FLatticePaper.Tiles.StackedHalfTurn

/-! # Mixed even-child contacts at the first exit from a positive three-run -/

namespace FLatticePaper.Tiles.ThreeOneEvenDispatch

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle
open ThreeOneHorizontal

private abbrev p (k i : ℕ) : Site := (evenP (exitWord k)).getD i 0
private abbrev q (k j : ℕ) : Site := (evenQ (exitWord k)).getD j 0
private abbrev childCentre (k : ℕ) : Site := (4, 3 * denominator k + 6)

private theorem phase_exit' (k : ℕ) : phase (exitWord k) = 1 := by
  simp [exitWord, run, phase, List.count_replicate]

private theorem parent_odd' (k : ℕ) : (parentsAt (exitWord k)).odd = ⟨1, denominator k⟩ := by
  dsimp [exitWord, run, denominator]
  rw [parentsAt_append_singleton]
  exact BaseTileProps.cur_odd_three (k + 1)

private theorem parent_even' (k : ℕ) : (parentsAt (exitWord k)).even = ⟨1, denominator k + 1⟩ := by
  dsimp [exitWord, run, denominator]
  rw [parentsAt_append_singleton]
  change (parentsAt (List.replicate (k + 1) Digit.three)).current .even = _
  rw [BaseTileProps.cur_even_three]
  congr 1

private theorem p_table (k : ℕ) :
    evenP (exitWord k) = [0, (1 - denominator k, denominator k + 1),
      (1, denominator k + 3), (2 - denominator k, 2 * denominator k + 4)] := by
  simp [evenP, pOffsetsEven, phase_exit', parent_odd', parent_even', texV1Even, texV2,
    Prod.ext_iff]; omega

private theorem q_table (k : ℕ) :
    evenQ (exitWord k) = [(2 * denominator k, 2), (2 - 2 * denominator k, 2 * denominator k + 2)] := by
  simp [evenQ, qOffsetsEven, phase_exit', parent_odd', texV1Odd, texV2,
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
  ext <;> simp; ring

/-- The four odd-copy offsets are paired by the actual child and parent centers. -/
private theorem p_turn (k : ℕ) (i : Fin 4) :
    childCentre k - p k (3 - i.val) = halfTurnCentre (oddTile (run k)) + p k i.val := by
  fin_cases i <;>
    simp [p, p_table, childCentre, odd_center, Prod.ext_iff] <;> omega

/-- The two even-copy offsets are paired by the actual child and parent centers. -/
private theorem q_turn (k : ℕ) (j : Fin 2) :
    childCentre k - q k (1 - j.val) = halfTurnCentre (evenTile (run k)) + q k j.val := by
  fin_cases j <;>
    simp [q, q_table, childCentre, even_center, Prod.ext_iff] <;> omega

/-- Transport a whole-site mixed overlap through the common child half-turn. -/
private theorem reflected_pair (k : ℕ) (a b a' b' : Site)
    (ha : childCentre k - a' = halfTurnCentre (oddTile (run k)) + a)
    (hb : childCentre k - b' = halfTurnCentre (evenTile (run k)) + b)
    (hrep : ∀ z, z ∈ shift (oddTile (run k)) a → z ∈ shift (evenTile (run k)) b →
      StackedFormD.StackedAt (run k) (run k) (z - a) (z - b))
    (z : Site) (hp : z ∈ shift (oddTile (run k)) a')
    (hq : z ∈ shift (evenTile (run k)) b') :
    StackedFormD.StackedAt (run k) (run k) (z - a') (z - b') := by
  have hpRaw : z - a' ∈ oddTile (run k) := mem_shift.mp hp
  have hqRaw : z - b' ∈ evenTile (run k) := mem_shift.mp hq
  have hpTurn := MarksIn.halfTurn_oddTile (run k) (z - a') hpRaw
  have hqTurn := MarksIn.halfTurn_evenTile (run k) (z - b') hqRaw
  have ep : childCentre k - z - a = halfTurn (oddTile (run k)) (z - a') := by
    change childCentre k - z - a = halfTurnCentre (oddTile (run k)) - (z - a')
    calc
      childCentre k - z - a = (childCentre k - a') - z - a + a' := by abel
      _ = (halfTurnCentre (oddTile (run k)) + a) - z - a + a' := by rw [ha]
      _ = halfTurnCentre (oddTile (run k)) - (z - a') := by abel
  have eq : childCentre k - z - b = halfTurn (evenTile (run k)) (z - b') := by
    change childCentre k - z - b = halfTurnCentre (evenTile (run k)) - (z - b')
    calc
      childCentre k - z - b = (childCentre k - b') - z - b + b' := by abel
      _ = (halfTurnCentre (evenTile (run k)) + b) - z - b + b' := by rw [hb]
      _ = halfTurnCentre (evenTile (run k)) - (z - b') := by abel
  have hpRep : childCentre k - z ∈ shift (oddTile (run k)) a := by
    apply mem_shift.mpr
    rw [ep]
    exact hpTurn
  have hqRep : childCentre k - z ∈ shift (evenTile (run k)) b := by
    apply mem_shift.mpr
    rw [eq]
    exact hqTurn
  have hs := hrep (childCentre k - z) hpRep hqRep
  have ht := StackedHalfTurn.stackedAt_child_halfTurn (run k) (run k) (childCentre k)
    a b a' b' (childCentre k - z) ha hb hs
  have hz : childCentre k - (childCentre k - z) = z := by abel
  simpa only [hz] using ht

private theorem odd_tile' (k : ℕ) : oddTile (run k) = ladderF (denominator k) :=
  SiteBase.oddTile_rep_three (k + 1) (by omega)

private theorem even_tile' (k : ℕ) : evenTile (run k) = stairF (denominator k + 1) := by
  dsimp [run, denominator]
  rw [SiteBase.evenTile_rep_three]
  congr 1

private theorem representative00 (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (run k)) (p k 0))
    (hq : z ∈ shift (evenTile (run k)) (q k 0)) :
    StackedFormD.StackedAt (run k) (run k) (z - p k 0) (z - q k 0) := by
  have hden : 2 * denominator k = 4 * ((k : ℤ) + 2) := by
    simp only [denominator, Nat.cast_add, Nat.cast_one]
    ring
  have hp' : z ∈ oddTile (run k) := by
    have h := mem_shift.mp hp
    simpa [p, p_table] using h
  have hq' : z - (4 * ((k : ℤ) + 2), 2) ∈ evenTile (run k) := by
    have h := mem_shift.mp hq
    simpa [q, q_table, hden] using h
  have hs := ThreeOneVerticalGeometry.positive_vertical_strands k z hp' hq'
  simpa [p, q, p_table, q_table, hden, run] using hs

private theorem representative01 (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (run k)) (p k 0))
    (hq : z ∈ shift (evenTile (run k)) (q k 1)) :
    StackedFormD.StackedAt (run k) (run k) (z - p k 0) (z - q k 1) := by
  have hd : 4 ≤ denominator k := by dsimp [denominator]; omega
  have hp' : z ∈ ladderF (denominator k) := by
    have h := mem_shift.mp hp
    simpa [p, p_table, odd_tile'] using h
  have hq' : z ∈ shift (stairF (denominator k + 1))
      (2 - 2 * denominator k, 2 * denominator k + 2) := by
    simpa [q, q_table, even_tile'] using hq
  exact (ThreeOneVerticalGeometry.opposite_empty (denominator k) hd z hp' hq').elim

private theorem representative10 (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (run k)) (p k 1))
    (hq : z ∈ shift (evenTile (run k)) (q k 0)) :
    StackedFormD.StackedAt (run k) (run k) (z - p k 1) (z - q k 0) :=
  ThreeOneHorizontal.vertical_stacked k z hp hq

private theorem representative20 (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (run k)) (p k 2))
    (hq : z ∈ shift (evenTile (run k)) (q k 0)) :
    StackedFormD.StackedAt (run k) (run k) (z - p k 2) (z - q k 0) :=
  ThreeOneHorizontal.horizontal_stacked k z hp hq

private theorem all_raw_pairs (k : ℕ) (i : Fin 4) (j : Fin 2) (z : Site)
    (hp : z ∈ shift (oddTile (run k)) (p k i.val))
    (hq : z ∈ shift (evenTile (run k)) (q k j.val)) :
    StackedFormD.StackedAt (run k) (run k) (z - p k i.val) (z - q k j.val) := by
  fin_cases i <;> fin_cases j
  · exact representative00 k z hp hq
  · exact representative01 k z hp hq
  · exact representative10 k z hp hq
  · exact reflected_pair k (p k 2) (q k 0) (p k 1) (q k 1)
      (by simpa using p_turn k (2 : Fin 4)) (by simpa using q_turn k (0 : Fin 2))
      (representative20 k) z hp hq
  · exact representative20 k z hp hq
  · exact reflected_pair k (p k 1) (q k 0) (p k 2) (q k 1)
      (by simpa using p_turn k (1 : Fin 4)) (by simpa using q_turn k (0 : Fin 2))
      (representative10 k) z hp hq
  · exact reflected_pair k (p k 0) (q k 1) (p k 3) (q k 0)
      (by simpa using p_turn k (0 : Fin 4)) (by simpa using q_turn k (1 : Fin 2))
      (representative01 k) z hp hq
  · exact reflected_pair k (p k 0) (q k 0) (p k 3) (q k 1)
      (by simpa using p_turn k (0 : Fin 4)) (by simpa using q_turn k (0 : Fin 2))
      (representative00 k) z hp hq

/-- The even standard child at the first exit has its mixed shared vertices on paired strands. -/
theorem stackedMixedEven_three_one (k : ℕ) :
    ∀ u v : Word, regsAt (List.replicate (k + 1) Digit.three ++ [Digit.one]) = (some u, some v) →
      (stateAt (List.replicate (k + 1) Digit.three ++ [Digit.one])).tOdd = oddTile u →
      (stateAt (List.replicate (k + 1) Digit.three ++ [Digit.one])).tEven = evenTile v →
      ∀ a ∈ MixedPieces.pOffsetsEven (phase (List.replicate (k + 1) Digit.three ++ [Digit.one]) == 1)
        (parentsAt (List.replicate (k + 1) Digit.three ++ [Digit.one])).odd
        (parentsAt (List.replicate (k + 1) Digit.three ++ [Digit.one])).even,
      ∀ b ∈ MixedPieces.qOffsetsEven (phase (List.replicate (k + 1) Digit.three ++ [Digit.one]) == 1)
        (parentsAt (List.replicate (k + 1) Digit.three ++ [Digit.one])).odd
        (parentsAt (List.replicate (k + 1) Digit.three ++ [Digit.one])).even,
      ∀ z ∈ AltItem5.sharedVerts (shift (cellTileOf (oddTile u)) a)
        (shift (cellTileOf (evenTile v)) b), AltItem5.OnStackedPair u v a b z := by
  intro u v hr _ _ a ha b hb z hz
  change regsAt (exitWord k) = (some u, some v) at hr
  rw [registers_exit] at hr
  simp only [Prod.mk.injEq, Option.some.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨i, hi, rfl⟩ := exists_getD_of_mem _ ha
  obtain ⟨j, hj, rfl⟩ := exists_getD_of_mem _ hb
  change i < (evenP (exitWord k)).length at hi
  change j < (evenQ (exitWord k)).length at hj
  rw [evenP_length] at hi
  rw [evenQ_length] at hj
  obtain ⟨hp, hq⟩ := AltItem5.sharedVerts_mem _ _ _ _ z hz
  have hs := all_raw_pairs k ⟨i, hi⟩ ⟨j, hj⟩ z hp hq
  simpa only [StackedFormD.StackedAt, AltItem5.OnStackedPair, AltItem5.mem_shiftS_iff', p, q, exitWord, run] using hs

end FLatticePaper.Tiles.ThreeOneEvenDispatch
