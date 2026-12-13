import FLatticePaper.Tiles.ThreeOddHorizontalSides
import FLatticePaper.Tiles.ThreeOneVerticalSides
import FLatticePaper.Tiles.ThreeTwoEvenSides
import FLatticePaper.Tiles.ThreeOneOddDispatch
import FLatticePaper.Tiles.ThreeTwoOddDispatch

/-! # Fixed opposite sides at the odd three-run exits -/

namespace FLatticePaper.Tiles.FixedThreeOdd

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle
open MixedCompatEdges MixedCompatGeneral MixedCompatWalks

/-- One chosen opposite side pair contains the whole physical copy intersection. -/
def FixedGrade (u v : Word) (a b : Site) : Prop :=
  ∃ s : Side, ∀ z : Site, z ∈ shift (oddTile u) a → z ∈ shift (evenTile v) b →
    OS u s (z - a) ∧ ES v (opposite s) (z - b)

private theorem side_halfTurn (A B : Site → Prop) (X Y : Site) (s : Side) (z : Site)
    (h : onSide A B X Y s z) : onSide A B X Y (opposite s) (D X Y - z) := by
  have hz : D X Y - (D X Y - z) = z := by abel
  cases s
  · change A (D X Y - (D X Y - z))
    rw [hz]
    exact h
  · exact h
  · change ∃ y, B y ∧ D X Y - (D X Y - z) = mulI y + (X - (0, 1))
    rw [hz]
    exact h
  · exact h

private theorem fixed_grade_reflect (u v : Word) (C a b a' b' : Site)
    (ha : C - a' = halfTurnCentre (oddTile u) + a)
    (hb : C - b' = halfTurnCentre (evenTile v) + b)
    (hrep : FixedGrade u v a b) : FixedGrade u v a' b' := by
  obtain ⟨s, hs⟩ := hrep
  refine ⟨opposite s, ?_⟩
  intro z hp hq
  have hpTurn := MarksIn.halfTurn_oddTile u (z - a') (mem_shift.mp hp)
  have hqTurn := MarksIn.halfTurn_evenTile v (z - b') (mem_shift.mp hq)
  have ep : C - z - a = halfTurn (oddTile u) (z - a') := by
    change C - z - a = halfTurnCentre (oddTile u) - (z - a')
    calc
      C - z - a = (C - a') - z - a + a' := by abel
      _ = (halfTurnCentre (oddTile u) + a) - z - a + a' := by rw [ha]
      _ = halfTurnCentre (oddTile u) - (z - a') := by abel
  have eq : C - z - b = halfTurn (evenTile v) (z - b') := by
    change C - z - b = halfTurnCentre (evenTile v) - (z - b')
    calc
      C - z - b = (C - b') - z - b + b' := by abel
      _ = (halfTurnCentre (evenTile v) + b) - z - b + b' := by rw [hb]
      _ = halfTurnCentre (evenTile v) - (z - b') := by abel
  have hpRep : C - z ∈ shift (oddTile u) a := by
    apply mem_shift.mpr
    rw [ep]
    exact hpTurn
  have hqRep : C - z ∈ shift (evenTile v) b := by
    apply mem_shift.mpr
    rw [eq]
    exact hqTurn
  have ⟨hpSide, hqSide⟩ := hs (C - z) hpRep hqRep
  have hp' : OS u (opposite s) (halfTurn (oddTile u) (C - z - a)) := by
    rw [MixedStripStrands.halfTurn_odd]
    exact side_halfTurn _ _ _ _ _ _ hpSide
  have hq' : ES v (opposite (opposite s)) (halfTurn (evenTile v) (C - z - b)) := by
    rw [MixedStripStrands.halfTurn_even]
    exact side_halfTurn _ _ _ _ _ _ hqSide
  have ep' : halfTurn (oddTile u) (C - z - a) = z - a' := by
    change halfTurnCentre (oddTile u) - (C - z - a) = z - a'
    calc
      halfTurnCentre (oddTile u) - (C - z - a) =
          (halfTurnCentre (oddTile u) + a) - (C - z) := by abel
      _ = (C - a') - (C - z) := by rw [← ha]
      _ = z - a' := by abel
  have eq' : halfTurn (evenTile v) (C - z - b) = z - b' := by
    change halfTurnCentre (evenTile v) - (C - z - b) = z - b'
    calc
      halfTurnCentre (evenTile v) - (C - z - b) =
          (halfTurnCentre (evenTile v) + b) - (C - z) := by abel
      _ = (C - b') - (C - z) := by rw [← hb]
      _ = z - b' := by abel
  simpa only [ep', eq'] using And.intro hp' hq'

/-- The actual placed parent copies have no common physical site. -/
def DisjointSites (u v : Word) (a b : Site) : Prop :=
  ∀ z : Site, z ∈ shift (oddTile u) a → z ∈ shift (evenTile v) b → False

/-- Each placement is either disjoint or has one side pair for every common site. -/
def FixedPlacement (u v : Word) (a b : Site) : Prop :=
  DisjointSites u v a b ∨ FixedGrade u v a b

/-- Disjoint placements satisfy the fixed-grade interface vacuously. -/
theorem fixedGrade_of_placement {u v : Word} {a b : Site} (h : FixedPlacement u v a b) :
    FixedGrade u v a b := by
  rcases h with hd | hg
  · exact ⟨.hPlus, fun z hp hq => (hd z hp hq).elim⟩
  · exact hg

private theorem fixed_placement_reflect (u v : Word) (C a b a' b' : Site)
    (ha : C - a' = halfTurnCentre (oddTile u) + a)
    (hb : C - b' = halfTurnCentre (evenTile v) + b)
    (hrep : FixedPlacement u v a b) : FixedPlacement u v a' b' := by
  rcases hrep with hd | hg
  · left
    intro z hp hq
    exact StackedMixedReflection.reflected_pair_of_halfTurn u v C a b a' b'
      (fun _ _ => False) ha hb (fun _ _ h => h) hd z hp hq
  · exact Or.inr (fixed_grade_reflect u v C a b a' b' ha hb hg)


namespace First

open ThreeOneHorizontal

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
    OS (run k) .vPlus (z - p k 0) ∧ ES (run k) (opposite .vPlus) (z - q k 0) := by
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
  have hs := sides
  simpa [p, q, p_table, q_table, hden, run, MixedCompatWalks.opposite] using hs

private theorem representative01_paired (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (run k)) (p k 0))
    (hq : z ∈ shift (evenTile (run k)) (q k 1)) : False := by
  have hp' : z ∈ oddTile (run k) := by
    have h := mem_shift.mp hp
    simpa [p, p_table] using h
  have hq' : z - (3 * denominator k + 1, 3) ∈ evenTile (run k) := by
    have h := mem_shift.mp hq
    simpa [q, q_table] using h
  exact ThreeOneOddGeometry.right_empty k z hp' hq'

private theorem representative02_paired (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (run k)) (p k 0))
    (hq : z ∈ shift (evenTile (run k)) (q k 2)) :
    OS (run k) .hMinus (z - p k 0) ∧ ES (run k) (opposite .hMinus) (z - q k 2) := by
  have hp' : z ∈ oddTile (run k) := by
    have h := mem_shift.mp hp
    simpa [p, p_table] using h
  have hq' : z - (1 - denominator k, denominator k + 1) ∈ evenTile (run k) := by
    have h := mem_shift.mp hq
    simpa [q, q_table] using h
  have hs := ThreeOddHorizontalSides.First.horizontal_left_sides k z hp' hq'
  simpa [p, q, p_table, q_table, opposite] using hs

private theorem representative03_paired (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (run k)) (p k 0))
    (hq : z ∈ shift (evenTile (run k)) (q k 3)) :
    OS (run k) .hMinus (z - p k 0) ∧ ES (run k) (opposite .hMinus) (z - q k 3) := by
  have hp' : z ∈ oddTile (run k) := by
    have h := mem_shift.mp hp
    simpa [p, p_table] using h
  have hq' : z - (2, denominator k + 2) ∈ evenTile (run k) := by
    have h := mem_shift.mp hq
    simpa [q, q_table] using h
  have hs := ThreeOddHorizontalSides.First.horizontal_right_sides k z hp' hq'
  simpa [p, q, p_table, q_table, opposite] using hs

private theorem all_fixed (k : ℕ) (i : Fin 2) (j : Fin 4) :
    FixedPlacement (run k) (run k) (p k i.val) (q k j.val) := by
  fin_cases i <;> fin_cases j
  · exact Or.inr ⟨.vPlus, representative00_paired k⟩
  · exact Or.inl (representative01_paired k)
  · exact Or.inr ⟨.hMinus, representative02_paired k⟩
  · exact Or.inr ⟨.hMinus, representative03_paired k⟩
  · exact fixed_placement_reflect (run k) (run k) (childCentre k) (p k 0) (q k 3) (p k 1) (q k 0)
      (by simpa using p_turn k (0 : Fin 2)) (by simpa using q_turn k (3 : Fin 4))
      (Or.inr ⟨.hMinus, representative03_paired k⟩)
  · exact fixed_placement_reflect (run k) (run k) (childCentre k) (p k 0) (q k 2) (p k 1) (q k 1)
      (by simpa using p_turn k (0 : Fin 2)) (by simpa using q_turn k (2 : Fin 4))
      (Or.inr ⟨.hMinus, representative02_paired k⟩)
  · exact fixed_placement_reflect (run k) (run k) (childCentre k) (p k 0) (q k 1) (p k 1) (q k 2)
      (by simpa using p_turn k (0 : Fin 2)) (by simpa using q_turn k (1 : Fin 4))
      (Or.inl (representative01_paired k))
  · exact fixed_placement_reflect (run k) (run k) (childCentre k) (p k 0) (q k 0) (p k 1) (q k 3)
      (by simpa using p_turn k (0 : Fin 2)) (by simpa using q_turn k (0 : Fin 4))
      (Or.inr ⟨.vPlus, representative00_paired k⟩)

/-- Every first-exit pair is disjoint or has fixed opposite sides. -/
theorem fixed_placement (k : ℕ) :
    ∀ a ∈ oddP (exitWord k), ∀ b ∈ oddQ (exitWord k), FixedPlacement (run k) (run k) a b := by
  intro a ha b hb
  obtain ⟨i, hi, rfl⟩ := exists_getD_of_mem _ ha
  obtain ⟨j, hj, rfl⟩ := exists_getD_of_mem _ hb
  change i < (oddP (exitWord k)).length at hi
  change j < (oddQ (exitWord k)).length at hj
  rw [oddP_length] at hi
  rw [oddQ_length] at hj
  exact all_fixed k ⟨i, hi⟩ ⟨j, hj⟩

/-- Compatibility form for consumers requiring a fixed grade pair. -/
theorem fixed_grade (k : ℕ) :
    ∀ a ∈ oddP (exitWord k), ∀ b ∈ oddQ (exitWord k), FixedGrade (run k) (run k) a b := by
  intro a ha b hb
  exact fixedGrade_of_placement (fixed_placement k a ha b hb)

end First

namespace Second

open ThreeTwoEven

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
    (hq : z ∈ shift (evenTile (evenRun k)) (oq k 0)) : False := by
  have hp' : z - (2 * den k - 2, 2) ∈ oddTile (oddRun k) := by
    have h := mem_shift.mp hp
    simpa [op, op_table] using h
  have hq' : z ∈ evenTile (evenRun k) := by
    have h := mem_shift.mp hq
    simpa [oq, oq_table] using h
  exact ThreeTwoOddGeometry.first_empty k z hp' hq'

private theorem odd_rep1_paired (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (oddRun k)) (op k 0))
    (hq : z ∈ shift (evenTile (evenRun k)) (oq k 1)) :
    OS (oddRun k) .vMinus (z - op k 0) ∧ ES (evenRun k) (opposite .vMinus) (z - oq k 1) := by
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
  have hs := sides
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
    OS (oddRun k) .hMinus (z - op k 0) ∧ ES (evenRun k) (opposite .hMinus) (z - oq k 2) := by
  have hp' : z - (2 * den k - 2, 2) ∈ oddTile (oddRun k) := by
    have h := mem_shift.mp hp
    simpa [op, op_table] using h
  have hq' : z - (den k + 1, den k + 3) ∈ evenTile (evenRun k) := by
    have h := mem_shift.mp hq
    simpa [oq, oq_table] using h
  have hs := ThreeOddHorizontalSides.Second.horizontal_left_sides k z hp' hq'
  simpa [op, oq, op_table, oq_table, opposite] using hs

private theorem odd_rep3_paired (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (oddRun k)) (op k 0))
    (hq : z ∈ shift (evenTile (evenRun k)) (oq k 3)) :
    OS (oddRun k) .hMinus (z - op k 0) ∧ ES (evenRun k) (opposite .hMinus) (z - oq k 3) := by
  have hp' : z - (2 * den k - 2, 2) ∈ oddTile (oddRun k) := by
    have h := mem_shift.mp hp
    simpa [op, op_table] using h
  have hq' : z - (2 * den k, den k + 4) ∈ evenTile (evenRun k) := by
    have h := mem_shift.mp hq
    simpa [oq, oq_table] using h
  have hs := ThreeOddHorizontalSides.Second.horizontal_right_sides k z hp' hq'
  simpa [op, oq, op_table, oq_table, opposite] using hs

private theorem all_fixed (k : ℕ) (i : Fin 2) (j : Fin 4) :
    FixedPlacement (oddRun k) (evenRun k) (op k i.val) (oq k j.val) := by
  fin_cases i <;> fin_cases j
  · exact Or.inl (odd_rep0_paired k)
  · exact Or.inr ⟨.vMinus, odd_rep1_paired k⟩
  · exact Or.inr ⟨.hMinus, odd_rep2_paired k⟩
  · exact Or.inr ⟨.hMinus, odd_rep3_paired k⟩
  · exact fixed_placement_reflect (oddRun k) (evenRun k) (oddCentre k) (op k 0) (oq k 3) (op k 1) (oq k 0)
      (by simpa using op_turn k (0 : Fin 2)) (by simpa using oq_turn k (3 : Fin 4))
      (Or.inr ⟨.hMinus, odd_rep3_paired k⟩)
  · exact fixed_placement_reflect (oddRun k) (evenRun k) (oddCentre k) (op k 0) (oq k 2) (op k 1) (oq k 1)
      (by simpa using op_turn k (0 : Fin 2)) (by simpa using oq_turn k (2 : Fin 4))
      (Or.inr ⟨.hMinus, odd_rep2_paired k⟩)
  · exact fixed_placement_reflect (oddRun k) (evenRun k) (oddCentre k) (op k 0) (oq k 1) (op k 1) (oq k 2)
      (by simpa using op_turn k (0 : Fin 2)) (by simpa using oq_turn k (1 : Fin 4))
      (Or.inr ⟨.vMinus, odd_rep1_paired k⟩)
  · exact fixed_placement_reflect (oddRun k) (evenRun k) (oddCentre k) (op k 0) (oq k 0) (op k 1) (oq k 3)
      (by simpa using op_turn k (0 : Fin 2)) (by simpa using oq_turn k (0 : Fin 4))
      (Or.inl (odd_rep0_paired k))

/-- Every second-exit pair is disjoint or has fixed opposite sides. -/
theorem fixed_placement (k : ℕ) :
    ∀ a ∈ oddP (exitWord k), ∀ b ∈ oddQ (exitWord k), FixedPlacement (oddRun k) (evenRun k) a b := by
  intro a ha b hb
  obtain ⟨i, hi, rfl⟩ := exists_getD_of_mem _ ha
  obtain ⟨j, hj, rfl⟩ := exists_getD_of_mem _ hb
  change i < (oddP (exitWord k)).length at hi
  change j < (oddQ (exitWord k)).length at hj
  rw [oddP_length] at hi
  rw [oddQ_length] at hj
  exact all_fixed k ⟨i, hi⟩ ⟨j, hj⟩

/-- Compatibility form for consumers requiring a fixed grade pair. -/
theorem fixed_grade (k : ℕ) :
    ∀ a ∈ oddP (exitWord k), ∀ b ∈ oddQ (exitWord k), FixedGrade (oddRun k) (evenRun k) a b := by
  intro a ha b hb
  exact fixedGrade_of_placement (fixed_placement k a ha b hb)

end Second

end FLatticePaper.Tiles.FixedThreeOdd
