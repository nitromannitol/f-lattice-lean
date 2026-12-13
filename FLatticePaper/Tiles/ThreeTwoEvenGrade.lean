import FLatticePaper.Tiles.ThreeTwoEvenSides
import FLatticePaper.Tiles.ThreeRunEvenHorizontal
import FLatticePaper.Tiles.EvenGradeReflection
import FLatticePaper.Tiles.ThreeTwoEven

/-! # Full-site even contacts after a run of threes and two -/

namespace FLatticePaper.Tiles.ThreeTwoEvenGrade

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeTwoEven
open MixedCompatEdges MixedCompatGeneral MixedCompatWalks PairedGradeStrips EvenGradeReflection

private abbrev ep (k i : ℕ) : Site := (evenP (exitWord k)).getD i 0
private abbrev eqv (k j : ℕ) : Site := (evenQ (exitWord k)).getD j 0
private abbrev evenCentre (k : ℕ) : Site := (4, 3 * den k + 4)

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

private theorem ep_table (k : ℕ) :
    evenP (exitWord k) = [(den k - 1, 1), (0, den k + 2),
      (2 - den k, den k), (3 - 2 * den k, 2 * den k + 1)] := by
  simp [evenP, pOffsetsEven, phase_exit, parent_odd, parent_even, texV1Even, texV2,
    Prod.ext_iff]; omega

private theorem eq_table (k : ℕ) :
    evenQ (exitWord k) = [0, (2, 2 * den k + 4)] := by
  simp [evenQ, qOffsetsEven, phase_exit, parent_odd, texV1Odd, texV2,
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

private theorem ep_turn (k : ℕ) (i : Fin 4) :
    evenCentre k - ep k (3 - i.val) = halfTurnCentre (oddTile (oddRun k)) + ep k i.val := by
  fin_cases i <;> simp [ep, ep_table, evenCentre, odd_parent_centre, Prod.ext_iff] <;> omega

private theorem eq_turn (k : ℕ) (j : Fin 2) :
    evenCentre k - eqv k (1 - j.val) = halfTurnCentre (evenTile (evenRun k)) + eqv k j.val := by
  fin_cases j <;> simp [eqv, eq_table, evenCentre, even_parent_centre, Prod.ext_iff] <;> omega

private theorem rep0 (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (oddRun k)) (ep k 0))
    (hq : z ∈ shift (evenTile (evenRun k)) (eqv k 0)) :
    Paired (oddRun k) (evenRun k) (z - ep k 0) (z - eqv k 0) := by
  have hs := ThreeTwoEvenSides.p0_sides k z hp hq
  exact ⟨.vMinus, hs.1, hs.2⟩

private theorem rep1 (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (oddRun k)) (ep k 1))
    (hq : z ∈ shift (evenTile (evenRun k)) (eqv k 0)) :
    Paired (oddRun k) (evenRun k) (z - ep k 1) (z - eqv k 0) :=
  (ThreeTwoEven.p1_disjoint k z hp hq).elim

private theorem rep2 (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (oddRun k)) (ep k 2))
    (hq : z ∈ shift (evenTile (evenRun k)) (eqv k 0)) :
    Paired (oddRun k) (evenRun k) (z - ep k 2) (z - eqv k 0) := by
  have hs := ThreeRunEvenHorizontal.Second.p2_sides k z hp hq
  exact ⟨.hPlus, hs.1, hs.2⟩

private theorem rep3 (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (oddRun k)) (ep k 3))
    (hq : z ∈ shift (evenTile (evenRun k)) (eqv k 0)) :
    Paired (oddRun k) (evenRun k) (z - ep k 3) (z - eqv k 0) :=
  (ThreeTwoEven.p3_disjoint k z hp hq).elim

private theorem all_raw_pairs (k : ℕ) (i : Fin 4) (j : Fin 2) (z : Site)
    (hp : z ∈ shift (oddTile (oddRun k)) (ep k i.val))
    (hq : z ∈ shift (evenTile (evenRun k)) (eqv k j.val)) :
    Paired (oddRun k) (evenRun k) (z - ep k i.val) (z - eqv k j.val) := by
  fin_cases i <;> fin_cases j
  · exact rep0 k z hp hq
  · exact reflect (oddRun k) (evenRun k) (Paired (oddRun k) (evenRun k))
      (fun _ _ h => paired_halfTurn h) (evenCentre k)
      (ep k 3) (eqv k 0) (ep k 0) (eqv k 1)
      (by simpa using ep_turn k (3 : Fin 4)) (by simpa using eq_turn k (0 : Fin 2))
      (rep3 k) z hp hq
  · exact rep1 k z hp hq
  · exact reflect (oddRun k) (evenRun k) (Paired (oddRun k) (evenRun k))
      (fun _ _ h => paired_halfTurn h) (evenCentre k)
      (ep k 2) (eqv k 0) (ep k 1) (eqv k 1)
      (by simpa using ep_turn k (2 : Fin 4)) (by simpa using eq_turn k (0 : Fin 2))
      (rep2 k) z hp hq
  · exact rep2 k z hp hq
  · exact reflect (oddRun k) (evenRun k) (Paired (oddRun k) (evenRun k))
      (fun _ _ h => paired_halfTurn h) (evenCentre k)
      (ep k 1) (eqv k 0) (ep k 2) (eqv k 1)
      (by simpa using ep_turn k (1 : Fin 4)) (by simpa using eq_turn k (0 : Fin 2))
      (rep1 k) z hp hq
  · exact rep3 k z hp hq
  · exact reflect (oddRun k) (evenRun k) (Paired (oddRun k) (evenRun k))
      (fun _ _ h => paired_halfTurn h) (evenCentre k)
      (ep k 0) (eqv k 0) (ep k 3) (eqv k 1)
      (by simpa using ep_turn k (0 : Fin 4)) (by simpa using eq_turn k (0 : Fin 2))
      (rep0 k) z hp hq

/-- Every actual even-child copy pair has opposite grade-strip witnesses at every common site. -/
theorem all_sites (k : ℕ) :
    ∀ a ∈ evenP (exitWord k), ∀ b ∈ evenQ (exitWord k), ∀ z : Site,
      z ∈ shift (oddTile (oddRun k)) a → z ∈ shift (evenTile (evenRun k)) b →
        Paired (oddRun k) (evenRun k) (z-a) (z-b) := by
  intro a ha b hb z hp hq
  obtain ⟨i, hi, rfl⟩ := exists_getD_of_mem _ ha
  obtain ⟨j, hj, rfl⟩ := exists_getD_of_mem _ hb
  rw [evenP_length] at hi
  rw [evenQ_length] at hj
  exact all_raw_pairs k ⟨i, hi⟩ ⟨j, hj⟩ z hp hq

/-- The full-site provider with the literal register and offset binders. -/
theorem even_exit_contacts (k : ℕ) :
    ∀ u v : Word, regsAt (List.replicate (k + 1) Digit.three ++ [Digit.two]) = (some u, some v) →
      (stateAt (List.replicate (k + 1) Digit.three ++ [Digit.two])).tOdd = oddTile u →
      (stateAt (List.replicate (k + 1) Digit.three ++ [Digit.two])).tEven = evenTile v →
      ∀ a ∈ pOffsetsEven (phase (List.replicate (k + 1) Digit.three ++ [Digit.two]) == 1)
        (parentsAt (List.replicate (k + 1) Digit.three ++ [Digit.two])).odd
        (parentsAt (List.replicate (k + 1) Digit.three ++ [Digit.two])).even,
      ∀ b ∈ qOffsetsEven (phase (List.replicate (k + 1) Digit.three ++ [Digit.two]) == 1)
        (parentsAt (List.replicate (k + 1) Digit.three ++ [Digit.two])).odd
        (parentsAt (List.replicate (k + 1) Digit.three ++ [Digit.two])).even,
      ∀ z : Site, z ∈ shift (oddTile u) a → z ∈ shift (evenTile v) b → Paired u v (z-a) (z-b) := by
  intro u v hr _ _ a ha b hb z hp hq
  change regsAt (exitWord k) = (some u, some v) at hr
  rw [registers_exit] at hr
  simp only [Prod.mk.injEq, Option.some.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  exact all_sites k a ha b hb z hp hq


/-- The actual odd-copy offsets pair under the child half-turn. -/
theorem second_exit_p_halfTurn (k : ℕ) (i : Fin 4) :
    (4, 3 * den k + 4) - ep k (3 - i.val) =
      halfTurnCentre (oddTile (oddRun k)) + ep k i.val :=
  ep_turn k i

/-- The actual even-copy offsets pair under the child half-turn. -/
theorem second_exit_q_halfTurn (k : ℕ) (j : Fin 2) :
    (4, 3 * den k + 4) - eqv k (1 - j.val) =
      halfTurnCentre (evenTile (evenRun k)) + eqv k j.val :=
  eq_turn k j

end FLatticePaper.Tiles.ThreeTwoEvenGrade
