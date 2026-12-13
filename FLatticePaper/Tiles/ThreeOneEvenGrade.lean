import FLatticePaper.Tiles.ThreeOneVerticalSides
import FLatticePaper.Tiles.ThreeRunEvenHorizontal
import FLatticePaper.Tiles.EvenGradeReflection
import FLatticePaper.Tiles.ThreeOneEvenDispatch

/-! # Full-site even contacts after a run of threes and one -/

namespace FLatticePaper.Tiles.ThreeOneEvenGrade

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeOneHorizontal
open MixedCompatEdges MixedCompatGeneral MixedCompatWalks PairedGradeStrips EvenGradeReflection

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

/-- The local three-site terminal column of the P1/Q0 contact. -/
def Terminal (k : ℕ) (x y : Site) : Prop :=
  ∃ t : ℤ, 0 ≤ t ∧ t ≤ 2 ∧
    x = (2 * denominator k, 1 + t) ∧ y = (1 - denominator k, denominator k + t)

/-- Paired grade strips, the terminal column, or its simultaneous parent half-turn. -/
def Contact (k : ℕ) (x y : Site) : Prop :=
  Paired (run k) (run k) x y ∨ Terminal k x y ∨
    ∃ t : ℤ, 0 ≤ t ∧ t ≤ 2 ∧
      x = halfTurn (oddTile (run k)) (2 * denominator k, 1 + t) ∧
      y = halfTurn (evenTile (run k)) (1 - denominator k, denominator k + t)

/-- The exact local relation is preserved by both parent half-turns. -/
theorem contact_halfTurn (k : ℕ) (x y : Site) (h : Contact k x y) :
    Contact k (halfTurn (oddTile (run k)) x) (halfTurn (evenTile (run k)) y) := by
  rcases h with h | ⟨t, ht0, ht2, rfl, rfl⟩ | ⟨t, ht0, ht2, rfl, rfl⟩
  · exact Or.inl (paired_halfTurn h)
  · exact Or.inr (Or.inr ⟨t, ht0, ht2, rfl, rfl⟩)
  · right
    left
    exact ⟨t, ht0, ht2, halfTurn_involution _ _, halfTurn_involution _ _⟩

private theorem terminal_stacked (k : ℕ) (t : ℤ) (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    StackedFormD.StackedAt (run k) (run k)
      (2 * denominator k, 1 + t) (1 - denominator k, denominator k + t) := by
  let z : Site := (denominator k + 1, denominator k + 2 + t)
  have hP : (evenP (exitWord k)).getD 1 0 =
      (1 - denominator k, denominator k + 1) := by
    rw [p_table]
    rfl
  have hQ : (evenQ (exitWord k)).getD 0 0 = (2 * denominator k, 2) := by
    rw [q_table]
    rfl
  have hz : z ∈ shift (oddTile (run k)) ((evenP (exitWord k)).getD 1 0) ∧
      z ∈ shift (evenTile (run k)) ((evenQ (exitWord k)).getD 0 0) := by
    apply (actual_vertical_overlap k z).2
    dsimp [z]
    omega
  have h := vertical_stacked k z hz.1 hz.2
  have eP : z - (evenP (exitWord k)).getD 1 0 = (2 * denominator k, 1 + t) := by
    rw [hP]
    dsimp [z]
    ext <;> simp <;> ring
  have eQ : z - (evenQ (exitWord k)).getD 0 0 =
      (1 - denominator k, denominator k + t) := by
    rw [hQ]
    dsimp [z]
    ext <;> simp <;> ring
  rwa [eP, eQ] at h

/-- Every branch of the full-site relation supplies the original paired strands. -/
theorem contact_stacked (k : ℕ) (x y : Site) (h : Contact k x y) :
    StackedFormD.StackedAt (run k) (run k) x y := by
  rcases h with h | ⟨t, ht0, ht2, rfl, rfl⟩ | ⟨t, ht0, ht2, rfl, rfl⟩
  · exact stacked_of_paired h
  · exact terminal_stacked k t ht0 ht2
  · exact StackedHalfTurn.stackedAt_halfTurn _ _ _ _ (terminal_stacked k t ht0 ht2)

private theorem rep00 (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (run k)) (p k 0))
    (hq : z ∈ shift (evenTile (run k)) (q k 0)) :
    Contact k (z - p k 0) (z - q k 0) := by
  have hden : 2 * denominator k = 4 * ((k : ℤ) + 2) := by
    simp only [denominator, Nat.cast_add, Nat.cast_one]
    ring
  have hp' : z ∈ oddTile (run k) := by
    have h := mem_shift.mp hp
    simpa [p, p_table] using h
  have hq' : z - (4 * ((k : ℤ) + 2), 2) ∈ evenTile (run k) := by
    have h := mem_shift.mp hq
    simpa [q, q_table, hden] using h
  have hs := ThreeOneVerticalSides.positive_vertical_sides k z hp' hq'
  left
  refine ⟨.vPlus, ?_, ?_⟩
  · simpa [p, q, p_table, q_table, hden, run] using hs.1
  · simpa [p, q, p_table, q_table, hden, run, opposite] using hs.2

/-- The first odd copy is disjoint from the second even copy. -/
theorem first_exit_empty01 (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (run k)) (p k 0)) :
    z ∉ shift (evenTile (run k)) (q k 1) := by
  have hd : 4 ≤ denominator k := by dsimp [denominator]; omega
  have hp' : z ∈ ladderF (denominator k) := by
    have h := mem_shift.mp hp
    have ht : oddTile (run k) = ladderF (denominator k) :=
      SiteBase.oddTile_rep_three (k + 1) (by omega)
    rw [ht] at h
    simpa [p, p_table] using h
  have he : evenTile (run k) = stairF (denominator k + 1) := by
    dsimp [run, denominator]
    rw [SiteBase.evenTile_rep_three]
    congr 1
  intro hq
  have hq' : z ∈ shift (stairF (denominator k + 1))
      (2 - 2 * denominator k, 2 * denominator k + 2) := by
    simpa [q, q_table, he] using hq
  exact ThreeOneVerticalGeometry.opposite_empty (denominator k) hd z hp' hq'

/-- Every common site of the terminal pair has the stated local coordinates. -/
theorem first_exit_terminal10 (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (run k)) (p k 1))
    (hq : z ∈ shift (evenTile (run k)) (q k 0)) :
    Terminal k (z - p k 1) (z - q k 0) := by
  have hr := (actual_vertical_overlap k z).1 ⟨hp, hq⟩
  let t : ℤ := z.2 - denominator k - 2
  have ht0 : 0 ≤ t := by dsimp [t]; omega
  have ht2 : t ≤ 2 := by dsimp [t]; omega
  refine ⟨t, ht0, ht2, ?_, ?_⟩
  · simp [p, p_table, t, Prod.ext_iff]; omega
  · simp [q, q_table, t, Prod.ext_iff]; omega

private theorem rep01 (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (run k)) (p k 0))
    (hq : z ∈ shift (evenTile (run k)) (q k 1)) :
    Contact k (z - p k 0) (z - q k 1) :=
  (first_exit_empty01 k z hp hq).elim

private theorem rep10 (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (run k)) (p k 1))
    (hq : z ∈ shift (evenTile (run k)) (q k 0)) :
    Contact k (z - p k 1) (z - q k 0) :=
  Or.inr (Or.inl (first_exit_terminal10 k z hp hq))

private theorem rep20 (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (run k)) (p k 2))
    (hq : z ∈ shift (evenTile (run k)) (q k 0)) :
    Contact k (z - p k 2) (z - q k 0) := by
  have hs := ThreeRunEvenHorizontal.First.horizontal_sides k z hp hq
  exact Or.inl ⟨.hPlus, hs.1, hs.2⟩

private theorem all_raw_pairs (k : ℕ) (i : Fin 4) (j : Fin 2) (z : Site)
    (hp : z ∈ shift (oddTile (run k)) (p k i.val))
    (hq : z ∈ shift (evenTile (run k)) (q k j.val)) :
    Contact k (z - p k i.val) (z - q k j.val) := by
  fin_cases i <;> fin_cases j
  · exact rep00 k z hp hq
  · exact rep01 k z hp hq
  · exact rep10 k z hp hq
  · exact reflect (run k) (run k) (Contact k) (contact_halfTurn k) (childCentre k)
      (p k 2) (q k 0) (p k 1) (q k 1)
      (by simpa using p_turn k (2 : Fin 4)) (by simpa using q_turn k (0 : Fin 2))
      (rep20 k) z hp hq
  · exact rep20 k z hp hq
  · exact reflect (run k) (run k) (Contact k) (contact_halfTurn k) (childCentre k)
      (p k 1) (q k 0) (p k 2) (q k 1)
      (by simpa using p_turn k (1 : Fin 4)) (by simpa using q_turn k (0 : Fin 2))
      (rep10 k) z hp hq
  · exact reflect (run k) (run k) (Contact k) (contact_halfTurn k) (childCentre k)
      (p k 0) (q k 1) (p k 3) (q k 0)
      (by simpa using p_turn k (0 : Fin 4)) (by simpa using q_turn k (1 : Fin 2))
      (rep01 k) z hp hq
  · exact reflect (run k) (run k) (Contact k) (contact_halfTurn k) (childCentre k)
      (p k 0) (q k 0) (p k 3) (q k 1)
      (by simpa using p_turn k (0 : Fin 4)) (by simpa using q_turn k (0 : Fin 2))
      (rep00 k) z hp hq

/-- Every actual pair of even-child copies satisfies the full-site contact relation. -/
theorem all_sites (k : ℕ) :
    ∀ a ∈ evenP (exitWord k), ∀ b ∈ evenQ (exitWord k), ∀ z : Site,
      z ∈ shift (oddTile (run k)) a → z ∈ shift (evenTile (run k)) b → Contact k (z-a) (z-b) := by
  intro a ha b hb z hp hq
  obtain ⟨i, hi, rfl⟩ := exists_getD_of_mem _ ha
  obtain ⟨j, hj, rfl⟩ := exists_getD_of_mem _ hb
  rw [evenP_length] at hi
  rw [evenQ_length] at hj
  exact all_raw_pairs k ⟨i, hi⟩ ⟨j, hj⟩ z hp hq

/-- The same full-site provider with the literal register and offset binders. -/
theorem even_exit_contacts (k : ℕ) :
    ∀ u v : Word, regsAt (List.replicate (k + 1) Digit.three ++ [Digit.one]) = (some u, some v) →
      (stateAt (List.replicate (k + 1) Digit.three ++ [Digit.one])).tOdd = oddTile u →
      (stateAt (List.replicate (k + 1) Digit.three ++ [Digit.one])).tEven = evenTile v →
      ∀ a ∈ pOffsetsEven (phase (List.replicate (k + 1) Digit.three ++ [Digit.one]) == 1)
        (parentsAt (List.replicate (k + 1) Digit.three ++ [Digit.one])).odd
        (parentsAt (List.replicate (k + 1) Digit.three ++ [Digit.one])).even,
      ∀ b ∈ qOffsetsEven (phase (List.replicate (k + 1) Digit.three ++ [Digit.one]) == 1)
        (parentsAt (List.replicate (k + 1) Digit.three ++ [Digit.one])).odd
        (parentsAt (List.replicate (k + 1) Digit.three ++ [Digit.one])).even,
      ∀ z : Site, z ∈ shift (oddTile u) a → z ∈ shift (evenTile v) b → Contact k (z-a) (z-b) := by
  intro u v hr _ _ a ha b hb z hp hq
  change regsAt (exitWord k) = (some u, some v) at hr
  rw [registers_exit] at hr
  simp only [Prod.mk.injEq, Option.some.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  exact all_sites k a ha b hb z hp hq


/-- The actual odd-copy offsets at the first exit. -/
theorem first_exit_p_offsets (k : ℕ) :
    evenP (exitWord k) = [0, (1 - denominator k, denominator k + 1),
      (1, denominator k + 3), (2 - denominator k, 2 * denominator k + 4)] :=
  p_table k

/-- The actual even-copy offsets at the first exit. -/
theorem first_exit_q_offsets (k : ℕ) :
    evenQ (exitWord k) = [(2 * denominator k, 2), (2 - 2 * denominator k, 2 * denominator k + 2)] :=
  q_table k

/-- The actual odd-copy offsets pair under the child half-turn. -/
theorem first_exit_p_halfTurn (k : ℕ) (i : Fin 4) :
    (4, 3 * denominator k + 6) - p k (3 - i.val) =
      halfTurnCentre (oddTile (run k)) + p k i.val :=
  p_turn k i

/-- The actual even-copy offsets pair under the child half-turn. -/
theorem first_exit_q_halfTurn (k : ℕ) (j : Fin 2) :
    (4, 3 * denominator k + 6) - q k (1 - j.val) =
      halfTurnCentre (evenTile (run k)) + q k j.val :=
  q_turn k j

end FLatticePaper.Tiles.ThreeOneEvenGrade
