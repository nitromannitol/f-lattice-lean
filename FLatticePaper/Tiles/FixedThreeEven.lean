import FLatticePaper.Tiles.FixedReflection
import FLatticePaper.Tiles.ThreeOneEvenGrade
import FLatticePaper.Tiles.ThreeTwoEvenGrade

/-! # Fixed mixed-copy witnesses at even-child three-run exits -/

namespace FLatticePaper.Tiles.FixedThreeEven

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle
open MixedCompatEdges MixedCompatGeneral MixedCompatWalks FixedNonbase FixedReflection

private abbrev run1 (k : ℕ) := ThreeOneHorizontal.run k
private abbrev word1 (k : ℕ) := ThreeOneHorizontal.exitWord k
private abbrev den1 (k : ℕ) := ThreeOneHorizontal.denominator k
private abbrev p1 (k i : ℕ) : Site := (evenP (word1 k)).getD i 0
private abbrev q1 (k j : ℕ) : Site := (evenQ (word1 k)).getD j 0
private abbrev C1 (k : ℕ) : Site := (4, 3 * den1 k + 6)

private abbrev run2o (k : ℕ) := ThreeTwoEven.oddRun k
private abbrev run2e (k : ℕ) := ThreeTwoEven.evenRun k
private abbrev word2 (k : ℕ) := ThreeTwoEven.exitWord k
private abbrev p2 (k i : ℕ) : Site := (evenP (word2 k)).getD i 0
private abbrev q2 (k j : ℕ) : Site := (evenQ (word2 k)).getD j 0
private abbrev C2 (k : ℕ) : Site := (4, 3 * ThreeTwoEven.den k + 4)

/-- Every common site of the first-exit copies has the original terminal coordinates. -/
def OnTerminal (k : ℕ) (a b : Site) : Prop :=
  ∀ z : Site, z ∈ shift (oddTile (run1 k)) a → z ∈ shift (evenTile (run1 k)) b →
    ThreeOneEvenGrade.Terminal k (z - a) (z - b)

/-- Every common site has the simultaneous parent half-turn of the terminal coordinates. -/
def OnReflectedTerminal (k : ℕ) (a b : Site) : Prop :=
  ∀ z : Site, z ∈ shift (oddTile (run1 k)) a → z ∈ shift (evenTile (run1 k)) b →
    ∃ t : ℤ, 0 ≤ t ∧ t ≤ 2 ∧
      z - a = halfTurn (oddTile (run1 k)) (2 * den1 k, 1 + t) ∧
      z - b = halfTurn (evenTile (run1 k)) (1 - den1 k, den1 k + t)

/-- The first-exit pair has one fixed grade side, or one of the two fixed terminal forms. -/
def FirstExitWitness (k : ℕ) (a b : Site) : Prop :=
  (∃ s, OnGradeSites (run1 k) (run1 k) a b s) ∨
    (OnTerminal k a b ∧ OnSites (run1 k) (run1 k) a b 0 2) ∨
    (OnReflectedTerminal k a b ∧ OnSites (run1 k) (run1 k) a b 2 0)

private theorem first_grade00 (k : ℕ) : OnGradeSites (run1 k) (run1 k) (p1 k 0) (q1 k 0) .vPlus := by
  intro z hp hq
  have hp' : z ∈ shift (oddTile (run1 k)) (p1 k 0) := by
    simpa only [← coe_shift, Finset.mem_coe] using hp
  have hq' : z ∈ shift (evenTile (run1 k)) (q1 k 0) := by
    simpa only [← coe_shift, Finset.mem_coe] using hq
  have hden : 2 * den1 k = 4 * ((k : ℤ) + 2) := by
    simp only [den1, ThreeOneHorizontal.denominator, Nat.cast_add, Nat.cast_one]
    ring
  have hp0 : z ∈ oddTile (run1 k) := by
    have h := mem_shift.mp hp'
    simpa [p1, ThreeOneEvenGrade.first_exit_p_offsets] using h
  have hq0 : z - (4 * ((k : ℤ) + 2), 2) ∈ evenTile (run1 k) := by
    have h := mem_shift.mp hq'
    simpa [q1, ThreeOneEvenGrade.first_exit_q_offsets, hden] using h
  have hs := ThreeOneVerticalSides.positive_vertical_sides k z hp0 hq0
  simpa [p1, q1, ThreeOneEvenGrade.first_exit_p_offsets,
    ThreeOneEvenGrade.first_exit_q_offsets, hden, run1, ThreeOneHorizontal.run, opposite] using hs

private theorem first_empty01 (k : ℕ) : OnGradeSites (run1 k) (run1 k) (p1 k 0) (q1 k 1) .hPlus := by
  intro z hp hq
  have hp' : z ∈ shift (oddTile (run1 k)) (p1 k 0) := by
    simpa only [← coe_shift, Finset.mem_coe] using hp
  have hq' : z ∈ shift (evenTile (run1 k)) (q1 k 1) := by
    simpa only [← coe_shift, Finset.mem_coe] using hq
  exact (ThreeOneEvenGrade.first_exit_empty01 k z hp' hq').elim

private theorem first_grade20 (k : ℕ) : OnGradeSites (run1 k) (run1 k) (p1 k 2) (q1 k 0) .hPlus := by
  intro z hp hq
  apply ThreeRunEvenHorizontal.First.horizontal_sides k z
  · simpa only [← coe_shift, Finset.mem_coe] using hp
  · simpa only [← coe_shift, Finset.mem_coe] using hq

private theorem first_terminal10 (k : ℕ) :
    OnTerminal k (p1 k 1) (q1 k 0) ∧ OnSites (run1 k) (run1 k) (p1 k 1) (q1 k 0) 0 2 := by
  constructor
  · intro z hp hq
    exact ThreeOneEvenGrade.first_exit_terminal10 k z hp hq
  · intro z hp hq
    apply ThreeOneHorizontal.vertical_strands k z
    · simpa only [← coe_shift, Finset.mem_coe] using hp
    · simpa only [← coe_shift, Finset.mem_coe] using hq

private theorem half_strands02 (u v : Word) (x y : Site)
    (h : x ∈ oddStr u 0 ∧ y ∈ evenStr v 2) :
    halfTurn (oddTile u) x ∈ oddStr u 2 ∧ halfTurn (evenTile v) y ∈ evenStr v 0 := by
  constructor
  · change halfTurn (oddTile u) x ∈
      (strPart (oddTile u) (hWordOf u false) (vWordOf u false) 0).map (halfTurn (oddTile u))
    exact List.mem_map.mpr ⟨x, h.1, rfl⟩
  · have hy := h.2
    change y ∈ (strPart (evenTile v) (hWordOf v true) (vWordOf v true) 0).map
      (halfTurn (evenTile v)) at hy
    obtain ⟨z, hz, he⟩ := List.mem_map.mp hy
    rw [← he, EvenGradeReflection.halfTurn_involution]
    change z ∈ strPart (evenTile v) (hWordOf v true) (vWordOf v true) 0
    exact hz

private theorem reflect_sites02 (u v : Word) (C a b a' b' : Site)
    (ha : C - a' = halfTurnCentre (oddTile u) + a)
    (hb : C - b' = halfTurnCentre (evenTile v) + b)
    (h : OnSites u v a b 0 2) : OnSites u v a' b' 2 0 := by
  intro z hp hq
  refine FixedReflection.reflect_relation u v C a b a' b'
    (fun x y => x ∈ oddStr u 0 ∧ y ∈ evenStr v 2)
    (fun x y => x ∈ oddStr u 2 ∧ y ∈ evenStr v 0) ha hb
    (half_strands02 u v) ?_ z ?_ ?_
  · intro x hx hy
    exact h x (by simpa only [← coe_shift, Finset.mem_coe] using hx)
      (by simpa only [← coe_shift, Finset.mem_coe] using hy)
  · simpa only [← coe_shift, Finset.mem_coe] using hp
  · simpa only [← coe_shift, Finset.mem_coe] using hq

private theorem reflected_terminal (k : ℕ) (a b a' b' : Site)
    (ha : C1 k - a' = halfTurnCentre (oddTile (run1 k)) + a)
    (hb : C1 k - b' = halfTurnCentre (evenTile (run1 k)) + b)
    (h : OnTerminal k a b) : OnReflectedTerminal k a' b' := by
  intro z hp hq
  refine FixedReflection.reflect_relation (run1 k) (run1 k) (C1 k) a b a' b'
    (ThreeOneEvenGrade.Terminal k)
    (fun x y => ∃ t : ℤ, 0 ≤ t ∧ t ≤ 2 ∧
      x = halfTurn (oddTile (run1 k)) (2 * den1 k, 1 + t) ∧
      y = halfTurn (evenTile (run1 k)) (1 - den1 k, den1 k + t))
    ha hb ?_ h z hp hq
  intro x y ht
  obtain ⟨t, ht0, ht2, rfl, rfl⟩ := ht
  exact ⟨t, ht0, ht2, rfl, rfl⟩

/-- Every actual even-child pair at a first three-run exit has a uniform fixed witness. -/
theorem first_exit_indexed (k : ℕ) (i : Fin 4) (j : Fin 2) :
    FirstExitWitness k (p1 k i.val) (q1 k j.val) := by
  fin_cases i <;> fin_cases j
  · exact Or.inl ⟨.vPlus, first_grade00 k⟩
  · exact Or.inl ⟨.hPlus, first_empty01 k⟩
  · exact Or.inr (Or.inl (first_terminal10 k))
  · left
    refine ⟨.hMinus, ?_⟩
    exact reflect_grade _ _ (C1 k) (p1 k 2) (q1 k 0) (p1 k 1) (q1 k 1) .hPlus
      (by simpa using ThreeOneEvenGrade.first_exit_p_halfTurn k (2 : Fin 4))
      (by simpa using ThreeOneEvenGrade.first_exit_q_halfTurn k (0 : Fin 2)) (first_grade20 k)
  · exact Or.inl ⟨.hPlus, first_grade20 k⟩
  · right
    right
    refine ⟨?_, ?_⟩
    · exact reflected_terminal k (p1 k 1) (q1 k 0) (p1 k 2) (q1 k 1)
        (by simpa using ThreeOneEvenGrade.first_exit_p_halfTurn k (1 : Fin 4))
        (by simpa using ThreeOneEvenGrade.first_exit_q_halfTurn k (0 : Fin 2)) (first_terminal10 k).1
    · exact reflect_sites02 _ _ (C1 k) (p1 k 1) (q1 k 0) (p1 k 2) (q1 k 1)
        (by simpa using ThreeOneEvenGrade.first_exit_p_halfTurn k (1 : Fin 4))
        (by simpa using ThreeOneEvenGrade.first_exit_q_halfTurn k (0 : Fin 2)) (first_terminal10 k).2
  · left
    refine ⟨.hMinus, ?_⟩
    exact reflect_grade _ _ (C1 k) (p1 k 0) (q1 k 1) (p1 k 3) (q1 k 0) .hPlus
      (by simpa using ThreeOneEvenGrade.first_exit_p_halfTurn k (0 : Fin 4))
      (by simpa using ThreeOneEvenGrade.first_exit_q_halfTurn k (1 : Fin 2)) (first_empty01 k)
  · left
    refine ⟨.vMinus, ?_⟩
    exact reflect_grade _ _ (C1 k) (p1 k 0) (q1 k 0) (p1 k 3) (q1 k 1) .vPlus
      (by simpa using ThreeOneEvenGrade.first_exit_p_halfTurn k (0 : Fin 4))
      (by simpa using ThreeOneEvenGrade.first_exit_q_halfTurn k (0 : Fin 2)) (first_grade00 k)

private theorem second_grade00 (k : ℕ) : OnGradeSites (run2o k) (run2e k) (p2 k 0) (q2 k 0) .vMinus := by
  intro z hp hq
  apply ThreeTwoEvenSides.p0_sides k z
  · simpa only [← coe_shift, Finset.mem_coe] using hp
  · simpa only [← coe_shift, Finset.mem_coe] using hq

private theorem second_empty10 (k : ℕ) : OnGradeSites (run2o k) (run2e k) (p2 k 1) (q2 k 0) .hPlus := by
  intro z hp hq
  have hp' : z ∈ shift (oddTile (run2o k)) (p2 k 1) := by
    simpa only [← coe_shift, Finset.mem_coe] using hp
  have hq' : z ∈ shift (evenTile (run2e k)) (q2 k 0) := by
    simpa only [← coe_shift, Finset.mem_coe] using hq
  exact (ThreeTwoEven.p1_disjoint k z hp' hq').elim

private theorem second_grade20 (k : ℕ) : OnGradeSites (run2o k) (run2e k) (p2 k 2) (q2 k 0) .hPlus := by
  intro z hp hq
  apply ThreeRunEvenHorizontal.Second.p2_sides k z
  · simpa only [← coe_shift, Finset.mem_coe] using hp
  · simpa only [← coe_shift, Finset.mem_coe] using hq

private theorem second_empty30 (k : ℕ) : OnGradeSites (run2o k) (run2e k) (p2 k 3) (q2 k 0) .hPlus := by
  intro z hp hq
  have hp' : z ∈ shift (oddTile (run2o k)) (p2 k 3) := by
    simpa only [← coe_shift, Finset.mem_coe] using hp
  have hq' : z ∈ shift (evenTile (run2e k)) (q2 k 0) := by
    simpa only [← coe_shift, Finset.mem_coe] using hq
  exact (ThreeTwoEven.p3_disjoint k z hp' hq').elim

/-- Every actual even-child pair at a second three-run exit has one fixed grade side. -/
theorem second_exit_indexed (k : ℕ) (i : Fin 4) (j : Fin 2) :
    ∃ s, OnGradeSites (run2o k) (run2e k) (p2 k i.val) (q2 k j.val) s := by
  fin_cases i <;> fin_cases j
  · exact ⟨.vMinus, second_grade00 k⟩
  · refine ⟨.hMinus, ?_⟩
    exact reflect_grade _ _ (C2 k) (p2 k 3) (q2 k 0) (p2 k 0) (q2 k 1) .hPlus
      (by simpa using ThreeTwoEvenGrade.second_exit_p_halfTurn k (3 : Fin 4))
      (by simpa using ThreeTwoEvenGrade.second_exit_q_halfTurn k (0 : Fin 2)) (second_empty30 k)
  · exact ⟨.hPlus, second_empty10 k⟩
  · refine ⟨.hMinus, ?_⟩
    exact reflect_grade _ _ (C2 k) (p2 k 2) (q2 k 0) (p2 k 1) (q2 k 1) .hPlus
      (by simpa using ThreeTwoEvenGrade.second_exit_p_halfTurn k (2 : Fin 4))
      (by simpa using ThreeTwoEvenGrade.second_exit_q_halfTurn k (0 : Fin 2)) (second_grade20 k)
  · exact ⟨.hPlus, second_grade20 k⟩
  · refine ⟨.hMinus, ?_⟩
    exact reflect_grade _ _ (C2 k) (p2 k 1) (q2 k 0) (p2 k 2) (q2 k 1) .hPlus
      (by simpa using ThreeTwoEvenGrade.second_exit_p_halfTurn k (1 : Fin 4))
      (by simpa using ThreeTwoEvenGrade.second_exit_q_halfTurn k (0 : Fin 2)) (second_empty10 k)
  · exact ⟨.hPlus, second_empty30 k⟩
  · refine ⟨.vPlus, ?_⟩
    exact reflect_grade _ _ (C2 k) (p2 k 0) (q2 k 0) (p2 k 3) (q2 k 1) .vMinus
      (by simpa using ThreeTwoEvenGrade.second_exit_p_halfTurn k (0 : Fin 4))
      (by simpa using ThreeTwoEvenGrade.second_exit_q_halfTurn k (0 : Fin 2)) (second_grade00 k)

/-- The first-exit witness for every pair of actual even-child offsets. -/
theorem first_exit_offsets (k : ℕ) (a : Site) (ha : a ∈ evenP (word1 k))
    (b : Site) (hb : b ∈ evenQ (word1 k)) : FirstExitWitness k a b := by
  obtain ⟨i, hi, rfl⟩ := exists_getD_of_mem _ ha
  obtain ⟨j, hj, rfl⟩ := exists_getD_of_mem _ hb
  rw [evenP_length] at hi
  rw [evenQ_length] at hj
  exact first_exit_indexed k ⟨i, hi⟩ ⟨j, hj⟩

/-- The second-exit witness for every pair of actual even-child offsets. -/
theorem second_exit_offsets (k : ℕ) (a : Site) (ha : a ∈ evenP (word2 k))
    (b : Site) (hb : b ∈ evenQ (word2 k)) :
    ∃ s, OnGradeSites (run2o k) (run2e k) a b s := by
  obtain ⟨i, hi, rfl⟩ := exists_getD_of_mem _ ha
  obtain ⟨j, hj, rfl⟩ := exists_getD_of_mem _ hb
  rw [evenP_length] at hi
  rw [evenQ_length] at hj
  exact second_exit_indexed k ⟨i, hi⟩ ⟨j, hj⟩


/-- A fixed grade-side witness gives one fixed opposite strand pair. -/
theorem fixedSites_of_grade (u v : Word) (a b : Site) (s : Side)
    (h : OnGradeSites u v a b s) : FixedSites u v a b := by
  cases s
  · left
    intro z hp hq
    obtain ⟨hP, hQ⟩ := h z hp hq
    exact ⟨MixedStripStrands.strand0_odd u _ hP, MixedStripStrands.strand2_even v _ hQ⟩
  · right
    left
    intro z hp hq
    obtain ⟨hP, hQ⟩ := h z hp hq
    exact ⟨MixedStripStrands.strand2_odd u _ hP, MixedStripStrands.strand0_even v _ hQ⟩
  · right
    right
    right
    intro z hp hq
    obtain ⟨hP, hQ⟩ := h z hp hq
    exact ⟨MixedVerticalStrands.strand3_odd u _ hP, MixedVerticalStrands.strand1_even v _ hQ⟩
  · right
    right
    left
    intro z hp hq
    obtain ⟨hP, hQ⟩ := h z hp hq
    exact ⟨MixedVerticalStrands.strand1_odd u _ hP, MixedVerticalStrands.strand3_even v _ hQ⟩

/-- Each first-exit even-child copy pair has one fixed opposite pair of strands. -/
theorem first_exit_fixedSites (k : ℕ) (a : Site) (ha : a ∈ evenP (word1 k))
    (b : Site) (hb : b ∈ evenQ (word1 k)) : FixedSites (run1 k) (run1 k) a b := by
  rcases first_exit_offsets k a ha b hb with ⟨s, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩
  · exact fixedSites_of_grade _ _ _ _ s hs
  · exact Or.inl hs
  · exact Or.inr (Or.inl hs)

/-- Each second-exit even-child copy pair has one fixed opposite pair of strands. -/
theorem second_exit_fixedSites (k : ℕ) (a : Site) (ha : a ∈ evenP (word2 k))
    (b : Site) (hb : b ∈ evenQ (word2 k)) : FixedSites (run2o k) (run2e k) a b := by
  obtain ⟨s, hs⟩ := second_exit_offsets k a ha b hb
  exact fixedSites_of_grade _ _ _ _ s hs


/-- The first-exit fixed pair with the literal register and standard-offset inputs. -/
theorem first_exit_registers (k : ℕ) (u v : Word)
    (hr : regsAt (List.replicate (k + 1) Digit.three ++ [Digit.one]) = (some u, some v))
    (a : Site) (ha : a ∈ pOffsetsEven
      (phase (List.replicate (k + 1) Digit.three ++ [Digit.one]) == 1)
      (parentsAt (List.replicate (k + 1) Digit.three ++ [Digit.one])).odd
      (parentsAt (List.replicate (k + 1) Digit.three ++ [Digit.one])).even)
    (b : Site) (hb : b ∈ qOffsetsEven
      (phase (List.replicate (k + 1) Digit.three ++ [Digit.one]) == 1)
      (parentsAt (List.replicate (k + 1) Digit.three ++ [Digit.one])).odd
      (parentsAt (List.replicate (k + 1) Digit.three ++ [Digit.one])).even) :
    FixedSites u v a b := by
  change regsAt (word1 k) = (some u, some v) at hr
  rw [ThreeOneHorizontal.registers_exit] at hr
  simp only [Prod.mk.injEq, Option.some.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  exact first_exit_fixedSites k a ha b hb

/-- The second-exit fixed pair with the literal register and standard-offset inputs. -/
theorem second_exit_registers (k : ℕ) (u v : Word)
    (hr : regsAt (List.replicate (k + 1) Digit.three ++ [Digit.two]) = (some u, some v))
    (a : Site) (ha : a ∈ pOffsetsEven
      (phase (List.replicate (k + 1) Digit.three ++ [Digit.two]) == 1)
      (parentsAt (List.replicate (k + 1) Digit.three ++ [Digit.two])).odd
      (parentsAt (List.replicate (k + 1) Digit.three ++ [Digit.two])).even)
    (b : Site) (hb : b ∈ qOffsetsEven
      (phase (List.replicate (k + 1) Digit.three ++ [Digit.two]) == 1)
      (parentsAt (List.replicate (k + 1) Digit.three ++ [Digit.two])).odd
      (parentsAt (List.replicate (k + 1) Digit.three ++ [Digit.two])).even) :
    FixedSites u v a b := by
  change regsAt (word2 k) = (some u, some v) at hr
  rw [ThreeTwoEven.registers_exit] at hr
  simp only [Prod.mk.injEq, Option.some.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  exact second_exit_fixedSites k a ha b hb

end FLatticePaper.Tiles.FixedThreeEven
