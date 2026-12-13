import FLatticePaper.Tiles.FixedThreeEven
import FLatticePaper.Tiles.FixedThreeOdd
import FLatticePaper.Tiles.FixedDispatch
import FLatticePaper.Tiles.TwoRunExitRegisters
import FLatticePaper.Tiles.StackedTerminalRotation

/-! # Fixed mixed interfaces at the two-run exits -/

namespace FLatticePaper.Tiles.FixedTwoExits

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle
open MixedCompatEdges MixedCompatGeneral MixedCompatWalks FixedNonbase FixedTransport
open RotationOffsets StackedStripRotation FixedReflection FixedThreeEven

private abbrev threeRun (k : ℕ) : Word := ThreeOneHorizontal.run k
private abbrev firstWord (k : ℕ) : Word := ThreeOneHorizontal.exitWord k
private abbrev secondWord (k : ℕ) : Word := ThreeTwoEven.exitWord k
private abbrev twoRun (k : ℕ) : Word := List.replicate (k + 1) Digit.two
private abbrev twoPrev (k : ℕ) : Word := List.replicate k Digit.two
private abbrev twoOne (k : ℕ) : Word := twoRun k ++ [Digit.one]
private abbrev twoThree (k : ℕ) : Word := twoRun k ++ [Digit.three]

private theorem swap_one (k : ℕ) : swapW (firstWord k) = twoOne k :=
  StackedFormDBase.swap_three_run_one (k + 1)

private theorem swap_two (k : ℕ) : swapW (secondWord k) = twoThree k :=
  StackedFormDBase.swap_three_run_two k

private theorem turn_half_odd (u : Word) (x : Site) :
    turnSite (fracOdd u) (halfTurn (oddTile u) x) =
      halfTurn (evenTile (swapW u)) (turnSite (fracOdd u) x) := by
  rw [MixedStripStrands.halfTurn_odd, MixedStripStrands.halfTurn_even]
  have hf : fracEven (swapW u) = (fracOdd u).rotate := AltItem4.curE_swapW u
  have hv := AltItem4.texV_rot_odd (fracOdd u) (parentsAt_valid u).current_odd_parity
  simp only [XO, XE]
  rw [hf, hv.1, hv.2]
  ext <;> simp [turnSite, tF, tV, mulI, texV1Odd, texV2] <;> ring

private theorem turn_half_even (u : Word) (y : Site) :
    turnSite (fracEven u) (halfTurn (evenTile u) y) =
      halfTurn (oddTile (swapW u)) (turnSite (fracEven u) y) := by
  rw [MixedStripStrands.halfTurn_even, MixedStripStrands.halfTurn_odd]
  have hf : fracOdd (swapW u) = (fracEven u).rotate := AltItem4.curO_swapW u
  have hv := AltItem4.texV_rot_even (fracEven u) (parentsAt_valid u).current_even_parity
  simp only [XO, XE]
  rw [hf, hv.1, hv.2]
  ext <;> simp [turnSite, tF, tV, mulI, texV1Even, texV2] <;> ring

private def reflectedTerminal (k : ℕ) (x y : Site) : Prop :=
  ∃ t : ℤ, 0 ≤ t ∧ t ≤ 2 ∧
    x = halfTurn (oddTile (threeRun k)) (2 * ThreeOneHorizontal.denominator k, 1 + t) ∧
    y = halfTurn (evenTile (threeRun k))
      (1 - ThreeOneHorizontal.denominator k, ThreeOneHorizontal.denominator k + t)

private theorem turned_terminal (k : ℕ) (x y : Site) (h : ThreeOneEvenGrade.Terminal k x y) :
    StrandPair (swapW (threeRun k)) (swapW (threeRun k)) 0 2
      (mulI y - tF (fracEven (threeRun k))) (mulI x - tF (fracOdd (threeRun k))) := by
  obtain ⟨t, ht0, ht2, rfl, rfl⟩ := h
  change turnSite (fracEven (threeRun k))
      (1 - ThreeOneHorizontal.denominator k, ThreeOneHorizontal.denominator k + t) ∈
      oddStr (swapW (threeRun k)) 0 ∧
    turnSite (fracOdd (threeRun k)) (2 * ThreeOneHorizontal.denominator k, 1 + t) ∈
      evenStr (swapW (threeRun k)) 2
  have hd : ThreeOneHorizontal.denominator k = 2 * ((k : ℤ) + 2) := by
    simp [ThreeOneHorizontal.denominator, Nat.cast_add]
    ring
  rw [hd]
  exact StackedTerminalRotation.turned_terminal_fixed k t ht0 ht2

private theorem turned_reflected_terminal (k : ℕ) (x y : Site) (h : reflectedTerminal k x y) :
    StrandPair (swapW (threeRun k)) (swapW (threeRun k)) 2 0
      (mulI y - tF (fracEven (threeRun k))) (mulI x - tF (fracOdd (threeRun k))) := by
  obtain ⟨t, ht0, ht2, rfl, rfl⟩ := h
  change turnSite (fracEven (threeRun k))
      (halfTurn (evenTile (threeRun k))
        (1 - ThreeOneHorizontal.denominator k, ThreeOneHorizontal.denominator k + t)) ∈
      oddStr (swapW (threeRun k)) 2 ∧
    turnSite (fracOdd (threeRun k))
      (halfTurn (oddTile (threeRun k)) (2 * ThreeOneHorizontal.denominator k, 1 + t)) ∈
      evenStr (swapW (threeRun k)) 0
  have hd : ThreeOneHorizontal.denominator k = 2 * ((k : ℤ) + 2) := by
    simp [ThreeOneHorizontal.denominator, Nat.cast_add]
    ring
  rw [turn_half_even, turn_half_odd, hd]
  exact StackedTerminalRotation.halfTurn_turned_terminal_fixed k t ht0 ht2

/-- Rotate a single actual copy pair using its whole-site local relation. -/
private theorem rotate_relation (u v : Word) (child : Fraction) (a b a' b' : Site)
    (R : Site → Site → Prop) (i j : Fin 4)
    (ha : a' = mulI b + tF (fracEven v) - tF child)
    (hb : b' = mulI a + tF (fracOdd u) - tF child)
    (hrot : ∀ x y, R x y → StrandPair (swapW v) (swapW u) i j
      (mulI y - tF (fracEven v)) (mulI x - tF (fracOdd u)))
    (hsource : ∀ z, z ∈ shift (oddTile u) a → z ∈ shift (evenTile v) b → R (z-a) (z-b)) :
    OnSites (swapW v) (swapW u) a' b' i j := by
  have h := RotationOffsets.pair_transport (fracOdd u) (fracEven v) child
    (oddTile u) (evenTile v) (oddTile (swapW v)) (evenTile (swapW u))
    [a] [b] [a'] [b'] R (StrandPair (swapW v) (swapW u) i j)
    (rot_standard_tiles u).1 (rot_standard_tiles v).2
    (by
      intro c hc
      simp only [List.mem_singleton] at hc
      subst c
      exact ⟨b, by simp, ha⟩)
    (by
      intro c hc
      simp only [List.mem_singleton] at hc
      subst c
      exact ⟨a, by simp, hb⟩)
    hrot
    (by
      intro c hc d hd z hp hq
      simp only [List.mem_singleton] at hc hd
      subst c
      subst d
      exact hsource z hp hq)
  intro z hp hq
  apply h a' (by simp) b' (by simp) z
  · simpa only [← coe_shift, Finset.mem_coe] using hp
  · simpa only [← coe_shift, Finset.mem_coe] using hq

/-- Rotate the complete fixed-grade/terminal alternative of a first-exit even-child pair. -/
private theorem rotate_first_witness (k : ℕ) (child : Fraction) (a b a' b' : Site)
    (ha : a' = mulI b + tF (fracEven (threeRun k)) - tF child)
    (hb : b' = mulI a + tF (fracOdd (threeRun k)) - tF child)
    (h : FirstExitWitness k a b) :
    FixedSites (swapW (threeRun k)) (swapW (threeRun k)) a' b' := by
  rcases h with ⟨s, hs⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact rotate_fixed_grade_sites (threeRun k) (threeRun k) child a b a' b' s ha hb hs
  · left
    exact rotate_relation (threeRun k) (threeRun k) child a b a' b'
      (ThreeOneEvenGrade.Terminal k) 0 2 ha hb (turned_terminal k) ht
  · right
    left
    exact rotate_relation (threeRun k) (threeRun k) child a b a' b'
      (reflectedTerminal k) 2 0 ha hb (turned_reflected_terminal k) ht

/-- A fixed-grade odd-child source gives fixed-strand swapped even-child pairs. -/
private theorem odd_grade_to_even (w u v : Word) (hr : regsAt w = (some u, some v))
    (hsource : ∀ a ∈ oddP w, ∀ b ∈ oddQ w, FixedThreeOdd.FixedGrade u v a b) :
    ∀ a' ∈ evenP (swapW w), ∀ b' ∈ evenQ (swapW w), FixedSites (swapW v) (swapW u) a' b' := by
  intro a' ha' b' hb'
  obtain ⟨b, hb, eb⟩ := oddQ_surj_evenP w ha'
  obtain ⟨a, ha, ea⟩ := oddP_surj_evenQ w hb'
  have hp := (WeakStepAssembly.regsAt_parents w).1 u (by rw [hr])
  have hq := (WeakStepAssembly.regsAt_parents w).2 v (by rw [hr])
  obtain ⟨s, hs⟩ := hsource a ha b hb
  apply rotate_fixed_grade_sites u v ((parentsAt w).current .odd) a b a' b' s
  · simpa only [hq] using eb
  · simpa only [hp] using ea
  · intro z hz₁ hz₂
    exact hs z (by simpa only [← coe_shift, Finset.mem_coe] using hz₁)
      (by simpa only [← coe_shift, Finset.mem_coe] using hz₂)

/-- A fixed-grade even-child source gives fixed-strand swapped odd-child pairs. -/
private theorem even_grade_to_odd (w u v : Word) (hr : regsAt w = (some u, some v))
    (hsource : ∀ a ∈ evenP w, ∀ b ∈ evenQ w, ∃ s, OnGradeSites u v a b s) :
    ∀ a' ∈ oddP (swapW w), ∀ b' ∈ oddQ (swapW w), FixedSites (swapW v) (swapW u) a' b' := by
  intro a' ha' b' hb'
  obtain ⟨b, hb, eb⟩ := evenQ_surj_oddP w ha'
  obtain ⟨a, ha, ea⟩ := evenP_surj_oddQ w hb'
  have hp := (WeakStepAssembly.regsAt_parents w).1 u (by rw [hr])
  have hq := (WeakStepAssembly.regsAt_parents w).2 v (by rw [hr])
  obtain ⟨s, hs⟩ := hsource a ha b hb
  apply rotate_fixed_grade_sites u v ((parentsAt w).current .even) a b a' b' s
  · simpa only [hq] using eb
  · simpa only [hp] using ea
  · exact hs

/-- The exact first-exit even-child grade and terminal alternatives give the rotated pairs. -/
private theorem first_even_to_odd (k : ℕ) :
    ∀ a' ∈ oddP (swapW (firstWord k)), ∀ b' ∈ oddQ (swapW (firstWord k)),
      FixedSites (swapW (threeRun k)) (swapW (threeRun k)) a' b' := by
  intro a' ha' b' hb'
  obtain ⟨b, hb, eb⟩ := evenQ_surj_oddP (firstWord k) ha'
  obtain ⟨a, ha, ea⟩ := evenP_surj_oddQ (firstWord k) hb'
  have hr := ThreeOneHorizontal.registers_exit k
  have hp := (WeakStepAssembly.regsAt_parents (firstWord k)).1 (threeRun k) (by rw [hr])
  have hq := (WeakStepAssembly.regsAt_parents (firstWord k)).2 (threeRun k) (by rw [hr])
  apply rotate_first_witness k ((parentsAt (firstWord k)).current .even) a b a' b'
  · simpa only [hq] using eb
  · simpa only [hp] using ea
  · exact first_exit_offsets k a ha b hb

/-- The rotated even-child source gives the fixed odd-child interface at the first two-run exit. -/
theorem two_one_odd_sites (k : ℕ) :
    ∀ a ∈ oddP (twoOne k), ∀ b ∈ oddQ (twoOne k), FixedSites (twoRun k) (twoRun k) a b := by
  have h := first_even_to_odd k
  rw [swap_one] at h
  simpa only [threeRun, ThreeOneHorizontal.run, AltRotStep.swapW_replicate_three, twoRun] using h

/-- The rotated odd-child source gives the fixed even-child interface at the first two-run exit. -/
theorem two_one_even_sites (k : ℕ) :
    ∀ a ∈ evenP (twoOne k), ∀ b ∈ evenQ (twoOne k), FixedSites (twoRun k) (twoRun k) a b := by
  have h := odd_grade_to_even (firstWord k) (threeRun k) (threeRun k)
    (ThreeOneHorizontal.registers_exit k) (FixedThreeOdd.First.fixed_grade k)
  rw [swap_one] at h
  simpa only [threeRun, ThreeOneHorizontal.run, AltRotStep.swapW_replicate_three, twoRun] using h

/-- The rotated even-child source gives the fixed odd-child interface at the second two-run exit. -/
theorem two_three_odd_sites (k : ℕ) :
    ∀ a ∈ oddP (twoThree k), ∀ b ∈ oddQ (twoThree k), FixedSites (twoPrev k) (twoRun k) a b := by
  have h := even_grade_to_odd (secondWord k) (ThreeTwoEven.oddRun k) (ThreeTwoEven.evenRun k)
    (ThreeTwoEven.registers_exit k) (fun a ha b hb => FixedThreeEven.second_exit_offsets k a ha b hb)
  rw [swap_two] at h
  simpa only [ThreeTwoEven.oddRun, ThreeTwoEven.evenRun,
    AltRotStep.swapW_replicate_three, twoRun, twoPrev] using h

/-- The rotated odd-child source gives the fixed even-child interface at the second two-run exit. -/
theorem two_three_even_sites (k : ℕ) :
    ∀ a ∈ evenP (twoThree k), ∀ b ∈ evenQ (twoThree k), FixedSites (twoPrev k) (twoRun k) a b := by
  have h := odd_grade_to_even (secondWord k) (ThreeTwoEven.oddRun k) (ThreeTwoEven.evenRun k)
    (ThreeTwoEven.registers_exit k) (FixedThreeOdd.Second.fixed_grade k)
  rw [swap_two] at h
  simpa only [ThreeTwoEven.oddRun, ThreeTwoEven.evenRun,
    AltRotStep.swapW_replicate_three, twoRun, twoPrev] using h

/-- Both actual standard children have fixed mixed interfaces after a positive run of twos and one. -/
theorem two_one (k : ℕ) :
    FixedDispatch.FixedStandard (List.replicate (k + 1) Digit.two ++ [Digit.one]) := by
  constructor
  · intro u v hr _ _ a ha b hb
    rw [TwoRunExitRegisters.registers_two_one] at hr
    simp only [Prod.mk.injEq, Option.some.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact two_one_odd_sites k a ha b hb
  · intro u v hr _ _ a ha b hb
    rw [TwoRunExitRegisters.registers_two_one] at hr
    simp only [Prod.mk.injEq, Option.some.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact two_one_even_sites k a ha b hb

/-- Both actual standard children have fixed mixed interfaces after a positive run of twos and three. -/
theorem two_three (k : ℕ) :
    FixedDispatch.FixedStandard (List.replicate (k + 1) Digit.two ++ [Digit.three]) := by
  constructor
  · intro u v hr _ _ a ha b hb
    rw [TwoRunExitRegisters.registers_two_three] at hr
    simp only [Prod.mk.injEq, Option.some.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact two_three_odd_sites k a ha b hb
  · intro u v hr _ _ a ha b hb
    rw [TwoRunExitRegisters.registers_two_three] at hr
    simp only [Prod.mk.injEq, Option.some.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact two_three_even_sites k a ha b hb

end FLatticePaper.Tiles.FixedTwoExits
