import FLatticePaper.Tiles.StackedStripRotation
import FLatticePaper.Tiles.StackedFormD
import FLatticePaper.Tiles.SpecialCells

/-! # The three-site mixed contact at the terminal horizontal columns -/

namespace FLatticePaper.Tiles.StackedTerminalRotation

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings MixedOverlapStrings MixedStripStrands
open StackedStripRotation

private theorem initial_double_q (xs : BinaryWord) (t : ℤ) (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    (t, 0) ∈ stringSites false false (Letter.q :: Letter.q :: xs) := by
  interval_cases t <;> simp [stringSites, origins, startPos, dxdy, baseSites]

private abbrev threeRun (k : ℕ) : Word := List.replicate (k + 1) Digit.three
private abbrev twoRun (k : ℕ) : Word := List.replicate (k + 1) Digit.two
private abbrev den (k : ℕ) : ℤ := 2 * ((k : ℤ) + 2)

private theorem swapped_run (k : ℕ) : swapW (threeRun k) = twoRun k :=
  AltRotStep.swapW_replicate_three (k + 1)

private theorem odd_fraction (k : ℕ) : fracOdd (threeRun k) = ⟨1, den k⟩ := by
  change (parentsAt (threeRun k)).current .odd = _
  rw [BaseTileProps.cur_odd_three]
  simp only [den, Nat.cast_add, Nat.cast_one]
  congr 1

private theorem even_fraction (k : ℕ) : fracEven (threeRun k) = ⟨1, den k + 1⟩ := by
  change (parentsAt (threeRun k)).current .even = _
  rw [BaseTileProps.cur_even_three]
  simp only [den, Nat.cast_add, Nat.cast_one]
  congr 1

private theorem rotated_odd_fraction (k : ℕ) :
    fracEven (swapW (threeRun k)) = ⟨den k - 1, den k + 1⟩ := by
  have hf : fracEven (swapW (threeRun k)) = (fracOdd (threeRun k)).rotate :=
    AltItem4.curE_swapW (threeRun k)
  have parity : (fracOdd (threeRun k)).Odd := (parentsAt_valid (threeRun k)).current_odd_parity
  rw [hf, Fraction.rotate_of_odd parity, odd_fraction]

private theorem initial_odd (k : ℕ) (t : ℤ) (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    (t, 0) ∈ oddStr (swapW (threeRun k)) 0 := by
  rw [swapped_run]
  change (t, 0) ∈ strPart (oddTile (twoRun k)) (hWordOf (twoRun k) false)
    (vWordOf (twoRun k) false) 0
  rw [SpecialCells.hWord_two_false]
  have hlen : 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 := by omega
  rw [hlen, List.replicate_succ, List.replicate_succ]
  simpa [strPart, SiteLowLeft.lowLeft_oddTile] using initial_double_q _ t ht0 ht2

private theorem initial_even (k : ℕ) (t : ℤ) (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    (t, 0) ∈ evenStr (swapW (threeRun k)) 0 := by
  rw [swapped_run]
  change (t, 0) ∈ strPart (evenTile (twoRun k)) (hWordOf (twoRun k) true)
    (vWordOf (twoRun k) true) 0
  rw [SpecialCells.hWord_two_true]
  have hlen : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
  rw [hlen, List.replicate_succ, List.replicate_succ]
  simpa [strPart, SiteLowLeft.lowLeft_evenTile] using initial_double_q _ t ht0 ht2

/-- The terminal pair continues to lie on opposite horizontal strands after turning both parents. -/
theorem stacked_turned_terminal (k : ℕ) (t : ℤ) (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    StackedFormD.StackedAt (swapW (threeRun k)) (swapW (threeRun k))
      (turnSite (fracEven (threeRun k)) (1 - den k, den k + t))
      (turnSite (fracOdd (threeRun k)) (2 * den k, 1 + t)) := by
  have hp : turnSite (fracEven (threeRun k)) (1 - den k, den k + t) = (2 - t, 0) := by
    rw [even_fraction]
    ext <;> simp [turnSite, tF, tV, mulI]
    all_goals ring
  have hq : turnSite (fracOdd (threeRun k)) (2 * den k, 1 + t) =
      halfTurn (evenTile (swapW (threeRun k))) (t, 0) := by
    rw [halfTurn_even, odd_fraction, rotated_odd_fraction]
    ext <;> simp [turnSite, tF, tV, mulI, MixedCompatGeneral.XE, texV1Even, texV2,
      rotated_odd_fraction]
    all_goals ring
  rw [hp, hq]
  left
  refine ⟨initial_odd k (2 - t) (by omega) (by omega), ?_⟩
  change halfTurn (evenTile (swapW (threeRun k))) (t, 0) ∈
    (strPart (evenTile (swapW (threeRun k))) (hWordOf (swapW (threeRun k)) true)
      (vWordOf (swapW (threeRun k)) true) 0).map (halfTurn (evenTile (swapW (threeRun k))))
  exact List.mem_map.mpr ⟨(t, 0), initial_even k t ht0 ht2, rfl⟩


/-- All three turned terminal sites lie on the same opposite horizontal strands. -/
theorem turned_terminal_fixed (k : ℕ) : ∀ t : ℤ, 0 ≤ t → t ≤ 2 →
    turnSite (fracEven (threeRun k)) (1 - den k, den k + t) ∈ oddStr (swapW (threeRun k)) 0 ∧
    turnSite (fracOdd (threeRun k)) (2 * den k, 1 + t) ∈ evenStr (swapW (threeRun k)) 2 := by
  intro t ht0 ht2
  have hp : turnSite (fracEven (threeRun k)) (1 - den k, den k + t) = (2 - t, 0) := by
    rw [even_fraction]
    ext <;> simp [turnSite, tF, tV, mulI]
    all_goals ring
  have hq : turnSite (fracOdd (threeRun k)) (2 * den k, 1 + t) =
      halfTurn (evenTile (swapW (threeRun k))) (t, 0) := by
    rw [halfTurn_even, odd_fraction, rotated_odd_fraction]
    ext <;> simp [turnSite, tF, tV, mulI, MixedCompatGeneral.XE, texV1Even, texV2,
      rotated_odd_fraction]
    all_goals ring
  rw [hp, hq]
  refine ⟨initial_odd k (2 - t) (by omega) (by omega), ?_⟩
  change halfTurn (evenTile (swapW (threeRun k))) (t, 0) ∈
    (strPart (evenTile (swapW (threeRun k))) (hWordOf (swapW (threeRun k)) true)
      (vWordOf (swapW (threeRun k)) true) 0).map (halfTurn (evenTile (swapW (threeRun k))))
  exact List.mem_map.mpr ⟨(t, 0), initial_even k t ht0 ht2, rfl⟩

/-- Half-turning both parents sends the terminal pair to the fixed opposite pair `(2,0)`. -/
theorem halfTurn_turned_terminal_fixed (k : ℕ) : ∀ t : ℤ, 0 ≤ t → t ≤ 2 →
    halfTurn (oddTile (swapW (threeRun k)))
        (turnSite (fracEven (threeRun k)) (1 - den k, den k + t)) ∈
      oddStr (swapW (threeRun k)) 2 ∧
    halfTurn (evenTile (swapW (threeRun k)))
        (turnSite (fracOdd (threeRun k)) (2 * den k, 1 + t)) ∈
      evenStr (swapW (threeRun k)) 0 := by
  intro t ht0 ht2
  obtain ⟨hp, hq⟩ := turned_terminal_fixed k t ht0 ht2
  constructor
  · change halfTurn (oddTile (swapW (threeRun k))) _ ∈
      (strPart (oddTile (swapW (threeRun k))) (hWordOf (swapW (threeRun k)) false)
        (vWordOf (swapW (threeRun k)) false) 0).map
          (halfTurn (oddTile (swapW (threeRun k))))
    exact List.mem_map.mpr ⟨_, hp, rfl⟩
  · change turnSite (fracOdd (threeRun k)) (2 * den k, 1 + t) ∈
      (strPart (evenTile (swapW (threeRun k))) (hWordOf (swapW (threeRun k)) true)
        (vWordOf (swapW (threeRun k)) true) 0).map
          (halfTurn (evenTile (swapW (threeRun k)))) at hq
    obtain ⟨z, hz, heq⟩ := List.mem_map.mp hq
    rw [← heq]
    have hinv : halfTurn (evenTile (swapW (threeRun k)))
        (halfTurn (evenTile (swapW (threeRun k))) z) = z := by
      ext <;> simp [halfTurn]
    rw [hinv]
    exact hz

end FLatticePaper.Tiles.StackedTerminalRotation
