import FLatticePaper.Tiles.ThreeOneOddGeometry
import FLatticePaper.Tiles.ThreeTwoOddGeometry

/-! # Fixed horizontal grade strips at the odd three-run exits -/

namespace FLatticePaper.Tiles.ThreeOddHorizontalSides

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings MixedCompatEdges MixedCompatGeneral

namespace First

open ThreeOneHorizontal

private theorem denominator_ge (k : ℕ) : 4 ≤ denominator k := by
  dsimp [denominator]
  omega

private theorem odd_fraction (k : ℕ) : fracOdd (run k) = ⟨1, denominator k⟩ :=
  BaseTileProps.cur_odd_three (k + 1)

private theorem even_fraction (k : ℕ) : fracEven (run k) = ⟨1, denominator k + 1⟩ := by
  dsimp [fracEven, run, denominator]
  rw [BaseTileProps.cur_even_three]
  congr 1

private theorem odd_tile (k : ℕ) : oddTile (run k) = ladderF (denominator k) :=
  SiteBase.oddTile_rep_three (k + 1) (by omega)

private theorem even_tile (k : ℕ) : evenTile (run k) = stairF (denominator k + 1) := by
  dsimp [run, denominator]
  rw [SiteBase.evenTile_rep_three]
  congr 1

private theorem horizontal_of_grades (k : ℕ) (z b : Site)
    (hp : z ∈ oddTile (run k)) (hq : z - b ∈ evenTile (run k))
    (hpg : 0 ≤ tCo (fracOdd (run k)) (D (XO (run k)) (texV2 (fracOdd (run k))) - z))
    (hqg : 0 ≤ tCo (fracEven (run k)) (z - b)) :
    OS (run k) .hMinus z ∧ ES (run k) .hPlus (z - b) := by
  have hpSide : OS (run k) .hMinus z := by
    change oddStrip (run k) (D (XO (run k)) (texV2 (fracOdd (run k))) - z)
    refine ⟨half_odd (run k) z hp, ?_⟩
    have hnum : (fracOdd (run k)).num = 1 := by rw [odd_fraction]
    rw [hnum]
    omega
  have hqSide : ES (run k) .hPlus (z - b) := by
    change evenStrip (run k) (z - b)
    refine ⟨hq, ?_⟩
    have hnum : (fracEven (run k)).num = 1 := by rw [even_fraction]
    rw [hnum]
    omega
  exact ⟨hpSide, hqSide⟩

/-- The actual horizontal contact occupies fixed opposite grade strips. -/
theorem horizontal_left_sides (k : ℕ) (z : Site)
    (hp : z ∈ oddTile (run k))
    (hq : z - (1 - denominator k, denominator k + 1) ∈ evenTile (run k)) :
    OS (run k) .hMinus z ∧ ES (run k) .hPlus (z - (1 - denominator k, denominator k + 1)) := by
  have hp' : z ∈ ladderF (denominator k) := by simpa only [odd_tile] using hp
  have hq' : z - (1 - denominator k, denominator k + 1) ∈ stairF (denominator k + 1) := by
    simpa only [even_tile] using hq
  have hc : z.2 = denominator k + 1 ∧ 2 - denominator k ≤ z.1 ∧ z.1 ≤ 2 := by
    obtain ⟨x, y⟩ := z
    simpa only [Prod.mk_sub_mk, Prod.fst, Prod.snd] using
      (ThreeExitCoordinates.odd_one_horizontal_left (denominator k) (denominator_ge k) x y).mp ⟨hp', hq'⟩
  apply horizontal_of_grades k z (1 - denominator k, denominator k + 1) hp hq
  · simp only [D, XO, odd_fraction, texV1Odd, texV2, tCo, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub]
    rw [hc.1]
    nlinarith [hc.2.2]
  · simp only [even_fraction, tCo, Prod.fst_sub, Prod.snd_sub]
    rw [hc.1]
    nlinarith [hc.2.1]

/-- The actual horizontal contact occupies fixed opposite grade strips. -/
theorem horizontal_right_sides (k : ℕ) (z : Site)
    (hp : z ∈ oddTile (run k))
    (hq : z - (2, denominator k + 2) ∈ evenTile (run k)) :
    OS (run k) .hMinus z ∧ ES (run k) .hPlus (z - (2, denominator k + 2)) := by
  have hp' : z ∈ ladderF (denominator k) := by simpa only [odd_tile] using hp
  have hq' : z - (2, denominator k + 2) ∈ stairF (denominator k + 1) := by
    simpa only [even_tile] using hq
  have hc : z.2 = denominator k + 2 ∧ 3 ≤ z.1 ∧ z.1 ≤ denominator k + 2 := by
    obtain ⟨x, y⟩ := z
    simpa only [Prod.mk_sub_mk, Prod.fst, Prod.snd] using
      (ThreeExitCoordinates.odd_one_horizontal_right (denominator k) (denominator_ge k) x y).mp ⟨hp', hq'⟩
  apply horizontal_of_grades k z (2, denominator k + 2) hp hq
  · simp only [D, XO, odd_fraction, texV1Odd, texV2, tCo, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub]
    rw [hc.1]
    nlinarith [hc.2.2]
  · simp only [even_fraction, tCo, Prod.fst_sub, Prod.snd_sub]
    rw [hc.1]
    nlinarith [hc.2.1]

end First

namespace Second

open ThreeTwoEven

private theorem den_ge (k : ℕ) : 4 ≤ den k := by dsimp [den, halfDen]; omega

private theorem odd_fraction (k : ℕ) : fracOdd (oddRun k) = ⟨1, den k⟩ := by
  dsimp [fracOdd, oddRun, den, halfDen]
  rw [BaseTileProps.cur_odd_three]
  congr 1

private theorem even_fraction (k : ℕ) : fracEven (evenRun k) = ⟨1, den k - 1⟩ := by
  dsimp [fracEven, evenRun, den, halfDen]
  rw [BaseTileProps.cur_even_three]
  congr 1
  ring

private theorem odd_tile (k : ℕ) : oddTile (oddRun k) = ladderF (den k) := by
  rw [oddRun, SiteBase.oddTile_rep_three (k + 1) (by omega)]
  congr 1

private theorem even_tile (k : ℕ) : evenTile (evenRun k) = stairF (den k - 1) := by
  rw [evenRun, SiteBase.evenTile_rep_three]
  congr 1
  simp [den, halfDen]
  ring

private theorem horizontal_of_grades (k : ℕ) (x y : Site)
    (hp : x ∈ oddTile (oddRun k)) (hq : y ∈ evenTile (evenRun k))
    (hpg : 0 ≤ tCo (fracOdd (oddRun k)) (D (XO (oddRun k)) (texV2 (fracOdd (oddRun k))) - x))
    (hqg : 0 ≤ tCo (fracEven (evenRun k)) y) :
    OS (oddRun k) .hMinus x ∧ ES (evenRun k) .hPlus y := by
  have hpSide : OS (oddRun k) .hMinus x := by
    change oddStrip (oddRun k) (D (XO (oddRun k)) (texV2 (fracOdd (oddRun k))) - x)
    refine ⟨half_odd (oddRun k) x hp, ?_⟩
    have hnum : (fracOdd (oddRun k)).num = 1 := by rw [odd_fraction]
    rw [hnum]
    omega
  have hqSide : ES (evenRun k) .hPlus y := by
    change evenStrip (evenRun k) y
    refine ⟨hq, ?_⟩
    have hnum : (fracEven (evenRun k)).num = 1 := by rw [even_fraction]
    rw [hnum]
    omega
  exact ⟨hpSide, hqSide⟩

/-- The actual horizontal contact occupies fixed opposite grade strips. -/
theorem horizontal_left_sides (k : ℕ) (z : Site)
    (hp : z - (2 * den k - 2, 2) ∈ oddTile (oddRun k))
    (hq : z - (den k + 1, den k + 3) ∈ evenTile (evenRun k)) :
    OS (oddRun k) .hMinus (z - (2 * den k - 2, 2)) ∧
      ES (evenRun k) .hPlus (z - (den k + 1, den k + 3)) := by
  have hp' : z - (2 * den k - 2, 2) ∈ ladderF (den k) := by simpa only [odd_tile] using hp
  have hq' : z - (den k + 1, den k + 3) ∈ stairF (den k - 1) := by simpa only [even_tile] using hq
  have hc : z.2 = den k + 3 ∧ den k + 1 ≤ z.1 ∧ z.1 ≤ 2 * den k := by
    obtain ⟨x, y⟩ := z
    simpa only [Prod.mk_sub_mk, Prod.fst, Prod.snd] using
      (ThreeExitCoordinates.odd_two_horizontal_left (den k) (den_ge k) x y).mp ⟨hp', hq'⟩
  apply horizontal_of_grades k _ _ hp hq
  · simp only [D, XO, odd_fraction, texV1Odd, texV2, tCo, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub]
    rw [hc.1]
    nlinarith [hc.2.2]
  · simp only [even_fraction, tCo, Prod.fst_sub, Prod.snd_sub]
    rw [hc.1]
    nlinarith [hc.2.1]

/-- The actual horizontal contact occupies fixed opposite grade strips. -/
theorem horizontal_right_sides (k : ℕ) (z : Site)
    (hp : z - (2 * den k - 2, 2) ∈ oddTile (oddRun k))
    (hq : z - (2 * den k, den k + 4) ∈ evenTile (evenRun k)) :
    OS (oddRun k) .hMinus (z - (2 * den k - 2, 2)) ∧
      ES (evenRun k) .hPlus (z - (2 * den k, den k + 4)) := by
  have hp' : z - (2 * den k - 2, 2) ∈ ladderF (den k) := by simpa only [odd_tile] using hp
  have hq' : z - (2 * den k, den k + 4) ∈ stairF (den k - 1) := by simpa only [even_tile] using hq
  have hc : z.2 = den k + 4 ∧ 2 * den k + 1 ≤ z.1 ∧ z.1 ≤ 3 * den k - 1 := by
    obtain ⟨x, y⟩ := z
    simpa only [Prod.mk_sub_mk, Prod.fst, Prod.snd] using
      (ThreeExitCoordinates.odd_two_horizontal_right (den k) (den_ge k) x y).mp ⟨hp', hq'⟩
  apply horizontal_of_grades k _ _ hp hq
  · simp only [D, XO, odd_fraction, texV1Odd, texV2, tCo, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub]
    rw [hc.1]
    nlinarith [hc.2.2]
  · simp only [even_fraction, tCo, Prod.fst_sub, Prod.snd_sub]
    rw [hc.1]
    nlinarith [hc.2.1]

end Second

end FLatticePaper.Tiles.ThreeOddHorizontalSides
