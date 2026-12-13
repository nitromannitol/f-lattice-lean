import FLatticePaper.Tiles.PairedGradeStrips
import FLatticePaper.Tiles.ThreeTwoEven
import FLatticePaper.Tiles.ThreeExitCoordinates

/-! # Odd-child horizontal mixed contacts at a three-run exit by two -/

namespace FLatticePaper.Tiles.ThreeTwoOddGeometry

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings MixedCompatEdges MixedCompatGeneral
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
    PairedGradeStrips.Paired (oddRun k) (evenRun k) x y := by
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
  exact ⟨.hMinus, hpSide, hqSide⟩

/-- The upper-left row is on the actual opposite horizontal parent strands. -/
theorem horizontal_left_paired (k : ℕ) (z : Site)
    (hp : z - (2 * den k - 2, 2) ∈ oddTile (oddRun k))
    (hq : z - (den k + 1, den k + 3) ∈ evenTile (evenRun k)) :
    PairedGradeStrips.Paired (oddRun k) (evenRun k)
      (z - (2 * den k - 2, 2)) (z - (den k + 1, den k + 3)) := by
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


/-- The left contact lies on the original paired strands. -/
theorem horizontal_left (k : ℕ) (z : Site)
    (hp : z - (2 * den k - 2, 2) ∈ oddTile (oddRun k))
    (hq : z - (den k + 1, den k + 3) ∈ evenTile (evenRun k)) :
    StackedFormD.StackedAt (oddRun k) (evenRun k)
      (z - (2 * den k - 2, 2)) (z - (den k + 1, den k + 3)) :=
  PairedGradeStrips.stacked_of_paired (horizontal_left_paired k z hp hq)

/-- The upper-right row is on the actual opposite horizontal parent strands. -/
theorem horizontal_right_paired (k : ℕ) (z : Site)
    (hp : z - (2 * den k - 2, 2) ∈ oddTile (oddRun k))
    (hq : z - (2 * den k, den k + 4) ∈ evenTile (evenRun k)) :
    PairedGradeStrips.Paired (oddRun k) (evenRun k)
      (z - (2 * den k - 2, 2)) (z - (2 * den k, den k + 4)) := by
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


/-- The right contact lies on the original paired strands. -/
theorem horizontal_right (k : ℕ) (z : Site)
    (hp : z - (2 * den k - 2, 2) ∈ oddTile (oddRun k))
    (hq : z - (2 * den k, den k + 4) ∈ evenTile (evenRun k)) :
    StackedFormD.StackedAt (oddRun k) (evenRun k)
      (z - (2 * den k - 2, 2)) (z - (2 * den k, den k + 4)) :=
  PairedGradeStrips.stacked_of_paired (horizontal_right_paired k z hp hq)

/-- The origin even copy misses the first odd copy. -/
theorem first_empty (k : ℕ) (z : Site)
    (hp : z - (2 * den k - 2, 2) ∈ oddTile (oddRun k)) :
    z ∉ evenTile (evenRun k) := by
  have hp' : z - (2 * den k - 2, 2) ∈ ladderF (den k) := by simpa only [odd_tile] using hp
  obtain ⟨x, y⟩ := z
  simpa only [even_tile, Prod.mk_sub_mk] using
    ThreeExitCoordinates.odd_two_left_empty (den k) (den_ge k) x y hp'

end FLatticePaper.Tiles.ThreeTwoOddGeometry
