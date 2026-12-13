import FLatticePaper.Tiles.MixedVerticalStrands
import FLatticePaper.Tiles.BaseTileProps
import FLatticePaper.Tiles.StackedFormD
import FLatticePaper.Tiles.StandardTiles

/-! # Vertical mixed contact at the first exit from a run of threes -/

namespace FLatticePaper.Tiles.ThreeOneVerticalGeometry

open FLatticePaper.Farey
open Standard (ladderF stairF shift mem_shift mem_ladderF mem_stairF)

set_option maxHeartbeats 400000 in
/-- The positive vertical contact of the origin ladder and the first even copy. -/
theorem contact (d : ℤ) (hd : 4 ≤ d) (z : Site) :
    z ∈ ladderF d ∧ z ∈ shift (stairF (d + 1)) (2 * d, 2) ↔
      z = (2 * d, 2) ∨ (d + 1 ≤ z.1 ∧ z.1 ≤ 2 * d ∧ z.1 + z.2 = 2 * d + 3) ∨
      z = (d + 2, d + 2) := by
  obtain ⟨x, y⟩ := z
  have hp : 2 ≤ d := by omega
  have hq : 2 ≤ d + 1 := by omega
  simp only [mem_shift, Prod.mk_sub_mk, mem_ladderF hp, mem_stairF hq, Prod.mk.injEq]
  omega

/-- The origin ladder and the second even copy have disjoint site sets. -/
theorem opposite_empty (d : ℤ) (hd : 4 ≤ d) (z : Site) (hz : z ∈ ladderF d) :
    z ∉ shift (stairF (d + 1)) (2 - 2 * d, 2 * d + 2) := by
  obtain ⟨x, y⟩ := z
  have hp : 2 ≤ d := by omega
  have hq : 2 ≤ d + 1 := by omega
  simp only [mem_shift, Prod.mk_sub_mk, mem_ladderF hp, mem_stairF hq] at hz ⊢
  omega

/-- The two forward grades after turning the facing vertical strands. -/
theorem turned_grades (j : ℤ) (hj : 2 ≤ j) (z : Site)
    (hz : z ∈ ladderF (2 * j) ∧ z ∈ shift (stairF (2 * j + 1)) (4 * j, 2)) :
    0 ≤ (2 * j - 1) * (z.2 - 1) - (2 * j + 1) * (4 * j - z.1) ∧
    0 ≤ j * (2 * j + 4 - z.2) - (j + 1) * (z.1 - 2 * j - 1) := by
  have hz' : z ∈ ladderF (2 * j) ∧ z ∈ shift (stairF (2 * j + 1)) (2 * (2 * j), 2) := by
    have hshift : ((2 * (2 * j), 2) : Site) = (4 * j, 2) := by
      apply Prod.ext <;> simp; ring
    rwa [hshift]
  rcases (contact (2 * j) (by omega) z).mp hz' with h | h | h
  · rw [h]
    constructor <;> nlinarith
  · obtain ⟨x, y⟩ := z
    have hy : y = 4 * j + 3 - x := by omega
    rw [hy]
    constructor <;> nlinarith [h.1, h.2.1]
  · rw [h]
    constructor <;> nlinarith

end FLatticePaper.Tiles.ThreeOneVerticalGeometry

namespace FLatticePaper.Tiles.ThreeOneVerticalGeometry

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteInduction SiteStrings JointRot
open MixedOverlapStrings MixedCompatEdges MixedCompatGeneral

private abbrev threeRun (k : ℕ) : Word := List.replicate (k + 1) Digit.three
private abbrev runDegree (k : ℕ) : ℤ := (k : ℤ) + 2

private theorem odd_fraction (k : ℕ) :
    fracOdd (threeRun k) = ⟨1, 2 * runDegree k⟩ := by
  change (parentsAt (List.replicate (k + 1) Digit.three)).current .odd = _
  rw [BaseTileProps.cur_odd_three]
  simp only [runDegree, Nat.cast_add, Nat.cast_one]
  congr 1

private theorem even_fraction (k : ℕ) :
    fracEven (threeRun k) = ⟨1, 2 * runDegree k + 1⟩ := by
  change (parentsAt (List.replicate (k + 1) Digit.three)).current .even = _
  rw [BaseTileProps.cur_even_three]
  simp only [runDegree, Nat.cast_add, Nat.cast_one]
  congr 1

private theorem odd_tile (k : ℕ) : oddTile (threeRun k) = ladderF (2 * runDegree k) := by
  unfold threeRun oddTile
  rw [childTiles_three (by omega : 1 ≤ k + 1)]
  simp only [runDegree, Nat.cast_add, Nat.cast_one]
  congr 1

private theorem even_tile (k : ℕ) : evenTile (threeRun k) = stairF (2 * runDegree k + 1) := by
  unfold threeRun evenTile
  rw [childTiles_three (by omega : 1 ≤ k + 1)]
  simp only [runDegree, Nat.cast_add, Nat.cast_one]
  congr 1

private theorem rotated_odd_fraction (k : ℕ) :
    fracEven (swapW (threeRun k)) = ⟨2 * runDegree k - 1, 2 * runDegree k + 1⟩ := by
  change (parentsAt (swapW (threeRun k))).current .even = _
  rw [SiteHullOdd.curE_swapW, Fraction.rotate_of_odd (SiteHullOdd.curO_odd (threeRun k))]
  change (⟨(fracOdd (threeRun k)).den - (fracOdd (threeRun k)).num,
    (fracOdd (threeRun k)).den + (fracOdd (threeRun k)).num⟩ : Fraction) = _
  rw [odd_fraction]

private theorem rotated_even_fraction (k : ℕ) :
    fracOdd (swapW (threeRun k)) = ⟨runDegree k, runDegree k + 1⟩ := by
  have hrot : (parentsAt (swapW (threeRun k))).current .odd = (curE (threeRun k)).rotate := by
    rw [parentsAt_swapW]
    exact ((parentsAt_valid (threeRun k)).rotate_current_even).symm
  change (parentsAt (swapW (threeRun k))).current .odd = _
  rw [hrot, Fraction.rotate_of_even (SiteHullEven.curE_even (threeRun k))]
  change (⟨((fracEven (threeRun k)).den - (fracEven (threeRun k)).num) / 2,
    ((fracEven (threeRun k)).den + (fracEven (threeRun k)).num) / 2⟩ : Fraction) = _
  rw [even_fraction]
  congr 1 <;> dsimp <;> omega

/-- The origin odd copy and the first even copy lie on the positive vertical paired strands. -/
theorem positive_vertical_strands (k : ℕ) (z : Site)
    (hp : z ∈ oddTile (List.replicate (k + 1) Digit.three))
    (hq : z - (4 * ((k : ℤ) + 2), 2) ∈ evenTile (List.replicate (k + 1) Digit.three)) :
    StackedFormD.StackedAt (List.replicate (k + 1) Digit.three)
      (List.replicate (k + 1) Digit.three) z (z - (4 * ((k : ℤ) + 2), 2)) := by
  let u := threeRun k
  let j := runDegree k
  let A : Site := (4 * j, 2)
  let y : Site := z - A
  have hj : 2 ≤ j := by dsimp [j, runDegree]; omega
  have hp' : z ∈ ladderF (2 * j) := by simpa only [u, j, odd_tile] using hp
  have hq' : z ∈ shift (stairF (2 * j + 1)) A := by
    apply mem_shift.mpr
    simpa only [u, j, A, even_tile] using hq
  have grades := turned_grades j hj z ⟨hp', hq'⟩
  have hcutP : cut (XO u) z = (z.2 - 1, 4 * j - z.1) := by
    have hf := odd_fraction k
    change fracOdd u = ⟨1, 2 * j⟩ at hf
    rw [show XO u = (4 * j, 2) by
      ext <;> simp [XO, texV1Odd, hf]; ring]
    ext <;> simp [cut, rotR]
  have hcutQ : cut (XE u) (D (XE u) (texV2 (fracEven u)) - y) =
      (2 * j + 4 - z.2, z.1 - 2 * j - 1) := by
    have hf := even_fraction k
    change fracEven u = ⟨1, 2 * j + 1⟩ at hf
    rw [hf]
    ext <;> simp [y, A, cut, D, XE, texV1Even, texV2, rotR, hf] <;> ring
  have hPgrade : -(fracEven (swapW u)).num < tCo (fracEven (swapW u)) (cut (XO u) z) := by
    have hf := rotated_odd_fraction k
    change fracEven (swapW u) = ⟨2 * j - 1, 2 * j + 1⟩ at hf
    rw [hf, hcutP]
    simp only [tCo]
    nlinarith [grades.1]
  have hQgrade : -(fracOdd (swapW u)).num <
      tCo (fracOdd (swapW u)) (cut (XE u) (D (XE u) (texV2 (fracEven u)) - y)) := by
    have hf := rotated_even_fraction k
    change fracOdd (swapW u) = ⟨j, j + 1⟩ at hf
    rw [hf, hcutQ]
    simp only [tCo]
    nlinarith [grades.2]
  have hpSide : OS u .vPlus z :=
    ⟨cut (XO u) z, ⟨turn_odd u z hp, hPgrade⟩, (cut_inv _ _).symm⟩
  have hy : y ∈ evenTile u := by simpa only [u, y, A] using hq
  have hhalf : D (XE u) (texV2 (fracEven u)) - y ∈ evenTile u := half_even u y hy
  have hqSide : ES u .vMinus y :=
    ⟨cut (XE u) (D (XE u) (texV2 (fracEven u)) - y),
      ⟨turn_even u _ hhalf, hQgrade⟩, (cut_inv _ _).symm⟩
  have hsP := MixedVerticalStrands.strand3_odd u z hpSide
  have hsQ := MixedVerticalStrands.strand1_even u y hqSide
  exact Or.inr (Or.inr (Or.inr ⟨hsP, hsQ⟩))

end FLatticePaper.Tiles.ThreeOneVerticalGeometry
