import FLatticePaper.Tiles.ThreeOneVerticalGeometry

/-! # Positive vertical grade strips at the first three-run exit -/

namespace FLatticePaper.Tiles.ThreeOneVerticalSides

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteInduction SiteStrings JointRot
open MixedOverlapStrings MixedCompatEdges MixedCompatGeneral
open ThreeOneVerticalGeometry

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

/-- The origin odd copy and first even copy lie in opposite vertical grade strips. -/
theorem positive_vertical_sides (k : ℕ) (z : Site)
    (hp : z ∈ oddTile (List.replicate (k + 1) Digit.three))
    (hq : z - (4 * ((k : ℤ) + 2), 2) ∈ evenTile (List.replicate (k + 1) Digit.three)) :
    OS (List.replicate (k + 1) Digit.three) .vPlus z ∧
      ES (List.replicate (k + 1) Digit.three) .vMinus
        (z - (4 * ((k : ℤ) + 2), 2)) := by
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
  exact ⟨hpSide, hqSide⟩

end FLatticePaper.Tiles.ThreeOneVerticalSides
