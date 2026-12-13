import FLatticePaper.Tiles.CorrectedLQThreesHeadHorizontal
import FLatticePaper.Tiles.CorrectedLQThreesHeadOneTransverse
import FLatticePaper.Tiles.CorrectedLQThreesHeadTwoTransverse

/-! # Scalar containment of short heads over a base word of threes

For either exit, the horizontal and transverse determinants satisfy the four
parity-dependent band inequalities throughout the short range of head indices.
-/

namespace FLatticePaper.Tiles.CorrectedLQThreesHeadShortScalar

open FLatticePaper.Farey FLatticePaper.Tiles
open Standard CorrectedLQThreesHeadBounds

/-- The four scalar band tests for every short head after the first exit. -/
theorem exit_one (d n j a b : ℤ) (hd : 4 ≤ d) (hn : 1 ≤ n)
    (hj : 1 ≤ j) (hj' : j ≤ 2 * n - 1)
    (hz : (a, b) ∈ shift (PaperAltBase.ladderAltF d) (1, 1)) :
    let u := d + 1 + 2 * d * n
    let v := 1 + 2 * n
    let f := 2 * d ^ 2 + 4 * d - 2
    let c := d ^ 2 + 3 * d + n * f
    let m := (2 * n + 1) * c + u + v
    let t := (d - 1) * (a + b) + 2 * a
    let q := u * (b - 2) - v * (a - 2 * d) + j * c
    let l := m + (2 * n + 1) * (t - f) + (a + b) - 2 * d - 2 + 2 * j
    ((a + b) % 2 = 0 → v - u ≤ q ∧ q ≤ m - 2 * v ∧ 0 ≤ l ∧ l ≤ m + 2 * v) ∧
      ((a + b) % 2 = 1 → -u ≤ q ∧ q ≤ m - v ∧ 3 * v - u ≤ l ∧ l ≤ m + u - v) := by
  dsimp only
  let u := d + 1 + 2 * d * n
  let v := 1 + 2 * n
  let f := 2 * d ^ 2 + 4 * d - 2
  let c := d ^ 2 + 3 * d + n * f
  let m := (2 * n + 1) * c + u + v
  let t := (d - 1) * (a + b) + 2 * a
  let q := u * (b - 2) - v * (a - 2 * d) + j * c
  let l := m + (2 * n + 1) * (t - f) + (a + b) - 2 * d - 2 + 2 * j
  change ((a + b) % 2 = 0 → v - u ≤ q ∧ q ≤ m - 2 * v ∧ 0 ≤ l ∧ l ≤ m + 2 * v) ∧
    ((a + b) % 2 = 1 → -u ≤ q ∧ q ≤ m - v ∧ 3 * v - u ≤ l ∧ l ≤ m + u - v)
  have hv : 1 ≤ v := by dsimp only [v]; omega
  have hu : 3 * v ≤ u := by
    dsimp only [u, v]
    nlinarith [mul_nonneg (show 0 ≤ d - 4 by omega) (show 0 ≤ 2 * n + 1 by omega)]
  have hc : (d + 1) * u + (d - 1) * v = c := by
    dsimp only [u, v, c, f]
    ring
  obtain ⟨ha, ha', hb, hb', _, _, _, _⟩ := ladder_bounds d a b hd hz
  have hq := CorrectedLQThreesHeadHorizontal.exit_one_short d n j u v a b hd hj hj' hv hu ha ha' hb hb'
  dsimp only at hq
  rw [hc] at hq
  change 0 ≤ q ∧ q ≤ m - 2 * v at hq
  have hl := CorrectedLQThreesHeadOneTransverse.exit_one d n j a b hd hn hj (by omega) hz
  change 0 ≤ l ∧ ((a + b) % 2 = 0 → l ≤ m + 2 * v) ∧
    ((a + b) % 2 = 1 → 3 * v - u ≤ l ∧ l ≤ m + u - v) at hl
  constructor
  · intro he
    exact ⟨by omega, hq.2, hl.1, hl.2.1 he⟩
  · intro ho
    obtain ⟨hl₁, hl₂⟩ := hl.2.2 ho
    exact ⟨by omega, by omega, hl₁, hl₂⟩

/-- The four scalar band tests for every short head after the second exit. -/
theorem exit_two (d n j a b : ℤ) (hd : 4 ≤ d) (hn : 1 ≤ n)
    (hj : 1 ≤ j) (hj' : j ≤ 2 * n - 1)
    (hz : (a, b) ∈ shift (PaperAltBase.ladderAltF d) (1, 1)) :
    let u := d - 1 + 2 * d * n
    let v := 1 + 2 * n
    let f := 2 * d ^ 2 + 4 * d - 2
    let c := d ^ 2 + d - 2 + n * f
    let m := (2 * n + 1) * c - u - v
    let t := (d - 1) * (a + b) + 2 * a
    let q := u * (b - 1) - v * (a + 1) + j * c
    let l := (2 * n + 1) * (t + 2) - (a + b) - 2 * j
    ((a + b) % 2 = 0 → v - u ≤ q ∧ q ≤ m - 2 * v ∧ 0 ≤ l ∧ l ≤ m + 2 * v) ∧
      ((a + b) % 2 = 1 → -u ≤ q ∧ q ≤ m - v ∧ 3 * v - u ≤ l ∧ l ≤ m + u - v) := by
  dsimp only
  let u := d - 1 + 2 * d * n
  let v := 1 + 2 * n
  let f := 2 * d ^ 2 + 4 * d - 2
  let c := d ^ 2 + d - 2 + n * f
  let m := (2 * n + 1) * c - u - v
  let t := (d - 1) * (a + b) + 2 * a
  let q := u * (b - 1) - v * (a + 1) + j * c
  let l := (2 * n + 1) * (t + 2) - (a + b) - 2 * j
  change ((a + b) % 2 = 0 → v - u ≤ q ∧ q ≤ m - 2 * v ∧ 0 ≤ l ∧ l ≤ m + 2 * v) ∧
    ((a + b) % 2 = 1 → -u ≤ q ∧ q ≤ m - v ∧ 3 * v - u ≤ l ∧ l ≤ m + u - v)
  have hv : 1 ≤ v := by dsimp only [v]; omega
  have hu : 3 * v ≤ u := by
    dsimp only [u, v]
    nlinarith [mul_nonneg (show 0 ≤ d - 4 by omega) (show 0 ≤ 2 * n + 1 by omega)]
  have hc : (d + 1) * u + (d - 1) * v = c := by
    dsimp only [u, v, c, f]
    ring
  obtain ⟨ha, ha', hb, hb', _, _, _, _⟩ := ladder_bounds d a b hd hz
  have hq := CorrectedLQThreesHeadHorizontal.exit_two_short d n j u v a b hd hj hj' hv hu ha ha' hb hb'
  dsimp only at hq
  rw [hc] at hq
  change 0 ≤ q ∧ q ≤ m - 2 * v at hq
  have hl := CorrectedLQThreesHeadTwoTransverse.exit_two d n j a b hd hn hj (by omega) hz
  change l ≤ m ∧ ((a + b) % 2 = 0 → 0 ≤ l) ∧
    ((a + b) % 2 = 1 → 3 * v - u ≤ l) at hl
  constructor
  · intro he
    exact ⟨by omega, hq.2, hl.2.1 he, by omega⟩
  · intro ho
    exact ⟨by omega, by omega, hl.2.2 ho, by omega⟩

end FLatticePaper.Tiles.CorrectedLQThreesHeadShortScalar
