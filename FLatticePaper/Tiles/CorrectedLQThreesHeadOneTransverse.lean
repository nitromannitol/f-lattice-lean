import FLatticePaper.Tiles.CorrectedLQThreesHeadBounds

/-! # Transverse bounds for the first exit from a base word of threes

The two parity bounds include the last elongated head. The exceptional top
vertex is treated separately from the remainder of the shifted ladder.
-/

namespace FLatticePaper.Tiles.CorrectedLQThreesHeadOneTransverse

open FLatticePaper.Farey FLatticePaper.Tiles
open Standard CorrectedLQThreesHeadBounds

/-- Transverse determinant bounds for the first exit, including the last head. -/
theorem exit_one (d n j a b : ℤ) (hd : 4 ≤ d) (hn : 1 ≤ n)
    (hj : 1 ≤ j) (hj' : j ≤ 2 * n)
    (hz : (a, b) ∈ shift (PaperAltBase.ladderAltF d) (1, 1)) :
    let u := d + 1 + 2 * d * n
    let v := 1 + 2 * n
    let f := 2 * d ^ 2 + 4 * d - 2
    let c := d ^ 2 + 3 * d + n * f
    let m := (2 * n + 1) * c + u + v
    let t := (d - 1) * (a + b) + 2 * a
    let l := m + (2 * n + 1) * (t - f) + (a + b) - 2 * d - 2 + 2 * j
    0 ≤ l ∧ ((a + b) % 2 = 0 → l ≤ m + 2 * v) ∧
      ((a + b) % 2 = 1 → 3 * v - u ≤ l ∧ l ≤ m + u - v) := by
  dsimp only
  let u := d + 1 + 2 * d * n
  let v := 1 + 2 * n
  let f := 2 * d ^ 2 + 4 * d - 2
  let c := d ^ 2 + 3 * d + n * f
  let m := (2 * n + 1) * c + u + v
  let t := (d - 1) * (a + b) + 2 * a
  let l := m + (2 * n + 1) * (t - f) + (a + b) - 2 * d - 2 + 2 * j
  change 0 ≤ l ∧ ((a + b) % 2 = 0 → l ≤ m + 2 * v) ∧
    ((a + b) % 2 = 1 → 3 * v - u ≤ l ∧ l ≤ m + u - v)
  obtain ⟨_, _, _, _, hs, _, hsum, _⟩ := ladder_bounds d a b hd hz
  have ht : 3 - d ≤ t := by
    simpa only [t] using ladder_cross_lower d a b hd hz
  have hf : 0 ≤ f := by dsimp only [f]; nlinarith [sq_nonneg d]
  have hnf : 0 ≤ (n - 1) * f := mul_nonneg (by omega) hf
  have hc : 0 ≤ c + t - f := by
    dsimp only [c]
    nlinarith [sq_nonneg d]
  have hmul : 0 ≤ (2 * n + 1) * (c + t - f) := mul_nonneg (by omega) hc
  have hnprod : 0 ≤ (n - 1) * (d + 1) := mul_nonneg (by omega) (by omega)
  have hres : 0 ≤ u + v + (a + b) - 2 * d - 2 + 2 * j := by
    dsimp only [u, v]
    nlinarith
  have hl : 0 ≤ l := by
    dsimp only [l, m]
    nlinarith
  have hratio : 3 * v ≤ u := by
    dsimp only [u, v]
    nlinarith [mul_nonneg (show 0 ≤ d - 4 by omega) (show 0 ≤ 2 * n + 1 by omega)]
  refine ⟨hl, ?_, ?_⟩
  · intro he
    by_cases htop : (a, b) = (d + 1, d + 3)
    · simp only [Prod.mk.injEq] at htop
      obtain ⟨rfl, rfl⟩ := htop
      dsimp only [l, m, t, f, v]
      nlinarith
    · have hs' : a + b ≤ 2 * d + 2 := by have := hsum htop; omega
      have ht' : t ≤ f - 2 := by
        have h := ladder_cross_upper_even d a b hd hz htop he
        dsimp only [t, f]
        nlinarith
      have hp : 0 ≤ (2 * n + 1) * (f - 2 - t) :=
        mul_nonneg (by omega) (by omega)
      dsimp only [l]
      dsimp only [v]
      nlinarith
  · intro ho
    have htop : (a, b) ≠ (d + 1, d + 3) := by
      simp only [ne_eq, Prod.mk.injEq]
      rintro ⟨rfl, rfl⟩
      omega
    have hs' := hsum htop
    have ht' : t ≤ f + d - 3 := by
      have h := ladder_cross_upper d a b hd hz htop
      dsimp only [t, f]
      nlinarith
    have hp : 0 ≤ (2 * n + 1) * (f + d - 3 - t) :=
      mul_nonneg (by omega) (by omega)
    constructor
    · omega
    · dsimp only [l, u, v]
      nlinarith

end FLatticePaper.Tiles.CorrectedLQThreesHeadOneTransverse
