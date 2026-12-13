import FLatticePaper.Tiles.CorrectedLQThreesHeadBounds

/-! # The last head after an exit from a base word of threes

The last horizontal margin is positive except at the boundary sites that are
excluded by the adjacent copy. The two exits have different boundary sites.
-/

namespace FLatticePaper.Tiles.CorrectedLQThreesHeadLast

/-- At the first exit the last odd head has the required horizontal margin. -/
theorem exit_one_odd_margin (d u v a b : ℤ) (hd : 4 ≤ d) (hv : 0 ≤ v)
    (hu : d * v ≤ u) (ha : 2 - d ≤ a) (hb : b ≤ d + 3)
    (htop : d + 2 ≤ b → 1 ≤ a) :
    let c := (d + 1) * u + (d - 1) * v
    let h := u * (b - 2) - v * (a - 2 * d)
    v ≤ c + u + v - h := by
  dsimp only
  have hu' : 0 ≤ u := by nlinarith [mul_nonneg (show 0 ≤ d by omega) hv]
  by_cases hb' : b ≤ d + 2
  · have h := mul_nonneg hu' (show 0 ≤ d + 2 - b by omega)
    have h' := mul_nonneg hv (show 0 ≤ a + d - 2 by omega)
    nlinarith
  · have hb'' : b = d + 3 := by omega
    have ha' : 1 ≤ a := htop (by omega)
    have h := mul_nonneg hv (show 0 ≤ a - 1 by omega)
    rw [hb'']
    nlinarith

/-- At the first exit only the site `(1, d + 3)` can fail the even margin. -/
theorem exit_one_even_margin (d u v a b : ℤ) (hd : 4 ≤ d) (hv : 0 ≤ v)
    (hu : d * v ≤ u) (ha : 2 - d ≤ a) (hb : b ≤ d + 3)
    (htop : d + 2 ≤ b → 1 ≤ a) (hex : (a, b) ≠ (1, d + 3)) :
    let c := (d + 1) * u + (d - 1) * v
    let h := u * (b - 2) - v * (a - 2 * d)
    2 * v ≤ c + u + v - h := by
  dsimp only
  have hu' : 0 ≤ u := by nlinarith [mul_nonneg (show 0 ≤ d by omega) hv]
  by_cases hb' : b ≤ d + 2
  · have h := mul_nonneg hu' (show 0 ≤ d + 2 - b by omega)
    have h' := mul_nonneg hv (show 0 ≤ a + d - 2 by omega)
    nlinarith
  · have hb'' : b = d + 3 := by omega
    have ha' : 1 ≤ a := htop (by omega)
    have ha'' : 2 ≤ a := by
      have : a ≠ 1 := by
        intro h
        apply hex
        simp only [Prod.mk.injEq]
        exact ⟨h, hb''⟩
      omega
    have h := mul_nonneg hv (show 0 ≤ a - 2 by omega)
    rw [hb'']
    nlinarith

/-- At the second exit, sites below the upper two rows satisfy the odd margin. -/
theorem exit_two_odd_margin (d u v a b : ℤ) (hv : 0 ≤ v)
    (hu : 0 ≤ u) (ha : 2 - d ≤ a) (hb : b ≤ d + 1) :
    v ≤ u * (d + 1 - b) + v * (d - 1 + a) := by
  have h₁ := mul_nonneg hu (show 0 ≤ d + 1 - b by omega)
  have h₂ := mul_nonneg hv (show 0 ≤ d - 2 + a by omega)
  nlinarith

/-- At the second exit the same rows satisfy the even margin at even sites. -/
theorem exit_two_even_margin (d u v a b : ℤ) (hv : 0 ≤ v)
    (hu : v ≤ u) (ha : 2 - d ≤ a) (hb : b ≤ d + 1) (he : (a + b) % 2 = 0) :
    2 * v ≤ u * (d + 1 - b) + v * (d - 1 + a) := by
  have hu' : 0 ≤ u := by omega
  by_cases hb' : b ≤ d
  · have h₁ := mul_nonneg hu' (show 0 ≤ d - b by omega)
    have h₂ := mul_nonneg hv (show 0 ≤ d - 2 + a by omega)
    nlinarith
  · have hb'' : b = d + 1 := by omega
    have ha' : 3 - d ≤ a := by omega
    have h := mul_nonneg hv (show 0 ≤ d - 3 + a by omega)
    rw [hb'']
    nlinarith

/-- The exceptional first-exit site lies beyond the adjacent transverse face. -/
theorem exit_one_exception_excluded (d n : ℤ) (hd : 4 ≤ d) (hn : 1 ≤ n) :
    (2 * n + 1) * (-d ^ 2 - d) + (2 - d) + 4 * n - 2 < 0 := by
  have h : 0 ≤ (2 * n + 1) * (d ^ 2 + d - 2) :=
    mul_nonneg (by omega) (by nlinarith [sq_nonneg d])
  nlinarith

/-- The upper rows at the second exit lie beyond the adjacent transverse face. -/
theorem exit_two_upper_excluded (d n a b : ℤ) (hd : 4 ≤ d) (hn : 1 ≤ n)
    (ha : 1 ≤ a) (hb : d + 2 ≤ b) :
    let u := d - 1 + 2 * d * n
    let v := 1 + 2 * n
    let t := (d - 1) * (a + b) + 2 * a
    let l := (2 * n + 1) * (t + 2) - (a + b) - 4 * n
    2 * v ≤ u - v ∧ u - v < l + 2 := by
  dsimp only
  let u := d - 1 + 2 * d * n
  let v := 1 + 2 * n
  let t := (d - 1) * (a + b) + 2 * a
  let l := (2 * n + 1) * (t + 2) - (a + b) - 4 * n
  change 2 * v ≤ u - v ∧ u - v < l + 2
  have hratio : 3 * v ≤ u := by
    dsimp only [u, v]
    nlinarith [mul_nonneg (show 0 ≤ d - 4 by omega) (show 0 ≤ 2 * n + 1 by omega)]
  have hs : 1 ≤ a + b := by omega
  have hlin : 0 ≤ (u - v) * (a + b - 1) :=
    mul_nonneg (by omega) (by omega)
  have hinc : 0 ≤ (2 * n + 1) * (2 * a - 2) :=
    mul_nonneg (by omega) (by omega)
  constructor
  · omega
  · dsimp only [l, t, u, v] at *
    nlinarith

end FLatticePaper.Tiles.CorrectedLQThreesHeadLast
