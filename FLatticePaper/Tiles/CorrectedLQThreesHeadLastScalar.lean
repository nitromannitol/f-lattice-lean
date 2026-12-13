import FLatticePaper.Tiles.CorrectedLQThreesHeadShortScalar
import FLatticePaper.Tiles.CorrectedLQThreesHeadLast

/-! # Scalar containment of the last heads over a base word of threes

The adjacent-copy face inequalities remove the exceptional boundary sites of
the last elongated head. The remaining determinant tests are those of the
standard even tile.
-/

namespace FLatticePaper.Tiles.CorrectedLQThreesHeadLastScalar

open FLatticePaper.Farey FLatticePaper.Tiles
open Standard CorrectedLQThreesHeadBounds CorrectedLQThreesHeadLast

/-- The last head after the first exit, under the adjacent lower face test. -/
theorem exit_one (d n a b : ℤ) (hd : 4 ≤ d) (hde : d % 2 = 0) (hn : 1 ≤ n)
    (hz : (a, b) ∈ shift (PaperAltBase.ladderAltF d) (1, 1)) :
    let u := d + 1 + 2 * d * n
    let v := 1 + 2 * n
    let f := 2 * d ^ 2 + 4 * d - 2
    let c := d ^ 2 + 3 * d + n * f
    let m := (2 * n + 1) * c + u + v
    let t := (d - 1) * (a + b) + 2 * a
    let h := u * (b - 2) - v * (a - 2 * d)
    let q := h + 2 * n * c
    let l := m + (2 * n + 1) * (t - f) + (a + b) - 2 * d - 2 + 4 * n
    ((a + b) % 2 = 0 → 0 ≤ l - m - 2) →
      (((a + b) % 2 = 0 → v - u ≤ q ∧ q ≤ m - 2 * v ∧ 0 ≤ l ∧ l ≤ m + 2 * v) ∧
        ((a + b) % 2 = 1 → -u ≤ q ∧ q ≤ m - v ∧ 3 * v - u ≤ l ∧ l ≤ m + u - v)) := by
  dsimp only
  let u := d + 1 + 2 * d * n
  let v := 1 + 2 * n
  let f := 2 * d ^ 2 + 4 * d - 2
  let c := d ^ 2 + 3 * d + n * f
  let m := (2 * n + 1) * c + u + v
  let t := (d - 1) * (a + b) + 2 * a
  let h := u * (b - 2) - v * (a - 2 * d)
  let q := h + 2 * n * c
  let l := m + (2 * n + 1) * (t - f) + (a + b) - 2 * d - 2 + 4 * n
  change ((a + b) % 2 = 0 → 0 ≤ l - m - 2) →
    (((a + b) % 2 = 0 → v - u ≤ q ∧ q ≤ m - 2 * v ∧ 0 ≤ l ∧ l ≤ m + 2 * v) ∧
      ((a + b) % 2 = 1 → -u ≤ q ∧ q ≤ m - v ∧ 3 * v - u ≤ l ∧ l ≤ m + u - v))
  intro hadj
  have hv : 1 ≤ v := by dsimp only [v]; omega
  have hu : 3 * v ≤ u := by
    dsimp only [u, v]
    nlinarith [mul_nonneg (show 0 ≤ d - 4 by omega) (show 0 ≤ 2 * n + 1 by omega)]
  have hdu : d * v ≤ u := by dsimp only [u, v]; nlinarith
  have hc : (d + 1) * u + (d - 1) * v = c := by dsimp only [u, v, c, f]; ring
  have hc' : 0 ≤ c := by
    rw [← hc]
    exact add_nonneg (mul_nonneg (by omega) (by omega)) (mul_nonneg (by omega) (by omega))
  obtain ⟨ha, ha', hb, hb', _, htop, _, _⟩ := ladder_bounds d a b hd hz
  have hp := CorrectedLQThreesHeadHorizontal.exit_one_short d n (2 * n - 1) u v a b hd
    (by omega) (by omega) hv hu ha ha' hb hb'
  dsimp only at hp
  rw [hc] at hp
  have hq : 0 ≤ q := by dsimp only [q, h]; nlinarith [hp.1]
  have hl := CorrectedLQThreesHeadOneTransverse.exit_one d n (2 * n) a b hd hn (by omega) (by omega) hz
  dsimp only at hl
  rw [show 2 * (2 * n) = 4 * n by ring] at hl
  change 0 ≤ l ∧ ((a + b) % 2 = 0 → l ≤ m + 2 * v) ∧
    ((a + b) % 2 = 1 → 3 * v - u ≤ l ∧ l ≤ m + u - v) at hl
  have hex : (a, b) ≠ (1, d + 3) := by
    intro heq
    have he : (a + b) % 2 = 0 := by
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      omega
    have hadj' := hadj he
    have hnex := exit_one_exception_excluded d n hd hn
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    dsimp only [l, m, t, f] at hadj'
    nlinarith
  have hm₁ := exit_one_odd_margin d u v a b hd (by omega) hdu ha hb' htop
  have hm₂ := exit_one_even_margin d u v a b hd (by omega) hdu ha hb' htop hex
  dsimp only at hm₁ hm₂
  rw [hc] at hm₁ hm₂
  constructor
  · intro he
    have hq' : q ≤ m - 2 * v := by dsimp only [q, m, h]; nlinarith [hm₂]
    exact ⟨by omega, hq', hl.1, hl.2.1 he⟩
  · intro ho
    have hq' : q ≤ m - v := by dsimp only [q, m, h]; nlinarith [hm₁]
    obtain ⟨hl₁, hl₂⟩ := hl.2.2 ho
    exact ⟨by omega, hq', hl₁, hl₂⟩

/-- The last head after the second exit, under the adjacent upper face test. -/
theorem exit_two (d n a b : ℤ) (hd : 4 ≤ d) (hn : 1 ≤ n)
    (hz : (a, b) ∈ shift (PaperAltBase.ladderAltF d) (1, 1)) :
    let u := d - 1 + 2 * d * n
    let v := 1 + 2 * n
    let f := 2 * d ^ 2 + 4 * d - 2
    let c := d ^ 2 + d - 2 + n * f
    let m := (2 * n + 1) * c - u - v
    let t := (d - 1) * (a + b) + 2 * a
    let h := u * (b - 1) - v * (a + 1)
    let q := h + 2 * n * c
    let l := (2 * n + 1) * (t + 2) - (a + b) - 4 * n
    l + 2 ≤ u - v →
      (((a + b) % 2 = 0 → v - u ≤ q ∧ q ≤ m - 2 * v ∧ 0 ≤ l ∧ l ≤ m + 2 * v) ∧
        ((a + b) % 2 = 1 → -u ≤ q ∧ q ≤ m - v ∧ 3 * v - u ≤ l ∧ l ≤ m + u - v)) := by
  dsimp only
  let u := d - 1 + 2 * d * n
  let v := 1 + 2 * n
  let f := 2 * d ^ 2 + 4 * d - 2
  let c := d ^ 2 + d - 2 + n * f
  let m := (2 * n + 1) * c - u - v
  let t := (d - 1) * (a + b) + 2 * a
  let h := u * (b - 1) - v * (a + 1)
  let q := h + 2 * n * c
  let l := (2 * n + 1) * (t + 2) - (a + b) - 4 * n
  change l + 2 ≤ u - v →
    (((a + b) % 2 = 0 → v - u ≤ q ∧ q ≤ m - 2 * v ∧ 0 ≤ l ∧ l ≤ m + 2 * v) ∧
      ((a + b) % 2 = 1 → -u ≤ q ∧ q ≤ m - v ∧ 3 * v - u ≤ l ∧ l ≤ m + u - v))
  intro hadj
  have hv : 1 ≤ v := by dsimp only [v]; omega
  have hu : 3 * v ≤ u := by
    dsimp only [u, v]
    nlinarith [mul_nonneg (show 0 ≤ d - 4 by omega) (show 0 ≤ 2 * n + 1 by omega)]
  have hc : (d + 1) * u + (d - 1) * v = c := by dsimp only [u, v, c, f]; ring
  have hc' : 0 ≤ c := by
    rw [← hc]
    exact add_nonneg (mul_nonneg (by omega) (by omega)) (mul_nonneg (by omega) (by omega))
  obtain ⟨ha, ha', hb, hb', _, htop, _, _⟩ := ladder_bounds d a b hd hz
  have hp := CorrectedLQThreesHeadHorizontal.exit_two_short d n (2 * n - 1) u v a b hd
    (by omega) (by omega) hv hu ha ha' hb hb'
  dsimp only at hp
  rw [hc] at hp
  have hq : 0 ≤ q := by dsimp only [q, h]; nlinarith [hp.1]
  have hl := CorrectedLQThreesHeadTwoTransverse.exit_two d n (2 * n) a b hd hn (by omega) (by omega) hz
  dsimp only at hl
  rw [show 2 * (2 * n) = 4 * n by ring] at hl
  change l ≤ m ∧ ((a + b) % 2 = 0 → 0 ≤ l) ∧
    ((a + b) % 2 = 1 → 3 * v - u ≤ l) at hl
  have hb'' : b ≤ d + 1 := by
    by_contra hnrow
    have hbrow : d + 2 ≤ b := by omega
    have hex := exit_two_upper_excluded d n a b hd hn (htop hbrow) hbrow
    change 2 * v ≤ u - v ∧ u - v < l + 2 at hex
    omega
  have hmargin : m - q = u * (d + 1 - b) + v * (d - 1 + a) := by
    dsimp only [m, q, h, c, f, u, v]
    ring
  constructor
  · intro he
    have hm := exit_two_even_margin d u v a b (by omega) (by omega) ha hb'' he
    have hq' : q ≤ m - 2 * v := by omega
    exact ⟨by omega, hq', hl.2.1 he, by omega⟩
  · intro ho
    have hm := exit_two_odd_margin d u v a b (by omega) (by omega) ha hb''
    have hq' : q ≤ m - v := by omega
    exact ⟨by omega, hq', hl.2.2 ho, by omega⟩

end FLatticePaper.Tiles.CorrectedLQThreesHeadLastScalar
