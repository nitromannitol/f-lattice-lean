import FLatticePaper.Section9.SlopeGrid.Inverse

/-! # The slope grid: reading one square

Lemma "One square": let the square `j, i ∈ {0, 1}` of `U` have rows `(A, 0)` and
`(α, m + α + B)`, with `m ≥ 3` and `A, B, α ∈ {0, 1}`. Put `n = m + B`, `X = x - α` and
`T' = x + y - α`. Then `W = min(T' - 1, y)` on the range `3 - n ≤ X ≤ n - 1`, `0 ≤ y ≤ n`,
`1 ≤ T' ≤ n + 1`; the same holds for `F` at even sites with `2 ≤ T' ≤ n`; and `F(0,0) = 0`
when `α = 0`.

For `s = 1` the pairs `(1,0)` and `(0,1)` are active on either side of `X = 1`, and the
outer ends of their intervals satisfy `l(1,0) ≤ 3 + α - n` and `l(-1,2) ≥ n - 1 + α`. At these
pairs `Y_0 ≤ 1 - X` and `Y_1 ≥ n`, respectively `Y_0 ≤ 0` and `Y_1 ≥ n + 1 - X`, so `s = 1`
attains `W` throughout the range. One column farther out at each end `s = 1` still attains
`W` by the unit steps of the thresholds, and `m_1` loses at most one against the formula. -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper

section Square

variable {L : Profile} {U : ℤ → ℤ → ℤ} (hU : GridRules 1 2 L U) (hC : ∀ i j, 3 ≤ mixed U i j)
  {m A B α : ℤ} (hm : 3 ≤ m) (hA : A = 0 ∨ A = 1) (hB : B = 0 ∨ B = 1)
  (h00 : U 0 0 = A) (h10 : U 1 0 = 0) (h01 : U 0 1 = α) (h11 : U 1 1 = m + α + B)
include hU hC hm hA hB h00 h10 h01 h11

omit hm hA hB in
/-- The values of `D` on the square and the ends of the active intervals for `s = 1`:
`l(0,1) = 1 + α`, `l(1,0) ≤ 3 + α - n - A` and `l(-1,2) ≥ n - 1 + α + A`. -/
theorem square_lEnd :
    Dfun U 0 0 = A ∧ Dfun U 0 1 = 0 ∧ Dfun U 1 0 = 1 + α ∧ Dfun U 1 1 = 1 + m + α + B ∧
      lEnd U 0 1 = 1 + α ∧ lEnd U 1 0 ≤ 3 + α - (m + B) - A ∧
      m + B - 1 + α + A ≤ lEnd U (-1) 2 := by
  have d00 : Dfun U 0 0 = A := by simp [Dfun, h00]
  have d01 : Dfun U 0 1 = 0 := by simp [Dfun, h10]
  have d10 : Dfun U 1 0 = 1 + α := by simp [Dfun, h01]
  have d11 : Dfun U 1 1 = 1 + m + α + B := by simp [Dfun, h11]; ring
  have a1 := Agap_le_mixed_pred_j hU hC 1 0
  have b1 := (Bgap_bounds hU 1 0).2
  have a2 := Agap_le_mixed_pred_i hU hC 0 1
  have b2 := (Bgap_bounds hU 0 1).2
  unfold Agap pFwd pBwd mixed at a1 a2
  unfold Bgap qFwd qBwd at b1 b2
  norm_num at a1 a2 b1 b2
  refine ⟨d00, d01, d10, d11, ?_, ?_, ?_⟩
  · unfold lEnd; norm_num; omega
  · unfold lEnd; norm_num; omega
  · unfold lEnd; norm_num; omega

omit hm in
/-- On the left part of the range, `3 - n ≤ X ≤ 1`, the pair `(1,0)` is active:
`m_1(x) = X - 1`, `Y_0(x) ≤ 1 - A - X` and `Y_1(x) ≥ n`. -/
theorem square_left {x : ℤ} (h1 : 3 - (m + B) ≤ x - α) (h2 : x - α ≤ 1) :
    colMin U 1 x = x - α - 1 ∧ Ythr U 0 x ≤ 1 - A - (x - α) ∧ m + B ≤ Ythr U 1 x := by
  obtain ⟨d00, d01, d10, d11, l01, l10, -⟩ := square_lEnd hU hC h00 h10 h01 h11
  have ha : Active U 1 0 x := ⟨by omega, by norm_num; omega⟩
  have c := colMin_pair hU hC (s := 1) (by norm_num) ha
  have yf := Ythr_active_fwd hU hC ha
  have yb := Ythr_active_bwd hU hC ha
  unfold pFwd qFwd at yf
  unfold pBwd qBwd at yb
  norm_num at yf yb
  refine ⟨by omega, ?_, ?_⟩
  · rw [yb]; exact (min_le_right _ _).trans (by omega)
  · rw [yf]; exact (le_max_left _ _).trans' (by omega)

omit hm in
/-- On the right part of the range, `1 ≤ X ≤ n - 1`, the pair `(0,1)` is active:
`m_1(x) = 0`, `Y_0(x) ≤ -A` and `Y_1(x) ≥ n + 1 - X`. -/
theorem square_right {x : ℤ} (h1 : 1 ≤ x - α) (h2 : x - α ≤ m + B - 1) :
    colMin U 1 x = 0 ∧ Ythr U 0 x ≤ -A ∧ m + B + 1 - (x - α) ≤ Ythr U 1 x := by
  obtain ⟨d00, d01, d10, d11, l01, -, l12⟩ := square_lEnd hU hC h00 h10 h01 h11
  have ha : Active U 0 1 x := ⟨by omega, by norm_num; omega⟩
  have c := colMin_pair hU hC (s := 1) (by norm_num) ha
  have yf := Ythr_active_fwd hU hC ha
  have yb := Ythr_active_bwd hU hC ha
  unfold pFwd qFwd at yf
  unfold pBwd qBwd at yb
  norm_num at yf yb c
  refine ⟨by omega, ?_, ?_⟩
  · rw [yb]; exact (min_le_left _ _).trans (by omega)
  · rw [yf]; exact (le_max_right _ _).trans' (by omega)

omit hm in
/-- Lemma "One square": `W(x,y) = min(T' - 1, y)` on the range `3 - n ≤ X ≤ n - 1`,
`0 ≤ y ≤ n`, `1 ≤ T' ≤ n + 1`, where `n = m + B`, `X = x - α`, `T' = x + y - α`. -/
theorem square_W (x y : ℤ) (h1 : 3 - (m + B) ≤ x - α) (h2 : x - α ≤ m + B - 1) (h3 : 0 ≤ y)
    (h4 : y ≤ m + B) (h5 : 1 ≤ x + y - α) (h6 : x + y - α ≤ m + B + 1) :
    Wfun U x y = min (x + y - α - 1) y := by
  rcases le_total (x - α) 1 with hx | hx
  · obtain ⟨c, y0, y1⟩ := square_left hU hC hA hB h00 h10 h01 h11 h1 hx
    rw [Wfun_eq hU hC (s := 1) (by norm_num; omega) (by omega), c, min_eq_left (by omega)]
    ring
  · obtain ⟨c, y0, y1⟩ := square_right hU hC hA hB h00 h10 h01 h11 hx h2
    rw [Wfun_eq hU hC (s := 1) (by norm_num; omega) (by omega), c, min_eq_right (by omega)]
    ring

/-- One column farther out on the left, `X = 2 - n`: with `y ≤ n` and `T' ≥ 1`, still
`s = 1` attains `W`, and `W` is `min(T' - 1, y)` or one less. -/
theorem square_W_outer_left (x y : ℤ) (hx : x - α = 2 - (m + B)) (h4 : y ≤ m + B)
    (h5 : 1 ≤ x + y - α) :
    min (x + y - α - 1) y - 1 ≤ Wfun U x y ∧ Wfun U x y ≤ min (x + y - α - 1) y := by
  obtain ⟨d00, d01, d10, d11, l01, l10, -⟩ := square_lEnd hU hC h00 h10 h01 h11
  obtain ⟨-, y0, y1⟩ :=
    square_left hU hC hA hB h00 h10 h01 h11 (x := x + 1) (by omega) (by omega)
  have s0 := Ythr_step hU hC 0 x
  have s1 := Ythr_step hU hC 1 x
  rw [Wfun_eq hU hC (s := 1) (by norm_num; omega) (by omega), min_eq_left (by omega)]
  have hc : colMin U 1 x = x - α - 1 ∨ colMin U 1 x = x - α - 2 := by
    by_cases hl : lEnd U 1 0 ≤ x
    · have ha : Active U 1 0 x := ⟨hl, by norm_num; omega⟩
      have c := colMin_pair hU hC (s := 1) (by norm_num) ha
      left; omega
    · have e := lEnd_antidiag hU hC 2 (-1)
      norm_num at e
      have ha : Active U 2 (-1) x := ⟨by omega, by norm_num; omega⟩
      have c := colMin_pair hU hC (s := 1) (by norm_num) ha
      unfold lEnd at hl l10
      norm_num at hl l10
      right; omega
  omega

/-- One column farther out on the right, `X = n`: with `y ≥ 0` and `T' ≤ n + 1`, still
`s = 1` attains `W`, and `W` is `min(T' - 1, y) = y` or one less. -/
theorem square_W_outer_right (x y : ℤ) (hx : x - α = m + B) (h3 : 0 ≤ y)
    (h6 : x + y - α ≤ m + B + 1) :
    min (x + y - α - 1) y - 1 ≤ Wfun U x y ∧ Wfun U x y ≤ min (x + y - α - 1) y := by
  obtain ⟨d00, d01, d10, d11, l01, -, l12⟩ := square_lEnd hU hC h00 h10 h01 h11
  obtain ⟨-, y0, y1⟩ :=
    square_right hU hC hA hB h00 h10 h01 h11 (x := x - 1) (by omega) (by omega)
  have s0 := Ythr_step hU hC 0 (x - 1)
  have s1 := Ythr_step hU hC 1 (x - 1)
  simp only [sub_add_cancel] at s0 s1
  rw [Wfun_eq hU hC (s := 1) (by norm_num; omega) (by omega), min_eq_right (by omega)]
  have hc : colMin U 1 x = 0 ∨ colMin U 1 x = -1 := by
    by_cases hl : x ≤ lEnd U (-1) 2
    · have ha : Active U 0 1 x := ⟨by omega, by norm_num; omega⟩
      have c := colMin_pair hU hC (s := 1) (by norm_num) ha
      norm_num at c
      left; omega
    · have e := lEnd_antidiag hU hC (-1) 2
      norm_num at e
      have ha : Active U (-1) 2 x := ⟨by omega, by norm_num; omega⟩
      have c := colMin_pair hU hC (s := 1) (by norm_num) ha
      unfold lEnd at hl l12
      norm_num at hl l12
      right; omega
  omega

/-- Lemma "One square" for `F`: at even sites with `3 - n ≤ X ≤ n - 1`, `0 ≤ y ≤ n` and
`2 ≤ T' ≤ n`, also `F(x,y) = min(T' - 1, y)`. -/
theorem square_F (x y : ℤ) (h1 : 3 - (m + B) ≤ x - α) (h2 : x - α ≤ m + B - 1) (h3 : 0 ≤ y)
    (h4 : y ≤ m + B) (heven : EvenSite (x, y)) (h7 : 2 ≤ x + y - α)
    (h8 : x + y - α ≤ m + B) : Ffun U (x, y) = min (x + y - α - 1) y := by
  rw [Ffun_of_even heven]
  have hW := square_W hU hC hA hB h00 h10 h01 h11
  have hL : min (x - 1 + y - α - 1) y - 1 ≤ Wfun U (x - 1) y ∧
      Wfun U (x - 1) y ≤ min (x - 1 + y - α - 1) y := by
    by_cases hx : 3 - (m + B) ≤ x - 1 - α
    · rw [hW (x - 1) y hx (by omega) h3 h4 (by omega) (by omega)]; omega
    · exact square_W_outer_left hU hC hm hA hB h00 h10 h01 h11 (x - 1) y (by omega) h4
        (by omega)
  have hR : min (x + 1 + y - α - 1) y - 1 ≤ Wfun U (x + 1) y ∧
      Wfun U (x + 1) y ≤ min (x + 1 + y - α - 1) y := by
    by_cases hx : x + 1 - α ≤ m + B - 1
    · rw [hW (x + 1) y (by omega) hx h3 h4 (by omega) (by omega)]; omega
    · exact square_W_outer_right hU hC hm hA hB h00 h10 h01 h11 (x + 1) y (by omega) h3
        (by omega)
  -- Both neighbors are exact at the bend `X = 1`; elsewhere one may lose a unit on a line.
  rcases le_or_gt (x - α) 0 with hx | hx
  · have eR := hW (x + 1) y (by omega) (by omega) h3 h4 (by omega) (by omega)
    rw [min_eq_left (by omega)] at hL eR ⊢
    rw [eR]; omega
  · rcases le_or_gt (x - α) 1 with hx' | hx'
    · have eL := hW (x - 1) y (by omega) (by omega) h3 h4 (by omega) (by omega)
      have eR := hW (x + 1) y (by omega) (by omega) h3 h4 (by omega) (by omega)
      rw [eL, eR, min_eq_left (show x - 1 + y - α - 1 ≤ y by omega),
        min_eq_right (show y ≤ x + 1 + y - α - 1 by omega),
        min_eq_right (show y ≤ x + y - α - 1 by omega)]
      omega
    · have eL := hW (x - 1) y (by omega) (by omega) h3 h4 (by omega) (by omega)
      rw [min_eq_right (by omega)] at hR eL ⊢
      rw [eL]; omega

/-- Lemma "One square" at the origin: if `α = 0`, then `F(0,0) = 0`. -/
theorem square_origin (hα : α = 0) : Ffun U (0, 0) = 0 := by
  subst hα
  obtain ⟨d00, d01, d10, d11, -, -, -⟩ := square_lEnd hU hC h00 h10 h01 h11
  have hE : EvenSite ((0 : ℤ), (0 : ℤ)) := by unfold EvenSite; norm_num
  rw [Ffun_of_even hE]
  have w1 := square_W hU hC hA hB h00 h10 h01 h11 1 0 (by omega) (by omega) le_rfl
    (by omega) (by omega) (by omega)
  norm_num at w1 ⊢
  -- `D(1,-1), D(-1,1) ≤ 3 - n` by the pure second difference bounds.
  have b1 := (Bgap_bounds hU 1 0).2
  have a2 := (Agap_bounds hU 0 1).2
  have b0 := (Bgap_bounds hU 0 0).1
  unfold Bgap qFwd qBwd at b1 b0
  unfold Agap pFwd pBwd at a2
  norm_num at b1 a2 b0
  have l00 : lEnd U 0 0 ≤ 3 - (m + B) - A := by unfold lEnd; norm_num; omega
  have l11 : A - 3 + (m + B) ≤ lEnd U (-1) 1 := by unfold lEnd; norm_num; omega
  -- At an `x` where `(0,0)` is active, `m_0 = -A`, `Y_{-1} ≤ -A` and `Y_0 ≥ 1 - A - x`.
  have act : ∀ x, lEnd U 0 0 ≤ x → x ≤ 0 →
      colMin U 0 x = -A ∧ Ythr U (-1) x ≤ -A ∧ 1 - A - x ≤ Ythr U 0 x := by
    intro x hx1 hx2
    have ha : Active U 0 0 x := ⟨hx1, by norm_num; omega⟩
    have c := colMin_pair hU hC (s := 0) (by norm_num) ha
    have yf := Ythr_active_fwd hU hC ha
    have yb := Ythr_active_bwd hU hC ha
    unfold pFwd qFwd at yf
    unfold pBwd qBwd at yb
    norm_num at yf yb c
    refine ⟨by omega, ?_, ?_⟩
    · rw [yb]; exact (min_le_left _ _).trans (by omega)
    · rw [yf]; exact (le_max_right _ _).trans' (by omega)
  suffices h : -1 ≤ Wfun U (-1) 0 ∧ Wfun U (-1) 0 ≤ 0 by omega
  by_cases hl : lEnd U 0 0 ≤ -1
  · obtain ⟨c, y0, y1⟩ := act (-1) hl (by norm_num)
    rw [Wfun_eq hU hC (s := 0) (by norm_num; omega) (by omega)]
    omega
  · -- Here `A = 0` and the interval of `(0,0)` starts at zero; `(1,-1)` is active at `-1`.
    obtain ⟨-, y0, y1⟩ := act 0 (by omega) le_rfl
    have e := lEnd_antidiag hU hC 1 (-1)
    norm_num at e
    have ha : Active U 1 (-1) (-1) := ⟨by omega, by norm_num; omega⟩
    have c := colMin_pair hU hC (s := 0) (by norm_num) ha
    have hl' := hl
    unfold lEnd at hl' l00
    norm_num at hl' l00 c
    have s0 := Ythr_step hU hC 0 (-1)
    have s1 := Ythr_step hU hC (-1) (-1)
    norm_num at s0 s1
    by_cases hy : Ythr U (-1) (-1) ≤ 0
    · rw [Wfun_eq hU hC (s := 0) (by norm_num; omega) (by omega)]
      omega
    · have st := Ythr_strict hU hC (-1) (-1)
      norm_num at st
      rw [Wfun_eq hU hC (s := -1) (by norm_num; omega) (by omega)]
      have hy1 : Ythr U (-1) (-1) = 1 := by omega
      unfold Ythr at hy1
      norm_num at hy1
      omega

end Square

end FLatticePaper.Section9.SlopeGrid
