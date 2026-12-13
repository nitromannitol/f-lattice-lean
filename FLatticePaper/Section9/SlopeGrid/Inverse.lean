import FLatticePaper.Section9.SlopeGrid.Thresholds
import FLatticePaper.Section9.Criterion

/-! # The slope grid: the inverse (binary heights)

Lemma "The inverse": if every mixed difference `C` of `D` is at least three, the extrema
defining `m_s` and `W` exist, the field `f = F - C(y+1,2)` has binary heights, and
`m_s(x) = min_y (F(x,y) - s y)`.

At a maximizing `s` the same line `m_s + s y` gives `W` at both horizontal neighbors with at
most one correction of one, so the horizontal second difference of `W` lies in `[-1, 1]` and
`W ≤ F ≤ W + 1`, with an increase exactly at even sites of horizontal second difference one.
Such an increase sits at a threshold `y = Y_t(x)` whose two neighboring thresholds are at
distance at least two, and no column carries increases at both `y - 1` and `y + 1` around an
odd site. Vertically `W` has second difference one at thresholds and zero elsewhere. -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper

/-- The horizontal second difference of `W` at `(x,y)` equals one. -/
def HInc (U : ℤ → ℤ → ℤ) (x y : ℤ) : Prop :=
  Wfun U (x - 1) y + Wfun U (x + 1) y = 2 * Wfun U x y + 1

theorem tri_succ (y : ℤ) : (y + 1) * (y + 1 + 1) / 2 = y * (y + 1) / 2 + (y + 1) := by
  rw [show (y + 1) * (y + 1 + 1) = y * (y + 1) + (y + 1) * 2 by ring,
    Int.add_mul_ediv_right _ _ (by norm_num : (2 : ℤ) ≠ 0)]

theorem tri_pred (y : ℤ) : (y - 1) * (y - 1 + 1) / 2 = y * (y + 1) / 2 - y := by
  rw [show (y - 1) * (y - 1 + 1) = y * (y + 1) + (-y) * 2 by ring,
    Int.add_mul_ediv_right _ _ (by norm_num : (2 : ℤ) ≠ 0)]
  ring

theorem Ffun_of_not_even {U : ℤ → ℤ → ℤ} {x y : ℤ} (h : ¬ EvenSite (x, y)) :
    Ffun U (x, y) = Wfun U x y := by
  unfold Ffun; rw [if_neg h]

theorem Ffun_of_even {U : ℤ → ℤ → ℤ} {x y : ℤ} (h : EvenSite (x, y)) :
    Ffun U (x, y) = (Wfun U (x - 1) y + Wfun U (x + 1) y + 1) / 2 := by
  unfold Ffun; rw [if_pos h]

section Inverse

variable {L : Profile} {U : ℤ → ℤ → ℤ} (hU : GridRules 1 2 L U) (hC : ∀ i j, 3 ≤ mixed U i j)
include hU hC

theorem Ythr_lt_of_lt {s t : ℤ} (x : ℤ) (h : t < s) : Ythr U t x < Ythr U s x := by
  have := Ythr_mono hU hC x h.le
  omega

/-- The right neighbor rule: if `s` attains `W(x,y)`, then `W(x+1,y) = m_s(x+1) + s y`, plus
one exactly when `y = Y_s(x) = Y_s(x+1) + 1`. -/
theorem Wfun_right {x y s : ℤ} (h1 : Ythr U (s - 1) x ≤ y) (h2 : y ≤ Ythr U s x) :
    Wfun U (x + 1) y = colMin U s (x + 1) + s * y ∨
      (y = Ythr U s x ∧ Ythr U s (x + 1) = y - 1 ∧
        Wfun U (x + 1) y = colMin U s (x + 1) + s * y + 1) := by
  have a := Ythr_step hU hC (s - 1) x
  have b := Ythr_step hU hC s x
  by_cases h : y ≤ Ythr U s (x + 1)
  · exact Or.inl (Wfun_eq hU hC (by omega) h)
  · right
    have c := Ythr_strict hU hC (s + 1) (x + 1)
    simp only [add_sub_cancel_right] at c
    have hb : Ythr U s (x + 1) = y - 1 := by omega
    have := Wfun_eq hU hC (s := s + 1) (x := x + 1) (y := y)
      (by simp only [add_sub_cancel_right]; omega) (by omega)
    refine ⟨by omega, hb, ?_⟩
    unfold Ythr at hb
    rw [this, show (s + 1) * y = s * y + y by ring]
    omega

/-- The left neighbor rule: if `s` attains `W(x,y)`, then `W(x-1,y) = m_s(x-1) + s y`, plus
one exactly when `y = Y_{s-1}(x) = Y_{s-1}(x-1) - 1`. -/
theorem Wfun_left {x y s : ℤ} (h1 : Ythr U (s - 1) x ≤ y) (h2 : y ≤ Ythr U s x) :
    Wfun U (x - 1) y = colMin U s (x - 1) + s * y ∨
      (y = Ythr U (s - 1) x ∧ Ythr U (s - 1) (x - 1) = y + 1 ∧
        Wfun U (x - 1) y = colMin U s (x - 1) + s * y + 1) := by
  have a := Ythr_step hU hC (s - 1) (x - 1)
  have b := Ythr_step hU hC s (x - 1)
  simp only [sub_add_cancel] at a b
  by_cases h : Ythr U (s - 1) (x - 1) ≤ y
  · exact Or.inl (Wfun_eq hU hC h (by omega))
  · right
    have c := Ythr_strict hU hC (s - 1) (x - 1)
    have ha : Ythr U (s - 1) (x - 1) = y + 1 := by omega
    have := Wfun_eq hU hC (s := s - 1) (x := x - 1) (y := y) (by omega) (by omega)
    refine ⟨by omega, ha, ?_⟩
    unfold Ythr at ha
    rw [sub_add_cancel] at ha
    rw [this, show (s - 1) * y = s * y - y by ring]
    omega

/-- The horizontal second difference of `W` lies in `[-1, 1]`. -/
theorem Wfun_hsecond (x y : ℤ) :
    2 * Wfun U x y - 1 ≤ Wfun U (x - 1) y + Wfun U (x + 1) y ∧
      Wfun U (x - 1) y + Wfun U (x + 1) y ≤ 2 * Wfun U x y + 1 := by
  obtain ⟨s, h1, h2⟩ := exists_Ythr_bracket hU hC x y
  have e := Wfun_eq hU hC h1.le h2
  have hs := Ythr_strict hU hC s x
  have m := colMin_hsecond hU hC s x
  rcases Wfun_right hU hC h1.le h2 with r | r <;>
    rcases Wfun_left hU hC h1.le h2 with l | l <;> omega

/-- `W ≤ F`. -/
theorem Wfun_le_Ffun (x y : ℤ) : Wfun U x y ≤ Ffun U (x, y) := by
  by_cases hE : EvenSite (x, y)
  · rw [Ffun_of_even hE]; have := Wfun_hsecond hU hC x y; omega
  · rw [Ffun_of_not_even hE]

/-- `F ≤ W + 1`. -/
theorem Ffun_le_Wfun_add_one (x y : ℤ) : Ffun U (x, y) ≤ Wfun U x y + 1 := by
  by_cases hE : EvenSite (x, y)
  · rw [Ffun_of_even hE]; have := Wfun_hsecond hU hC x y; omega
  · rw [Ffun_of_not_even hE]; omega

/-- `F` exceeds `W` exactly at even sites where the horizontal second difference of `W` is
one. -/
theorem Ffun_eq_add_one_iff (x y : ℤ) :
    Ffun U (x, y) = Wfun U x y + 1 ↔ EvenSite (x, y) ∧ HInc U x y := by
  unfold HInc
  by_cases hE : EvenSite (x, y)
  · rw [Ffun_of_even hE]; have := Wfun_hsecond hU hC x y
    constructor
    · intro h; exact ⟨hE, by omega⟩
    · rintro ⟨-, h⟩; omega
  · rw [Ffun_of_not_even hE]; simp [hE]

/-- The pair data at an increase, from a threshold whose two lines are linear across the three
columns. -/
theorem hinc_core {x y t : ℤ} (hy : Ythr U t x = y) (hR : Ythr U t (x + 1) = y - 1)
    (hL : Ythr U t (x - 1) = y + 1)
    (h0 : colMin U t (x + 1) + colMin U t (x - 1) = 2 * colMin U t x)
    (h1 : colMin U (t + 1) (x + 1) + colMin U (t + 1) (x - 1) = 2 * colMin U (t + 1) x) :
    ∃ i j i' j', i + j = t ∧ i' + j' = t + 1 ∧
      lEnd U i j ≤ x - 1 ∧ x + 1 ≤ lEnd U (i - 1) (j + 1) ∧
      lEnd U i' j' ≤ x - 1 ∧ x + 1 ≤ lEnd U (i' - 1) (j' + 1) ∧
      pFwd U i j = x + y ∧ qFwd U i j < y ∧ pBwd U i' j' = x + y ∧ y < qBwd U i' j' := by
  obtain ⟨i, j, hij, a1, a2⟩ : ∃ i j, i + j = t ∧ lEnd U i j ≤ x - 1 ∧
      x + 1 ≤ lEnd U (i - 1) (j + 1) := by
    rcases colMin_hsecond hU hC t x with ⟨-, h⟩ | h
    · exact h
    · omega
  obtain ⟨i', j', hij', b1, b2⟩ : ∃ i j, i + j = t + 1 ∧ lEnd U i j ≤ x - 1 ∧
      x + 1 ≤ lEnd U (i - 1) (j + 1) := by
    rcases colMin_hsecond hU hC (t + 1) x with ⟨-, h⟩ | h
    · exact h
    · omega
  have f0 := Ythr_active_fwd hU hC (x := x) (i := i) (j := j) ⟨by omega, by omega⟩
  have f1 := Ythr_active_fwd hU hC (x := x + 1) (i := i) (j := j) ⟨by omega, by omega⟩
  have g0 := Ythr_active_bwd hU hC (x := x) (i := i') (j := j') ⟨by omega, by omega⟩
  have g1 := Ythr_active_bwd hU hC (x := x - 1) (i := i') (j := j') ⟨by omega, by omega⟩
  rw [hij] at f0 f1
  rw [show i' + j' - 1 = t by omega] at g0 g1
  refine ⟨i, j, i', j', hij, hij', a1, a2, b1, b2, ?_, ?_, ?_, ?_⟩ <;> omega

/-- At an increase of the horizontal second difference of `W`, the threshold `y = Y_t(x)` has
lines `m_t, m_{t+1}` linear across the three columns, with pairs `(i,j)` and `(i',j')`
active at all three columns and `y = p⁺(i,j) - x > q⁺(i,j)`, `y = p⁻(i',j') - x < q⁻(i',j')`. -/
theorem hinc_structure {x y : ℤ} (h : HInc U x y) :
    ∃ i j i' j', Ythr U (i + j) x = y ∧ i' + j' = i + j + 1 ∧
      lEnd U i j ≤ x - 1 ∧ x + 1 ≤ lEnd U (i - 1) (j + 1) ∧
      lEnd U i' j' ≤ x - 1 ∧ x + 1 ≤ lEnd U (i' - 1) (j' + 1) ∧
      pFwd U i j = x + y ∧ qFwd U i j < y ∧ pBwd U i' j' = x + y ∧ y < qBwd U i' j' := by
  unfold HInc at h
  suffices ∃ t, Ythr U t x = y ∧ Ythr U t (x + 1) = y - 1 ∧ Ythr U t (x - 1) = y + 1 ∧
      colMin U t (x + 1) + colMin U t (x - 1) = 2 * colMin U t x ∧
      colMin U (t + 1) (x + 1) + colMin U (t + 1) (x - 1) = 2 * colMin U (t + 1) x by
    obtain ⟨t, h1, h2, h3, h4, h5⟩ := this
    obtain ⟨i, j, i', j', hij, hij', r⟩ := hinc_core hU hC h1 h2 h3 h4 h5
    subst hij
    exact ⟨i, j, i', j', h1, hij', r⟩
  obtain ⟨s, h1, h2⟩ := exists_Ythr_bracket hU hC x y
  have e := Wfun_eq hU hC h1.le h2
  have hs := Ythr_strict hU hC s x
  have hs1 := Ythr_strict hU hC (s + 1) x
  have hs2 := Ythr_strict hU hC (s - 1) x
  simp only [add_sub_cancel_right] at hs1
  have m := colMin_hsecond hU hC s x
  rcases Wfun_right hU hC h1.le h2 with r | ⟨ry, rY, r⟩ <;>
    rcases Wfun_left hU hC h1.le h2 with l | ⟨ly, lY, l⟩
  · omega
  · -- the threshold `Y_{s-1}(x)`; the line `s - 1` also attains `W(x,y)`
    have k1 : Ythr U (s - 1 - 1) x ≤ y := by omega
    have k2 : y ≤ Ythr U (s - 1) x := by omega
    have e' := Wfun_eq hU hC k1 k2
    have m' := colMin_hsecond hU hC (s - 1) x
    refine ⟨s - 1, by omega, ?_, lY, ?_, ?_⟩
    · rcases Wfun_right hU hC k1 k2 with r' | ⟨-, rY', -⟩
      · rw [show (s - 1) * y = s * y - y by ring] at e' r'
        omega
      · exact rY'
    · rcases Wfun_right hU hC k1 k2 with r' | ⟨-, -, r'⟩ <;>
        rcases Wfun_left hU hC k1 k2 with l' | ⟨l'', -, -⟩ <;>
        rw [show (s - 1) * y = s * y - y by ring] at * <;> omega
    · rw [sub_add_cancel]; omega
  · -- the threshold `Y_s(x)`; the line `s + 1` also attains `W(x,y)`
    have k1 : Ythr U (s + 1 - 1) x ≤ y := by simp only [add_sub_cancel_right]; omega
    have k2 : y ≤ Ythr U (s + 1) x := by omega
    have e' := Wfun_eq hU hC k1 k2
    have m' := colMin_hsecond hU hC (s + 1) x
    simp only [add_sub_cancel_right] at k1
    refine ⟨s, ry.symm, rY, ?_, by omega, ?_⟩
    · rcases Wfun_left hU hC (s := s + 1) (by simpa using k1) k2 with l' | ⟨-, lY', -⟩
      · rcases Wfun_right hU hC (s := s + 1) (by simpa using k1) k2 with r' | ⟨r'', -, -⟩
        · rw [show (s + 1) * y = s * y + y by ring] at e' r' l'
          omega
        · omega
      · simpa using lY'
    · rcases Wfun_left hU hC (s := s + 1) (by simpa using k1) k2 with l' | ⟨-, -, l'⟩ <;>
        rcases Wfun_right hU hC (s := s + 1) (by simpa using k1) k2 with r' | ⟨r'', -, -⟩ <;>
        rw [show (s + 1) * y = s * y + y by ring] at * <;> omega
  · omega

/-- At an increase on an even site, `y = Y_t(x)` and both neighboring thresholds are at distance
at least two. -/
theorem hinc_gap {x y : ℤ} (hE : EvenSite (x, y)) (h : HInc U x y) :
    ∃ i j i' j', Ythr U (i + j) x = y ∧ i' + j' = i + j + 1 ∧
      lEnd U i j ≤ x - 1 ∧ x + 1 ≤ lEnd U (i - 1) (j + 1) ∧
      lEnd U i' j' ≤ x - 1 ∧ x + 1 ≤ lEnd U (i' - 1) (j' + 1) ∧
      pFwd U i j = x + y ∧ qFwd U i j < y ∧ pBwd U i' j' = x + y ∧ y < qBwd U i' j' ∧
      Ythr U (i + j - 1) x + 2 ≤ y ∧ y + 2 ≤ Ythr U (i + j + 1) x := by
  obtain ⟨i, j, i', j', hy, hij, a1, a2, b1, b2, c1, c2, c3, c4⟩ := hinc_structure hU hC h
  refine ⟨i, j, i', j', hy, hij, a1, a2, b1, b2, c1, c2, c3, c4, ?_, ?_⟩
  · rw [Ythr_active_bwd hU hC ⟨by omega, by omega⟩]
    have hB := Bgap_bounds hU i j
    unfold Bgap at hB
    unfold EvenSite at hE
    rcases Bgap_or_even hU i j with hS | ⟨k, k1, k2⟩
    · unfold Bgap at hS; omega
    · simp only at hE; omega
  · rw [← hij, Ythr_active_fwd hU hC ⟨by omega, by omega⟩]
    have hB := Bgap_bounds hU i' j'
    unfold Bgap at hB
    unfold EvenSite at hE
    rcases Bgap_or_even hU i' j' with hS | ⟨k, k1, k2⟩
    · unfold Bgap at hS; omega
    · simp only at hE; omega

/-- An increase of `F` over `W` sits at a threshold `y = Y_t(x)` whose neighboring thresholds are
at distance at least two. -/
theorem Ffun_eq_add_one_threshold {x y : ℤ} (h : Ffun U (x, y) = Wfun U x y + 1) :
    ∃ t, Ythr U t x = y ∧ Ythr U (t - 1) x + 2 ≤ y ∧ y + 2 ≤ Ythr U (t + 1) x := by
  obtain ⟨hE, h⟩ := (Ffun_eq_add_one_iff hU hC x y).1 h
  obtain ⟨i, j, -, -, hy, -, -, -, -, -, -, -, -, -, g1, g2⟩ := hinc_gap hU hC hE h
  exact ⟨i + j, hy, g1, g2⟩

/-- The vertical second difference of `W` is zero or one. -/
theorem Wfun_vsecond (x y : ℤ) :
    Wfun U x (y + 1) + Wfun U x (y - 1) = 2 * Wfun U x y ∨
      Wfun U x (y + 1) + Wfun U x (y - 1) = 2 * Wfun U x y + 1 := by
  obtain ⟨s, h1, h2⟩ := exists_Ythr_bracket hU hC x y
  obtain ⟨t, k1, k2⟩ := exists_Ythr_bracket hU hC x (y + 1)
  have e1 := Wfun_eq hU hC h1.le h2
  have e2 := Wfun_eq hU hC (x := x) (y := y - 1) (s := s) (by omega) (by omega)
  have e3 := Wfun_eq hU hC k1.le k2
  have e4 := Wfun_eq hU hC (x := x) (y := y) (s := t) (by omega) (by omega)
  have q1 : s * (y - 1) = s * y - s := by ring
  have q2 : t * (y + 1) = t * y + t := by ring
  have hst : s ≤ t ∧ t ≤ s + 1 := by
    constructor
    · by_contra hc
      have := Ythr_mono hU hC x (show t ≤ s - 1 by omega)
      omega
    · by_contra hc
      have := Ythr_mono hU hC x (show s + 1 ≤ t - 1 by omega)
      have := Ythr_strict hU hC (s + 1) x
      simp only [add_sub_cancel_right] at this
      omega
  rcases hst with ⟨a, b⟩
  rcases (show t = s ∨ t = s + 1 by omega) with rfl | rfl
  · left; rw [e3, e2]; rw [e4] at e1; omega
  · right
    have q3 : (s + 1) * y = s * y + y := by ring
    omega

/-- Away from thresholds the vertical second difference of `W` is zero. -/
theorem Wfun_vsecond_zero {x y s : ℤ} (h1 : Ythr U (s - 1) x ≤ y - 1)
    (h2 : y + 1 ≤ Ythr U s x) : Wfun U x (y + 1) + Wfun U x (y - 1) = 2 * Wfun U x y := by
  rw [Wfun_eq hU hC (s := s) (y := y + 1) (by omega) h2,
    Wfun_eq hU hC (s := s) (y := y - 1) h1 (by omega),
    Wfun_eq hU hC (s := s) (y := y) (by omega) (by omega)]
  ring

/-- Around an odd site no column carries increases at both vertical neighbors. -/
theorem not_hinc_both {x y : ℤ} (hO : ¬ EvenSite (x, y)) :
    ¬ (HInc U x (y + 1) ∧ HInc U x (y - 1)) := by
  rintro ⟨hp, hm⟩
  have hEp : EvenSite (x, y + 1) := by unfold EvenSite at *; simp only at *; omega
  have hEm : EvenSite (x, y - 1) := by unfold EvenSite at *; simp only at *; omega
  obtain ⟨i, j, i₀, j₀, hy, -, a1, a2, -, -, c1, c2, -, -, g1, -⟩ := hinc_gap hU hC hEp hp
  obtain ⟨i₂, j₂, i', j', hy', hij', -, -, b1, b2, -, -, c3, c4, -, g2⟩ :=
    hinc_gap hU hC hEm hm
  have ht : i' + j' = i + j := by
    rcases lt_trichotomy (i' + j') (i + j) with h | h | h
    · have := Ythr_mono hU hC x (show i₂ + j₂ ≤ i + j - 1 by omega)
      omega
    · exact h
    · have := Ythr_mono hU hC x (show i + j ≤ i₂ + j₂ by omega)
      omega
  have hi := ractive_unique hU hC (x := x) ht.symm (by omega) (by omega) (by omega) (by omega)
  have hj : j = j' := by omega
  rw [hi, hj] at c1 c2
  have hB := Bgap_bounds hU i' j'
  unfold Bgap at hB
  unfold EvenSite at hO
  simp only at hO
  rcases Bgap_or_even hU i' j' with hS | ⟨k, k1, k2⟩
  · unfold Bgap at hS; omega
  · omega

/-- Lemma "The inverse": the field `f = F - C(y+1,2)` has binary heights. -/
theorem binaryHeight_invField : BinaryHeight (invField U) := by
  rintro ⟨x, y⟩
  unfold height laplacian
  by_cases hE : EvenSite (x, y)
  · simp only [incomingNeg, incomingPos, if_pos hE]
    have h1 : ¬ EvenSite (x - 1, y) := by unfold EvenSite at *; simp only at *; omega
    have h2 : ¬ EvenSite (x + 1, y) := by unfold EvenSite at *; simp only at *; omega
    unfold invField
    simp only
    rw [Ffun_of_not_even h1, Ffun_of_not_even h2, Ffun_of_even hE]
    omega
  · simp only [incomingNeg, incomingPos, if_neg hE]
    have h1 : EvenSite (x, y - 1) := by unfold EvenSite at *; simp only at *; omega
    have h2 : EvenSite (x, y + 1) := by unfold EvenSite at *; simp only at *; omega
    unfold invField
    simp only
    rw [tri_pred, tri_succ, Ffun_of_not_even hE]
    have v := Wfun_vsecond hU hC x y
    have fp := Wfun_le_Ffun hU hC x (y + 1)
    have fp' := Ffun_le_Wfun_add_one hU hC x (y + 1)
    have fm := Wfun_le_Ffun hU hC x (y - 1)
    have fm' := Ffun_le_Wfun_add_one hU hC x (y - 1)
    by_cases ip : Ffun U (x, y + 1) = Wfun U x (y + 1) + 1
    · by_cases im : Ffun U (x, y - 1) = Wfun U x (y - 1) + 1
      · exact (not_hinc_both hU hC hE ⟨((Ffun_eq_add_one_iff hU hC x _).1 ip).2,
          ((Ffun_eq_add_one_iff hU hC x _).1 im).2⟩).elim
      · obtain ⟨t, t1, t2, -⟩ := Ffun_eq_add_one_threshold hU hC ip
        have := Wfun_vsecond_zero hU hC (x := x) (y := y) (s := t) (by omega) (by omega)
        omega
    · by_cases im : Ffun U (x, y - 1) = Wfun U x (y - 1) + 1
      · obtain ⟨t, t1, -, t2⟩ := Ffun_eq_add_one_threshold hU hC im
        have := Wfun_vsecond_zero hU hC (x := x) (y := y) (s := t + 1)
          (by simp only [add_sub_cancel_right]; omega) (by omega)
        omega
      · omega

/-- The extrema defining `m_s(x)` and `W(x,y)` exist. -/
theorem extremaExist_of_mixed : ExtremaExist U :=
  ⟨colMinSet_bddBelow hU hC, wSet_bddAbove hU hC⟩

/-- `m_s(x) = min_y (F(x,y) - s y)`. -/
theorem isLeast_colMin_F (s x : ℤ) :
    IsLeast (Set.range fun y : ℤ => Ffun U (x, y) - s * y) (colMin U s x) := by
  refine ⟨?_, ?_⟩
  · have hs := Ythr_strict hU hC s x
    -- a point of the closed threshold interval of `s` without increase
    obtain ⟨y, h1, h2, hF⟩ : ∃ y, Ythr U (s - 1) x ≤ y ∧ y ≤ Ythr U s x ∧
        Ffun U (x, y) = Wfun U x y := by
      by_cases hlen : Ythr U (s - 1) x + 2 ≤ Ythr U s x
      · refine ⟨Ythr U (s - 1) x + 1, by omega, by omega, ?_⟩
        generalize hy0 : Ythr U (s - 1) x + 1 = y0
        have := Wfun_le_Ffun hU hC x y0
        have := Ffun_le_Wfun_add_one hU hC x y0
        by_contra hne
        obtain ⟨t, t1, -, -⟩ := Ffun_eq_add_one_threshold hU hC
          (show Ffun U (x, y0) = Wfun U x y0 + 1 by omega)
        rcases lt_trichotomy t (s - 1) with h | h | h
        · have := Ythr_lt_of_lt hU hC x h; omega
        · subst h; omega
        · rcases lt_trichotomy t s with h' | h' | h'
          · omega
          · subst h'; omega
          · have := Ythr_lt_of_lt hU hC x h'; omega
      · refine ⟨Ythr U s x, by omega, le_rfl, ?_⟩
        generalize hy0 : Ythr U s x = y0
        have := Wfun_le_Ffun hU hC x y0
        have := Ffun_le_Wfun_add_one hU hC x y0
        by_contra hne
        obtain ⟨t, t1, t2, -⟩ := Ffun_eq_add_one_threshold hU hC
          (show Ffun U (x, y0) = Wfun U x y0 + 1 by omega)
        rcases lt_trichotomy t s with h | h | h
        · have := Ythr_lt_of_lt hU hC x h; omega
        · subst h; omega
        · have := Ythr_lt_of_lt hU hC x h; omega
    refine ⟨y, ?_⟩
    simp only
    rw [hF, Wfun_eq hU hC h1 h2]
    ring
  · rintro _ ⟨y, rfl⟩
    have := le_Wfun hU hC x y s
    have := Wfun_le_Ffun hU hC x y
    simp only
    omega

end Inverse

end FLatticePaper.Section9.SlopeGrid
