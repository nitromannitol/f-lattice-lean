import FLatticePaper.Section9.SlopeGrid.ChartWordNums

/-! # Normalization of the four tiles, the child and the strip (the proof of Lemma 9.3, Section 9.5)

In either chart the normalized profiles of `P, Q, H, J` are the native ones for `e = 1` and the
native ones reflected through `L₀` minus the allowed multiple `M y` for `e = -1`; the grid
function follows by `gridFun_hReflect`. The normalized profiles are admissible directly (an axis
through the origin, integral on every axis by the coprimality of the chart pair), so the
reflection is applied to them: the native grid is the reflected normalized grid, and reflecting
twice is the identity.

The child's grid of the rectangle induction is the normalized `P` read at `(x + c, y)` minus `d y`
(by `b c - a d = 1`) and the normalized `H` itself; the strip grid `J_*` is the normalized `J` of
`v` at the arguments of (args). Reflecting a standard on its width `μ u` negates its slope and
adds `μ w y`. -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper FLatticePaper.Farey Tiles.StandardClause

/-! ### Units of the two charts -/

theorem vUnit_one : vUnit 1 = 2 := rfl

theorem vUnit_two : vUnit 2 = 1 := rfl

theorem vUnit_pos {r : ℕ} (hr : r = 1 ∨ r = 2) : 0 < vUnit r := by
  rcases hr with rfl | rfl <;> decide

theorem vUnit_dvd_two {r : ℕ} (hr : r = 1 ∨ r = 2) : (vUnit r : ℤ) ∣ 2 := by
  rcases hr with rfl | rfl
  · exact dvd_refl _
  · exact one_dvd _

theorem chart_r_pos {r : ℕ} (hr : r = 1 ∨ r = 2) : 0 < r := by
  rcases hr with rfl | rfl <;> decide

/-- The exact index of an abscissa divisible by `r`. -/
theorem cast_div_r {r : ℕ} (hr : 0 < r) {x : ℤ} (h : (r : ℤ) ∣ x) :
    (((x / (r : ℤ) : ℤ)) : ℚ) = (x : ℚ) / r := by
  rw [Int.cast_div h (by exact_mod_cast hr.ne')]
  rfl

/-! ### The numbers of a chart word -/

section Nums

variable (r : ℕ) (w : Word)

theorem tileNums_z_nonneg : 0 ≤ (tileNums r w).z := by
  have h1 := odd_num_le w
  have h2 := odd_num_nonneg w
  simp only [tileNums, chartPair_fst]
  generalize chartOf r = c
  cases c <;> simp only [Chart.size] <;> omega

theorem tileNums_q_nonneg : 0 ≤ (tileNums r w).q := by
  have h1 := even_num_le w
  have h2 := even_num_nonneg w
  simp only [tileNums, chartPair_fst]
  generalize chartOf r = c
  cases c <;> simp only [Chart.size] <;> omega

theorem tileNums_e_cases : (tileNums r w).e = 1 ∨ (tileNums r w).e = -1 :=
  chartSign_eq_one_or w

theorem tileNums_e_sq : (tileNums r w).e * (tileNums r w).e = 1 := chartSign_sq w

/-- `w_a q - a w_q = e`. -/
theorem tileNums_det_a :
    (tileNums r w).wa * (tileNums r w).q - (tileNums r w).a * (tileNums r w).wq =
      (tileNums r w).e := by
  have := tileNums_det r w
  simp only [TileNums.a, TileNums.wa]
  linear_combination this

/-- `w_a h - a w_h = -e`. -/
theorem tileNums_det_ah :
    (tileNums r w).wa * (tileNums r w).h - (tileNums r w).a * (tileNums r w).wh =
      -(tileNums r w).e := by
  have := tileNums_det r w
  simp only [TileNums.a, TileNums.wa, TileNums.h, TileNums.wh]
  linear_combination -this

theorem tileNums_a_pos : 0 < (tileNums r w).a := by
  have hz := tileNums_z_nonneg r w
  have hq := tileNums_q_nonneg r w
  have hd := tileNums_det r w
  have he := tileNums_e_cases r w
  simp only [TileNums.a]
  by_contra hc
  obtain ⟨h1, h2⟩ : (tileNums r w).z = 0 ∧ (tileNums r w).q = 0 := by omega
  rw [h1, h2] at hd
  simp only [mul_zero, zero_mul, sub_zero] at hd
  rcases he with he | he <;> omega

theorem tileNums_h_pos : 0 < (tileNums r w).h := by
  have hz := tileNums_z_nonneg r w
  have ha := tileNums_a_pos r w
  simp only [TileNums.a] at ha
  simp only [TileNums.h]
  omega

theorem tileNums_coprime_a : IsCoprime (tileNums r w).a ((tileNums r w).e * (tileNums r w).wa) :=
  ⟨(tileNums r w).e * (tileNums r w).wh, -(tileNums r w).h, by
    linear_combination -(tileNums r w).e * tileNums_det_ah r w + tileNums_e_sq r w⟩

theorem tileNums_coprime_a' : IsCoprime (tileNums r w).a (tileNums r w).wa :=
  ⟨(tileNums r w).e * (tileNums r w).wh, -((tileNums r w).e * (tileNums r w).h), by
    linear_combination -(tileNums r w).e * tileNums_det_ah r w + tileNums_e_sq r w⟩

theorem tileNums_coprime_h : IsCoprime (tileNums r w).h ((tileNums r w).e * (tileNums r w).wh) :=
  ⟨-((tileNums r w).e * (tileNums r w).wa), (tileNums r w).a, by
    linear_combination -(tileNums r w).e * tileNums_det_ah r w + tileNums_e_sq r w⟩

theorem tileNums_coprime_h' : IsCoprime (tileNums r w).h (tileNums r w).wh :=
  ⟨-((tileNums r w).e * (tileNums r w).wa), (tileNums r w).e * (tileNums r w).a, by
    linear_combination -(tileNums r w).e * tileNums_det_ah r w + tileNums_e_sq r w⟩

/-- Chart one: the slope `w_q` of the even parent is even. -/
theorem tileNums_one_wq_even : (2 : ℤ) ∣ (tileNums 1 w).wq := by
  rw [tileNums_eq]
  exact (Chart.parent_pairs Chart.one w).2.2

/-- Chart one: the slope `w_a` of the odd child is odd. -/
theorem tileNums_one_wa_odd : ∃ m, (tileNums 1 w).wa = 2 * m + 1 := by
  have := fracOdd_parity w
  rw [tileNums_one_wa]
  exact ⟨((fracOdd w).den + (fracOdd w).num) / 2, by omega⟩

/-- Chart two: the size `q` of the even parent is even. -/
theorem tileNums_two_q_even : (2 : ℤ) ∣ (tileNums 2 w).q := by
  rw [tileNums_eq]
  exact (Chart.parent_pairs Chart.two w).2.1

/-- Chart two: the size `a` of the odd child is odd. -/
theorem tileNums_two_a_odd : ∃ m, (tileNums 2 w).a = 2 * m + 1 := by
  have := fracOdd_parity w
  rw [tileNums_a, chartOf_two]
  simp only [Chart.size]
  exact ⟨((fracOdd w).den - (fracOdd w).num) / 2, by omega⟩

variable {r}

theorem tileNums_r_dvd_two_a (hr : r = 1 ∨ r = 2) : (r : ℤ) ∣ 2 * (tileNums r w).a := by
  rcases hr with rfl | rfl
  · exact one_dvd _
  · exact dvd_mul_right _ _

theorem tileNums_r_dvd_h (hr : r = 1 ∨ r = 2) : (r : ℤ) ∣ (tileNums r w).h := by
  rcases hr with rfl | rfl
  · exact one_dvd _
  · simp only [TileNums.h]
    exact dvd_add (dvd_mul_right _ _) (tileNums_two_q_even w)

theorem tileNums_r_dvd_two_a_sub (hr : r = 1 ∨ r = 2) :
    (r : ℤ) ∣ 2 * (tileNums r w).a - (tileNums r w).q := by
  rcases hr with rfl | rfl
  · exact one_dvd _
  · exact dvd_sub (dvd_mul_right _ _) (tileNums_two_q_even w)

theorem tileNums_s_dvd_reflP (hr : r = 1 ∨ r = 2) : (vUnit r : ℤ) ∣ reflP (tileNums r w) := by
  rcases hr with rfl | rfl
  · exact dvd_mul_right _ _
  · exact one_dvd _

theorem tileNums_s_dvd_reflQ (hr : r = 1 ∨ r = 2) : (vUnit r : ℤ) ∣ reflQ (tileNums r w) := by
  rcases hr with rfl | rfl
  · simp only [reflQ, TileNums.wh]
    exact dvd_add (dvd_mul_right _ _) (tileNums_one_wq_even w)
  · exact one_dvd _

theorem tileNums_s_dvd_reflJ (hr : r = 1 ∨ r = 2) : (vUnit r : ℤ) ∣ reflJ (tileNums r w) := by
  rcases hr with rfl | rfl
  · simp only [reflJ]
    exact dvd_sub (dvd_mul_right _ _) (tileNums_one_wq_even w)
  · exact one_dvd _

end Nums

/-! ### Admissible profiles of a chart -/

section Admissible

variable {r : ℕ}

/-- A profile `λ x y` of a chart is admissible: the origin is on both axes, and on a row
(column) axis the value is the allowed slope times the column (row). -/
theorem admissible_xyMixed (hr : r = 1 ∨ r = 2) (lam : ℚ) :
    Admissible r (vUnit r) (xyProfile r lam 0 0 0) where
  a_pos := chart_r_pos hr
  b_pos := vUnit_pos hr
  exists_axis := ⟨0, 0, Or.inl ⟨0, by simp [Profile.hslope, xyProfile]⟩⟩
  integral := by
    rintro j i (⟨k, hk⟩ | ⟨k, hk⟩)
    · refine ⟨r * k * j, ?_⟩
      simp only [Profile.hslope, xyProfile] at hk
      simp only [Profile.eval, xyProfile]
      push_cast
      linear_combination (j : ℚ) * hk
    · refine ⟨vUnit r * k * i, ?_⟩
      simp only [Profile.vslope, xyProfile] at hk
      simp only [Profile.eval, xyProfile]
      push_cast
      linear_combination (i : ℚ) * hk

/-- The profile `(W/u) x y + y/u` (the shape of `H`) is admissible when `u, W` are coprime. -/
theorem admissible_xyH (hr : r = 1 ∨ r = 2) {u W : ℤ} (hu : u ≠ 0) (hc : IsCoprime u W)
    (lam : ℚ) (hlam : lam * u = W) :
    Admissible r (vUnit r) (xyProfile r lam (1 / (u : ℚ)) 0 0) where
  a_pos := chart_r_pos hr
  b_pos := vUnit_pos hr
  exists_axis := ⟨0, 0, Or.inl ⟨0, by simp [Profile.hslope, xyProfile]⟩⟩
  integral := by
    have hu' : (u : ℚ) ≠ 0 := by exact_mod_cast hu
    have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast (chart_r_pos hr).ne'
    rintro j i (⟨k, hk⟩ | ⟨k, hk⟩)
    · simp only [Profile.hslope, xyProfile, mul_zero, add_zero] at hk
      have hWi : W * i = u * k := by
        have : ((W * i : ℤ) : ℚ) = ((u * k : ℤ) : ℚ) := by
          push_cast
          rw [← hlam]
          have : (r : ℚ) * (lam * i) = r * k := by linear_combination hk
          have := mul_left_cancel₀ hr' this
          linear_combination (u : ℚ) * this
        exact_mod_cast this
      obtain ⟨m, rfl⟩ : u ∣ i := hc.dvd_of_dvd_mul_left ⟨k, hWi⟩
      refine ⟨r * W * m * j + m, ?_⟩
      simp only [Profile.eval, xyProfile]
      push_cast
      rw [← hlam]
      field_simp
      ring
    · refine ⟨vUnit r * k * i, ?_⟩
      simp only [Profile.vslope, xyProfile] at hk
      simp only [Profile.eval, xyProfile]
      push_cast
      linear_combination (i : ℚ) * hk

/-- The profile `(W/u) x y + x/(2u)` (the shape of `J`) is admissible when every column axis
`r W j = s u k` has `2u ∣ r j`. -/
theorem admissible_xyJ (hr : r = 1 ∨ r = 2) {u W : ℤ} (hu : u ≠ 0)
    (hdiv : ∀ j k : ℤ, (r : ℤ) * W * j = (vUnit r : ℤ) * u * k → 2 * u ∣ (r : ℤ) * j)
    (lam : ℚ) (hlam : lam * u = W) :
    Admissible r (vUnit r) (xyProfile r lam 0 (1 / (2 * (u : ℚ))) 0) where
  a_pos := chart_r_pos hr
  b_pos := vUnit_pos hr
  exists_axis := ⟨0, 0, Or.inr ⟨0, by simp [Profile.vslope, xyProfile]⟩⟩
  integral := by
    have hu' : (u : ℚ) ≠ 0 := by exact_mod_cast hu
    rintro j i (⟨k, hk⟩ | ⟨k, hk⟩)
    · refine ⟨r * k * j, ?_⟩
      simp only [Profile.hslope, xyProfile] at hk
      simp only [Profile.eval, xyProfile]
      push_cast
      linear_combination (j : ℚ) * hk
    · simp only [Profile.vslope, xyProfile, add_zero] at hk
      have hj : (r : ℤ) * W * j = (vUnit r : ℤ) * u * k := by
        have : (((r : ℤ) * W * j : ℤ) : ℚ) = (((vUnit r : ℤ) * u * k : ℤ) : ℚ) := by
          push_cast
          rw [← hlam]
          linear_combination (u : ℚ) * hk
        exact_mod_cast this
      obtain ⟨m, hm⟩ := hdiv j k hj
      refine ⟨vUnit r * k * i + m, ?_⟩
      have hm' : (r : ℚ) * j = 2 * u * m := by exact_mod_cast hm
      simp only [Profile.eval, xyProfile]
      push_cast
      have e1 : (r : ℚ) * (1 / (2 * (u : ℚ))) * j = m := by
        field_simp
        linear_combination hm'
      linear_combination (i : ℚ) * hk + e1

end Admissible


/-! ### The normalized profiles are admissible -/

section NormAdmissible

variable {r : ℕ} (hr : r = 1 ∨ r = 2)
include hr

/-- The normalized `J` of tile numbers with `a > 0` coprime to `w_a`, `w_a` odd in chart one and
`a` odd in chart two, is admissible. -/
theorem admissible_normJ_of {T : TileNums} (ha : T.a ≠ 0) (hsq : T.e * T.e = 1)
    (hc : IsCoprime T.a T.wa) (h1 : r = 1 → ∃ m, T.wa = 2 * m + 1)
    (h2 : r = 2 → ∃ m, T.a = 2 * m + 1) :
    Admissible r (vUnit r) (normJ r T) := by
  have ha' : (T.a : ℚ) ≠ 0 := by exact_mod_cast ha
  refine admissible_xyJ hr (W := T.e * T.wa) ha ?_ _ (by push_cast; field_simp)
  intro j k hjk
  rcases hr with rfl | rfl
  · -- chart one: `2a` is coprime to the odd slope `w_a`
    obtain ⟨m, hm⟩ := h1 rfl
    have h2' : IsCoprime (2 : ℤ) T.wa := ⟨-m, 1, by rw [hm]; ring⟩
    have hc' : IsCoprime (2 * T.a) T.wa := h2'.mul_left hc
    have hd : 2 * T.a ∣ T.wa * (T.e * j) := ⟨k, by
      simp only [vUnit_one, Nat.cast_one, Nat.cast_ofNat] at hjk
      linear_combination hjk⟩
    have := hc'.dvd_of_dvd_mul_left hd
    simp only [Nat.cast_one, one_mul]
    have he : j = T.e * (T.e * j) := by linear_combination -j * hsq
    rw [he]
    exact Dvd.dvd.mul_left this _
  · -- chart two: the odd size `a` is coprime to `2 w_a`
    obtain ⟨m, hm⟩ := h2 rfl
    have h2' : IsCoprime T.a 2 := ⟨1, -m, by rw [hm]; ring⟩
    have hc' : IsCoprime T.a (2 * T.wa) := h2'.mul_right hc
    have hd : T.a ∣ (2 * T.wa) * (T.e * j) := ⟨k, by
      simp only [vUnit_two, Nat.cast_one, Nat.cast_ofNat] at hjk
      linear_combination hjk⟩
    obtain ⟨n, hn⟩ := hc'.dvd_of_dvd_mul_left hd
    refine ⟨T.e * n, ?_⟩
    push_cast
    linear_combination 2 * T.e * hn - 2 * j * hsq

variable (w : Word)

theorem admissible_normP : Admissible r (vUnit r) (normP r (tileNums r w)) :=
  admissible_xyMixed hr _

theorem admissible_normQ : Admissible r (vUnit r) (normQ r (tileNums r w)) :=
  admissible_xyMixed hr _

theorem admissible_normH : Admissible r (vUnit r) (normH r (tileNums r w)) := by
  have hh := (tileNums_h_pos r w).ne'
  refine admissible_xyH hr hh (tileNums_coprime_h r w) _ ?_
  have : ((tileNums r w).h : ℚ) ≠ 0 := by exact_mod_cast hh
  push_cast
  field_simp

theorem admissible_normJ : Admissible r (vUnit r) (normJ r (tileNums r w)) :=
  admissible_normJ_of hr (tileNums_a_pos r w).ne' (tileNums_e_sq r w)
    (tileNums_coprime_a' r w) (fun h => h ▸ tileNums_one_wa_odd w)
    (fun h => h ▸ tileNums_two_a_odd w)

end NormAdmissible

/-! ### Normalization of the four tiles -/

/-- Reflecting twice through the same `n` with opposite multiples is the identity. -/
theorem hReflectGrid_hReflectGrid (U : ℤ → ℤ → ℤ) (n α : ℤ) :
    hReflectGrid (hReflectGrid U n α 0 0) n (-α) 0 0 = U := by
  funext j i
  simp only [hReflectGrid, sub_sub_cancel]
  ring

/-- The reflection step of the normalization: if the native profile is the normalized one
reflected through `n` plus `M y`, the normalized grid is the native grid reflected through `n`
minus `M y`. -/
theorem chartGrid_norm_of_native {r : ℕ} {L M : Profile} (hL : Admissible r (vUnit r) L)
    {n m : ℤ} (hm : (vUnit r : ℤ) ∣ m) (h : M = L.hReflect n m 0 0) :
    chartGrid r L = hReflectGrid (chartGrid r M) n (-m) 0 0 := by
  rw [h, chartGrid, chartGrid, gridFun_hReflect hL hm (dvd_zero _), hReflectGrid_hReflectGrid]

section NormLinks

variable {r : ℕ} (hr : r = 1 ∨ r = 2)
include hr

theorem normLinkP_of {T : TileNums} (ha : T.a ≠ 0) (he : T.e = 1 ∨ T.e = -1)
    (h2a : (r : ℤ) ∣ 2 * T.a) (hs : (vUnit r : ℤ) ∣ reflP T) :
    chartGrid r (normP r T) =
      if T.e = 1 then chartGrid r (nativeP r T)
      else hReflectGrid (chartGrid r (nativeP r T)) (lZeroP T / r) (-reflP T) 0 0 := by
  have ha' : (T.a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast (chart_r_pos hr).ne'
  split_ifs with h1
  · simp only [normP, nativeP, h1, Int.cast_one, one_mul]
  · have he' := he.resolve_left h1
    refine chartGrid_norm_of_native (admissible_xyMixed hr _) hs ?_
    simp only [nativeP, xyProfile, Profile.hReflect, he', reflP, lZeroP,
      Profile.mk.injEq]
    rw [cast_div_r (chart_r_pos hr) h2a]
    push_cast
    refine ⟨by ring, ?_, by ring, by ring⟩
    field_simp
    ring

theorem normLinkQ_of {T : TileNums} (hh : T.h ≠ 0) (he : T.e = 1 ∨ T.e = -1)
    (hrh : (r : ℤ) ∣ T.h) (hs : (vUnit r : ℤ) ∣ reflQ T) :
    chartGrid r (normQ r T) =
      if T.e = 1 then chartGrid r (nativeQ r T)
      else hReflectGrid (chartGrid r (nativeQ r T)) (lZeroQ T / r) (-reflQ T) 0 0 := by
  have hh' : (T.h : ℚ) ≠ 0 := by exact_mod_cast hh
  have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast (chart_r_pos hr).ne'
  split_ifs with h1
  · simp only [normQ, nativeQ, h1, Int.cast_one, one_mul]
  · have he' := he.resolve_left h1
    refine chartGrid_norm_of_native (admissible_xyMixed hr _) hs ?_
    simp only [nativeQ, xyProfile, Profile.hReflect, he', reflQ, lZeroQ,
      Profile.mk.injEq]
    rw [cast_div_r (chart_r_pos hr) hrh]
    push_cast
    refine ⟨by ring, ?_, by ring, by ring⟩
    field_simp
    ring

theorem normLinkH_of {T : TileNums} (hh : T.h ≠ 0) (he : T.e = 1 ∨ T.e = -1)
    (hrh : (r : ℤ) ∣ T.h) (hs : (vUnit r : ℤ) ∣ reflQ T)
    (hadm : Admissible r (vUnit r) (normH r T)) :
    chartGrid r (normH r T) =
      if T.e = 1 then chartGrid r (nativeH r T)
      else hReflectGrid (chartGrid r (nativeH r T)) (lZeroQ T / r) (-reflQ T) 0 0 := by
  have hh' : (T.h : ℚ) ≠ 0 := by exact_mod_cast hh
  have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast (chart_r_pos hr).ne'
  split_ifs with h1
  · simp only [normH, nativeH, h1, Int.cast_one, one_mul]
  · have he' := he.resolve_left h1
    refine chartGrid_norm_of_native hadm hs ?_
    simp only [normH, nativeH, xyProfile, Profile.hReflect, he', reflQ, lZeroQ,
      Profile.mk.injEq]
    rw [cast_div_r (chart_r_pos hr) hrh]
    push_cast
    refine ⟨by ring, ?_, by ring, by ring⟩
    field_simp
    ring

theorem normLinkJ_of {T : TileNums} (ha : T.a ≠ 0) (he : T.e = 1 ∨ T.e = -1)
    (hdet : T.wa * T.q - T.a * T.wq = T.e)
    (hrq : (r : ℤ) ∣ 2 * T.a - T.q) (hs : (vUnit r : ℤ) ∣ reflJ T)
    (hadm : Admissible r (vUnit r) (normJ r T)) :
    chartGrid r (normJ r T) =
      if T.e = 1 then chartGrid r (nativeJ r T)
      else hReflectGrid (chartGrid r (nativeJ r T)) (lZeroJ T / r) (-reflJ T) 0 0 := by
  have ha' : (T.a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast (chart_r_pos hr).ne'
  split_ifs with h1
  · simp only [normJ, nativeJ, h1, Int.cast_one, one_mul, if_true]
  · have he' := he.resolve_left h1
    rw [he'] at hdet
    have hdet' : (T.wa : ℚ) * T.q - T.a * T.wq = -1 := by exact_mod_cast hdet
    refine chartGrid_norm_of_native hadm hs ?_
    rw [nativeJ, if_neg h1]
    simp only [normJ, xyProfile, Profile.hReflect, he', reflJ, lZeroJ, Profile.mk.injEq]
    rw [cast_div_r (chart_r_pos hr) hrq]
    push_cast
    refine ⟨by ring, ?_, by ring, ?_⟩
    · field_simp
      linear_combination -hdet'
    · field_simp
      ring

variable (w : Word)

/-- **Normalization of `P`** (the proof of Lemma 9.3): for `e = -1` the native grid reflected through
`2a` minus `2 w y`. -/
theorem normLinkP : NormLinkP r w :=
  normLinkP_of hr (tileNums_a_pos r w).ne' (tileNums_e_cases r w) (tileNums_r_dvd_two_a w hr)
    (tileNums_s_dvd_reflP w hr)

/-- **Normalization of `Q`**: for `e = -1` the native grid reflected through `h` minus
`w y`. -/
theorem normLinkQ : NormLinkQ r w :=
  normLinkQ_of hr (tileNums_h_pos r w).ne' (tileNums_e_cases r w) (tileNums_r_dvd_h w hr)
    (tileNums_s_dvd_reflQ w hr)

/-- **Normalization of `H`**: for `e = -1` the native grid reflected through `h` minus
`w y`. -/
theorem normLinkH : NormLinkH r w :=
  normLinkH_of hr (tileNums_h_pos r w).ne' (tileNums_e_cases r w) (tileNums_r_dvd_h w hr)
    (tileNums_s_dvd_reflQ w hr) (admissible_normH hr w)

/-- **Normalization of `J`**: for `e = -1` the native grid reflected through `2a - q` minus
`(2 w - f) y` (the proof of Lemma 9.3), using `w_a q - a w_q = e`. -/
theorem normLinkJ : NormLinkJ r w :=
  normLinkJ_of hr (tileNums_a_pos r w).ne' (tileNums_e_cases r w) (tileNums_det_a r w)
    (tileNums_r_dvd_two_a_sub w hr) (tileNums_s_dvd_reflJ w hr) (admissible_normJ hr w)

end NormLinks

/-! ### The child and the strip -/

section ChildOf

variable {r : ℕ} (hr : r = 1 ∨ r = 2) {D : RectData} {T : TileNums}
include hr

theorem childLinkP_of (hrD : D.r = r) (hhT : D.h = T.a) (hell : D.ell = T.e * T.wa)
    (hcd : D.ell * D.c - D.d * D.h = 1) (hc : (r : ℤ) ∣ D.c) (hd : (vUnit r : ℤ) ∣ D.d)
    (ha : T.a ≠ 0) (j i : ℤ) :
    D.childGrid j i = chartGrid r (normP r T) (j + D.ix D.c) i - D.d * i := by
  have hh : (T.a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast (chart_r_pos hr).ne'
  have hprof : D.childProfile = (normP r T).shift (-(D.ix D.c)) 0 (-D.d) 0 0 := by
    rw [hhT, hell] at hcd
    have hcd' : ((T.e : ℚ) * T.wa) * D.c - D.d * T.a = 1 := by exact_mod_cast hcd
    simp only [RectData.childProfile, normP, xyProfile, Profile.shift, Profile.mk.injEq,
      RectData.ix, hrD, hhT, hell]
    push_cast
    rw [cast_div_r (chart_r_pos hr) hc]
    refine ⟨rfl, ?_, by ring, by ring⟩
    field_simp
    linear_combination -hcd'
  have hadm : Admissible r (vUnit r) (normP r T) := admissible_xyMixed hr _
  rw [RectData.childGrid, hrD, hprof, chartGrid,
    gridFun_shift hadm (dvd_neg.mpr hd) (dvd_zero _)]
  simp only [shiftGrid, sub_neg_eq_add, sub_zero, add_zero]
  rw [chartGrid]
  ring

theorem argsLink_of {one : Bool} (hrD : D.r = r) (hone : D.one = one) (hDa : D.a = T.a)
    (hDq : D.q = T.q) (hb : D.b = (if one then -1 else 1) * (T.e * T.wa))
    (hdet : D.b * D.g - D.a * D.f = 1) (ha : T.a ≠ 0) (h2a : (r : ℤ) ∣ 2 * D.a)
    (hadm : Admissible r (vUnit r) (normJ r T)) (j i : ℤ) :
    D.starGrid j i =
      if one then chartGrid r (normJ r T) (D.ix (2 * D.a) - j) (i - D.a) +
          D.b * ((r : ℤ) * j) + 2 * D.b * (i - D.a) - 1
      else chartGrid r (normJ r T) j (i - D.q) + D.f * ((r : ℤ) * j) := by
  have ha' : (T.a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast (chart_r_pos hr).ne'
  cases one
  · -- `δ = 2`: `g = q`
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hb ⊢
    have hg : D.g = D.q := by simp only [RectData.g, hone, Bool.false_eq_true, ↓reduceIte]
    rw [hg] at hdet
    have hprof : D.starProfile = (normJ r T).shift 0 D.q 0 (D.f * r) 0 := by
      have hdet' : (D.b : ℚ) * D.q - D.a * D.f = 1 := by exact_mod_cast hdet
      rw [hDa, hDq, hb] at hdet'
      push_cast at hdet'
      simp only [RectData.starProfile, normJ, xyProfile, Profile.shift, Profile.mk.injEq,
        hrD, hDa, hDq, hb]
      push_cast
      refine ⟨rfl, by ring, ?_, by ring⟩
      field_simp
      linear_combination 2 * hdet'
    rw [RectData.starGrid, hrD, hprof, chartGrid,
      gridFun_shift hadm (dvd_zero _) (dvd_mul_left _ _)]
    simp only [shiftGrid, sub_zero, zero_mul, add_zero]
    rw [chartGrid]
    ring
  · -- `δ = 1`: the reflection through `2a`
    simp only [↓reduceIte] at hb ⊢
    have hprof : D.starProfile = ((normJ r T).shift 0 D.a 0 0 0).hReflect (D.ix (2 * D.a))
        (2 * D.b) (D.b * r) (-(2 * D.a * D.b) - 1) := by
      have h2a' := h2a
      rw [hDa] at h2a'
      simp only [RectData.starProfile, normJ, xyProfile, Profile.shift, Profile.hReflect,
        Profile.mk.injEq, RectData.ix, hrD, hDa, hb]
      rw [cast_div_r (chart_r_pos hr) h2a']
      push_cast
      refine ⟨by ring, ?_, ?_, ?_⟩
      · field_simp
        ring
      · field_simp
        ring
      · field_simp
        ring
    rw [RectData.starGrid, hrD, hprof, chartGrid,
      gridFun_hReflect (admissible_shift hadm (dvd_zero _) (dvd_zero _))
        (dvd_mul_of_dvd_left (vUnit_dvd_two hr) _) (dvd_mul_left _ _),
      gridFun_shift hadm (dvd_zero _) (dvd_zero _)]
    simp only [hReflectGrid, shiftGrid, sub_zero, zero_mul, add_zero]
    rw [chartGrid, RectData.ix, hrD]
    ring

end ChildOf

section Child

variable (v : Word) (one : Bool) (N : ℕ)

/-- Chart two: the size `c` of the even parent of `v δ 3^N` is even. -/
theorem rectData_r_dvd_c {r : ℕ} (hr : r = 1 ∨ r = 2) (eps : ℕ) :
    (r : ℤ) ∣ (rectData r v one N eps).c := by
  rcases hr with rfl | rfl
  · exact one_dvd _
  · obtain ⟨_, ⟨m, hm⟩, _⟩ := rectData_chart_two (v := v) (one := one) (N := N) (eps := eps)
    have hg : (2 : ℤ) ∣ (rectData 2 v one N eps).g := by
      simp only [RectData.g, RectData.a, rectData_one]
      cases one
      · exact ⟨m, by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hm]; ring⟩
      · exact ⟨(rectData 2 v true N eps).z + m, by simp only [↓reduceIte]; rw [hm]; ring⟩
    simp only [RectData.c, Nat.cast_ofNat]
    exact dvd_add hg (by rw [mul_assoc]; exact dvd_mul_right _ _)

/-- Chart one: `d` is even. -/
theorem rectData_s_dvd_d {r : ℕ} (hr : r = 1 ∨ r = 2) (eps : ℕ) :
    (vUnit r : ℤ) ∣ (rectData r v one N eps).d := by
  rcases hr with rfl | rfl
  · obtain ⟨_, ⟨m, hm⟩, _⟩ := rectData_chart_one (v := v) (one := one) (N := N) (eps := eps)
    simp only [RectData.d, vUnit_one, Nat.cast_ofNat]
    exact dvd_add ⟨m, by rw [hm]; ring⟩ (by rw [mul_assoc]; exact dvd_mul_right _ _)
  · exact one_dvd _

/-- `ℓ c - d h = 1` for `ε = 0`: `b c - a d = b g - a f = 1`. -/
theorem rectData_ell_c_zero {r : ℕ} :
    (rectData r v one N 0).ell * (rectData r v one N 0).c -
      (rectData r v one N 0).d * (rectData r v one N 0).h = 1 := by
  have hdet := rectData_det r v one N 0
  simp only [RectData.ell, RectData.c, RectData.d, RectData.h, RectData.t, rectData_eps,
    rectData_N] at hdet ⊢
  push_cast
  linear_combination hdet

/-- **The child of `P`** (Section 9.5): the child's grid is the normalized `P` of the chart
word read at `(x + c, y)` minus `d y`, by `b c - a d = 1`. -/
theorem childLinkP {r : ℕ} (hr : r = 1 ∨ r = 2) : ChildLinkP r v one N :=
  childLinkP_of hr rfl (rectData_h_zero r v one N) (rectData_ell_zero r v one N)
    (rectData_ell_c_zero v one N) (rectData_r_dvd_c v one N hr 0)
    (rectData_s_dvd_d v one N hr 0) (tileNums_a_pos r _).ne'

/-- **The child of `H`** (Section 9.5): the child's grid is the normalized `H` of the chart
word. -/
theorem childLinkH (r : ℕ) : ChildLinkH r v one N := by
  dsimp only [ChildLinkH]
  rw [RectData.childGrid, rectData_r]
  congr 1
  simp only [RectData.childProfile, normH, rectData_h_one, rectData_ell_one]
  push_cast
  rfl

/-- `b = ∓ e_v w_a(v)`: the signed slope of the odd parent at `v δ` is the slope of the odd
child of `v` with the sign of `v δ 3^N` (negated sign of `v` for `δ = 1`). -/
theorem rectData_b_origin (r : ℕ) (eps : ℕ) :
    (rectData r v one N eps).b =
      (if one then -1 else 1) * ((tileNums r v).e * (tileNums r v).wa) := by
  simp only [RectData.b, rectData_γ, rectData_φ, chartSign_donorWord, TileNums.wa,
    tileNums, chartPair_snd]
  ring

/-- **The strip** (Section 9.5): `J_*` is the normalized `J` of `v` (with the sign of `v`) at
`(2a - x, y - a)` plus `b x + 2b (y - a) - 1` for `δ = 1`, at `(x, y - q)` plus `f x` for
`δ = 2`. -/
theorem argsLink {r : ℕ} (hr : r = 1 ∨ r = 2) (eps : ℕ) : ArgsLink r v one N eps :=
  argsLink_of hr rfl rfl rfl rfl (rectData_b_origin v one N r eps)
    (rectData_det r v one N eps)
    (tileNums_a_pos r v).ne' (tileNums_r_dvd_two_a v hr) (admissible_normJ hr v)

end Child

/-! ### Reflection of a standard -/

/-- **Reflection of a standard** (Section 9.5): reflecting `R_{u,w}` on the width `μ u`
negates the slope and adds `μ w y`, when `r ∣ μ u` and the multiple `μ w` is allowed. -/
theorem stdReflect {r : ℕ} (hr : r = 1 ∨ r = 2) {u w μ : ℤ} (hu : u ≠ 0)
    (hμu : (r : ℤ) ∣ μ * u) (hμw : (vUnit r : ℤ) ∣ μ * w) : StdReflect r u w μ := by
  have hu' : (u : ℚ) ≠ 0 := by exact_mod_cast hu
  have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast (chart_r_pos hr).ne'
  have hprof : stdProfile r u (-w) = (stdProfile r u w).hReflect (μ * u / r) (-(μ * w)) 0 0 := by
    simp only [stdProfile, xyProfile, Profile.hReflect, Profile.mk.injEq]
    rw [cast_div_r (chart_r_pos hr) hμu]
    push_cast
    refine ⟨by ring, ?_, by ring, by ring⟩
    field_simp
    ring
  have hadm : Admissible r (vUnit r) (stdProfile r u w) := admissible_xyMixed hr _
  intro j i
  rw [stdGrid, hprof, chartGrid, gridFun_hReflect hadm (dvd_neg.mpr hμw) (dvd_zero _)]
  simp only [hReflectGrid, add_zero]
  rw [stdGrid, chartGrid]
  ring

/-! ### The links of a chart word -/

/-- The links of card B1a at a chart word: normalization of the four tiles, and at every
decomposition `w = v δ 3^N` the child of `P` and of `H` and the strip. -/
theorem normLinks_of_chartWord {r : ℕ} {w : Word} (hw : IsChartWord r w) :
    NormLinkP r w ∧ NormLinkQ r w ∧ NormLinkH r w ∧ NormLinkJ r w ∧
      ∀ v one N, w = donorWord v one N →
        ChildLinkP r v one N ∧ ChildLinkH r v one N ∧ ∀ eps ≤ 1, ArgsLink r v one N eps :=
  have hr := hw.r_cases
  ⟨normLinkP hr w, normLinkQ hr w, normLinkH hr w, normLinkJ hr w,
    fun v one N _ => ⟨childLinkP v one N hr, childLinkH v one N r,
      fun eps _ => argsLink v one N hr eps⟩⟩

/-- The links of card B1a in both charts at every physical word, in the quantifiers of
`LinksStatement`. -/
theorem normLinks_physical {w : Word} (hw : IsChartWord 1 w) :
    (NormLinkP 1 w ∧ NormLinkQ 1 w ∧ NormLinkH 1 w ∧ NormLinkJ 1 w ∧
      ∀ v one N, w = donorWord v one N →
        ChildLinkP 1 v one N ∧ ChildLinkH 1 v one N ∧ ∀ eps ≤ 1, ArgsLink 1 v one N eps) ∧
    (NormLinkP 2 (Tiles.Standard.swapW w) ∧ NormLinkQ 2 (Tiles.Standard.swapW w) ∧
      NormLinkH 2 (Tiles.Standard.swapW w) ∧ NormLinkJ 2 (Tiles.Standard.swapW w) ∧
      ∀ v one N, Tiles.Standard.swapW w = donorWord v one N →
        ChildLinkP 2 v one N ∧ ChildLinkH 2 v one N ∧ ∀ eps ≤ 1, ArgsLink 2 v one N eps) :=
  ⟨normLinks_of_chartWord hw, normLinks_of_chartWord ((isChartWord_two_swapW w).2 hw)⟩

end FLatticePaper.Section9.SlopeGrid
