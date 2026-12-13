import FLatticePaper.Section9.SlopeGrid.ChartRect

/-! # The explicit readings of the rectangle rule (Section 9.5)

For the numbers `RectData` of a nonbase chart word, with `Valid`:

* the child, strip and standard profiles are admissible;
* the frames: each lower standard equals its profile on the four sides of its rectangle;
* `R_{a,b}` has the period `2a` with increment `2 b y`;
* the strip rows: `J_*(x, g) = f x + ⌊x / 2a⌋`, `J_*(x, a) = b x - ⌈x / 2a⌉` on `0 ≤ x ≤ 2a`,
  and `J_*(g, y) = f y` between the two heights (`q > 0`);
* the two columns `x = 0, 2` for `q = 0`;
* the opposite relation `U(2a - x, h - y) = U(x, y) - ℓ x - 2 b y + 2 a ℓ + 1` for `J_*` and the
  child's grid. -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper

/-! ### Grids of admissible profiles -/

private theorem vUnit_pos {r : ℕ} (hr : r = 1 ∨ r = 2) : 0 < vUnit r := by
  rcases hr with rfl | rfl <;> decide

private theorem vUnit_dvd_two {r : ℕ} (hr : r = 1 ∨ r = 2) : ((vUnit r : ℕ) : ℤ) ∣ 2 := by
  rcases hr with rfl | rfl <;> decide

theorem r_pos_of {r : ℕ} (hr : r = 1 ∨ r = 2) : 0 < r := by
  rcases hr with rfl | rfl <;> decide

/-- A grid of an admissible profile equals the profile on its axes. -/
theorem chartGrid_axis {r : ℕ} {L : Profile} (h : Admissible r (vUnit r) L) {j i : ℤ}
    (hax : OnAxis r (vUnit r) L j i) : (chartGrid r L j i : ℚ) = L.eval j i :=
  (gridFun_spec h).2.1 j i hax

/-- A grid of an admissible profile lies below the profile. -/
theorem chartGrid_le {r : ℕ} {L : Profile} (h : Admissible r (vUnit r) L) (j i : ℤ) :
    (chartGrid r L j i : ℚ) ≤ L.eval j i :=
  isGridFun_le h (gridFun_spec h) j i

/-- The horizontal difference bounds of a grid. -/
theorem chartGrid_hstep {r : ℕ} {L : Profile} (h : Admissible r (vUnit r) L) (j i : ℤ) :
    aFloor r (L.hslope i) ≤ chartGrid r L (j + 1) i - chartGrid r L j i ∧
      chartGrid r L (j + 1) i - chartGrid r L j i ≤ aCeil r (L.hslope i) :=
  (gridFun_spec h).1.1.1 j i

/-- The vertical difference bounds of a grid. -/
theorem chartGrid_vstep {r : ℕ} {L : Profile} (h : Admissible r (vUnit r) L) (j i : ℤ) :
    aFloor (vUnit r) (L.vslope j) ≤ chartGrid r L j (i + 1) - chartGrid r L j i ∧
      chartGrid r L j (i + 1) - chartGrid r L j i ≤ aCeil (vUnit r) (L.vslope j) :=
  (gridFun_spec h).1.1.2 j i

/-- Summing lower bounds of the forward differences. -/
theorem le_of_step_ge {F : ℤ → ℤ} {m j0 : ℤ} (hF : ∀ j, m ≤ F (j + 1) - F j) (n : ℕ) :
    F j0 + m * n ≤ F (j0 + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := hF (j0 + n)
    push_cast
    rw [← add_assoc]
    linarith

/-- A profile `λ i j` without other terms is admissible. -/
theorem admissible_of_lam {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {L : Profile} (hs : L.sig = 0)
    (ht : L.tau = 0) (hk : L.kap = 0) : Admissible a b L where
  a_pos := ha
  b_pos := hb
  exists_axis := ⟨0, 0, Or.inl ⟨0, by simp [Profile.hslope, ht]⟩⟩
  integral := by
    intro j i hax
    rcases hax with ⟨k, hk'⟩ | ⟨k, hk'⟩
    · refine ⟨a * k * j, ?_⟩
      simp only [Profile.hslope, ht, add_zero] at hk'
      simp only [Profile.eval, hs, ht, hk]; push_cast
      linear_combination (j : ℚ) * hk'
    · refine ⟨b * k * i, ?_⟩
      simp only [Profile.vslope, hs, add_zero] at hk'
      simp only [Profile.eval, hs, ht, hk]; push_cast
      linear_combination (i : ℚ) * hk'

private theorem admissible_std {r : ℕ} (hr : r = 1 ∨ r = 2) (u w : ℤ) :
    Admissible r (vUnit r) (stdProfile r u w) :=
  admissible_of_lam (r_pos_of hr) (vUnit_pos hr) rfl (by simp [stdProfile, xyProfile]) rfl

theorem stdProfile_eval (r : ℕ) (u w j i : ℤ) :
    (stdProfile r u w).eval j i = (w : ℚ) / u * ((r : ℚ) * j) * i := by
  simp only [stdProfile, xyProfile_eval]; ring

/-- A standard equals its profile on its axes. -/
theorem stdGrid_axis {r : ℕ} (hr : r = 1 ∨ r = 2) (u w : ℤ) {j i : ℤ}
    (hax : OnAxis r (vUnit r) (stdProfile r u w) j i) :
    (stdGrid r u w j i : ℚ) = (w : ℚ) / u * ((r : ℚ) * j) * i := by
  rw [← stdProfile_eval]; exact chartGrid_axis (admissible_std hr u w) hax

/-- A standard vanishes on the column `x = 0`. -/
theorem stdGrid_zero {r : ℕ} (hr : r = 1 ∨ r = 2) (u w i : ℤ) : stdGrid r u w 0 i = 0 := by
  have := stdGrid_axis hr u w (j := 0) (i := i)
    (Or.inr ⟨0, by simp [Profile.vslope, stdProfile, xyProfile]⟩)
  exact_mod_cast (by simpa using this)

/-- A standard equals its profile on a column whose slope is allowed. -/
theorem stdGrid_col {r : ℕ} (hr : r = 1 ∨ r = 2) (u w j : ℤ) {k : ℤ}
    (hk : (w : ℚ) / u * ((r : ℚ) * j) = (vUnit r : ℚ) * k) (i : ℤ) :
    (stdGrid r u w j i : ℚ) = (w : ℚ) / u * ((r : ℚ) * j) * i :=
  stdGrid_axis hr u w (Or.inr ⟨k, by
    simp only [Profile.vslope, stdProfile, xyProfile, add_zero]; rw [← hk]; ring⟩)

/-- The frame of a standard, when the slope on the right side is allowed. -/
theorem stdFrame_of {r : ℕ} (hr : r = 1 ∨ r = 2) {u w W : ℤ} (hu : (u : ℚ) ≠ 0) {k : ℤ}
    (hW : (w : ℚ) / u * W = (vUnit r : ℚ) * k) : StdFrame r u w W := by
  intro j i hji
  apply stdGrid_axis hr
  rcases hji with h | h | h | h
  · refine Or.inr ⟨0, ?_⟩
    have h' : (r : ℚ) * j = 0 := by exact_mod_cast h
    simp only [Profile.vslope, stdProfile, xyProfile, add_zero]
    linear_combination (w : ℚ) / u * h'
  · refine Or.inr ⟨k, ?_⟩
    have h' : (r : ℚ) * j = W := by exact_mod_cast h
    simp only [Profile.vslope, stdProfile, xyProfile, add_zero]
    linear_combination (w : ℚ) / u * h' + hW
  · refine Or.inl ⟨0, ?_⟩
    simp [Profile.hslope, stdProfile, xyProfile, h]
  · refine Or.inl ⟨w, ?_⟩
    simp only [Profile.hslope, stdProfile, xyProfile, h, mul_zero, add_zero]
    field_simp

/-! ### The numbers -/

namespace RectData

variable {D : RectData}

private theorem Valid.a_pos (hD : D.Valid) : 0 < D.a := by
  have hz := hD.z_nonneg; have hq := hD.q_nonneg
  unfold a
  rcases (show 0 < D.z + D.q ∨ D.z + D.q = 0 by omega) with h | h
  · exact h
  · have hz0 : D.z = 0 := by omega
    have := (hD.z_zero hz0).2; omega

private theorem Valid.g_nonneg (hD : D.Valid) : 0 ≤ D.g := by
  have := hD.a_pos; have := hD.z_nonneg; have := hD.q_nonneg
  unfold g; split <;> omega

private theorem Valid.h_pos (hD : D.Valid) : 0 < D.h := by
  have := hD.a_pos; have := hD.g_nonneg
  unfold h; nlinarith

private theorem Valid.c_pos (hD : D.Valid) : 0 < D.c := by
  have := hD.a_pos; have := hD.g_nonneg
  unfold c
  rcases (show 0 < D.g ∨ D.g = 0 by omega) with h | h
  · positivity
  · have := hD.g_zero h; rw [h]; positivity

theorem Valid.det_h (hD : D.Valid) : D.b * D.h - D.a * D.ell = 1 := by
  have := hD.det; unfold h ell; linear_combination this

theorem Valid.det_c (hD : D.Valid) : D.b * D.c - D.a * D.d = 1 := by
  have := hD.det; unfold c d; linear_combination this

theorem Valid.r_dvd_two_a (hD : D.Valid) : (D.r : ℤ) ∣ 2 * D.a := by
  rcases hD.r_cases with h | h <;> rw [h] <;> simp

private theorem Valid.r_mul_ix (_hD : D.Valid) {x : ℤ}
    (hx : (D.r : ℤ) ∣ x) : (D.r : ℤ) * D.ix x = x :=
  Int.mul_ediv_cancel' hx

theorem Valid.r_mul_ix_two_a (hD : D.Valid) : (D.r : ℤ) * D.ix (2 * D.a) = 2 * D.a :=
  hD.r_mul_ix hD.r_dvd_two_a

theorem Valid.s_dvd_d (hD : D.Valid) : ((vUnit D.r : ℕ) : ℤ) ∣ D.d := by
  unfold d
  exact dvd_add hD.s_dvd_f (Dvd.dvd.mul_right (Dvd.dvd.mul_right (vUnit_dvd_two hD.r_cases) _) _)

theorem Valid.s_dvd_two_b (hD : D.Valid) : ((vUnit D.r : ℕ) : ℤ) ∣ 2 * D.b :=
  Dvd.dvd.mul_right (vUnit_dvd_two hD.r_cases) _

/-- `2a` divides `x` when `(b / a) x` is an allowed vertical slope. -/
theorem Valid.two_a_dvd (hD : D.Valid) {j k : ℤ}
    (hk : (D.r : ℤ) * D.b * j = (vUnit D.r : ℤ) * k * D.a) : ∃ m, (D.r : ℤ) * j = 2 * D.a * m := by
  have ha := hD.a_pos
  have hdet := hD.det
  obtain ⟨m0, hm0⟩ : ∃ m0, (D.r : ℤ) * j = D.a * m0 :=
    ⟨D.g * ((vUnit D.r : ℤ) * k) - D.f * (D.r * j), by
      linear_combination (-((D.r : ℤ) * j)) * hdet + D.g * hk⟩
  suffices hm : Even m0 by
    obtain ⟨m, hm⟩ := hm
    exact ⟨m, by rw [hm0, hm]; ring⟩
  rcases hD.r_cases with hr | hr
  · have hb := (hD.chart_one hr).1
    have hs : ((vUnit D.r : ℕ) : ℤ) = 2 := by rw [hr]; rfl
    have hr' : (D.r : ℤ) = 1 := by rw [hr]; rfl
    rw [hs, hr'] at hk; rw [hr'] at hm0
    have h2 : D.b * m0 * D.a = 2 * k * D.a := by linear_combination hk - D.b * hm0
    have h3 : D.b * m0 = 2 * k := mul_right_cancel₀ (ne_of_gt ha) h2
    have : Even (D.b * m0) := ⟨k, by rw [h3]; ring⟩
    rcases Int.even_mul.mp this with h | h
    · exact absurd h (Int.not_even_iff_odd.mpr hb)
    · exact h
  · have haodd := (hD.chart_two hr).1
    have hr' : (D.r : ℤ) = 2 := by rw [hr]; rfl
    rw [hr'] at hm0
    have : Even (D.a * m0) := ⟨j, by linarith⟩
    rcases Int.even_mul.mp this with h | h
    · exact absurd h (Int.not_even_iff_odd.mpr haodd)
    · exact h

/-! ### Admissibility -/

theorem Valid.admissible_child (hD : D.Valid) : Admissible D.r D.s D.childProfile := by
  have hr := hD.r_cases
  have hh : (D.h : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hD.h_pos)
  have hdet : (D.b : ℚ) * D.h - D.a * D.ell = 1 := by exact_mod_cast hD.det_h
  have hr0 : (D.r : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (r_pos_of hr))
  refine ⟨r_pos_of hr, vUnit_pos hr, ⟨0, 0, Or.inl ⟨0, by
    simp [Profile.hslope, childProfile, xyProfile]⟩⟩, ?_⟩
  intro j i hax
  rcases hax with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨D.r * k * j + D.b * i - D.a * k, ?_⟩
    simp only [Profile.hslope, childProfile, xyProfile, mul_zero, add_zero] at hk
    have e1 : (D.h : ℚ) * (D.h : ℚ)⁻¹ = 1 := mul_inv_cancel₀ hh
    have h2 : (D.ell : ℚ) * (D.h : ℚ)⁻¹ * i = k :=
      mul_left_cancel₀ hr0 (by rw [← hk]; ring)
    simp only [Profile.eval, childProfile, xyProfile, mul_zero, add_zero]
    push_cast
    linear_combination (j : ℚ) * hk + (-(i : ℚ) * (D.h : ℚ)⁻¹) * hdet + ((D.b : ℚ) * i) * e1 -
      (D.a : ℚ) * h2
  · refine ⟨vUnit D.r * k * i, ?_⟩
    simp only [Profile.vslope, childProfile, xyProfile, RectData.s] at hk
    simp only [Profile.eval, childProfile, xyProfile, mul_zero, add_zero]
    push_cast
    linear_combination (i : ℚ) * hk

private theorem Valid.admissible_star (hD : D.Valid) : Admissible D.r D.s D.starProfile := by
  have hr := hD.r_cases
  have ha : (D.a : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hD.a_pos)
  refine ⟨r_pos_of hr, vUnit_pos hr, ⟨0, 0, Or.inr ⟨0, by
    simp [Profile.vslope, starProfile, xyProfile]⟩⟩, ?_⟩
  intro j i hax
  rcases hax with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨D.r * k * j, ?_⟩
    simp only [Profile.hslope, starProfile, xyProfile] at hk
    simp only [Profile.eval, starProfile, xyProfile, add_zero]
    push_cast
    linear_combination (j : ℚ) * hk
  · simp only [Profile.vslope, starProfile, xyProfile, add_zero, RectData.s] at hk
    have e1 : (D.a : ℚ) * (D.a : ℚ)⁻¹ = 1 := mul_inv_cancel₀ ha
    have hz : (D.r : ℤ) * D.b * j = (vUnit D.r : ℤ) * k * D.a := by
      have : (D.r : ℚ) * D.b * j = (vUnit D.r : ℚ) * k * D.a := by
        linear_combination (D.a : ℚ) * hk - ((D.r : ℚ) * D.b * j) * e1
      exact_mod_cast this
    obtain ⟨m, hm⟩ := hD.two_a_dvd hz
    have hm' : (D.r : ℚ) * j = 2 * D.a * m := by exact_mod_cast hm
    refine ⟨vUnit D.r * k * i - m, ?_⟩
    simp only [Profile.eval, starProfile, xyProfile, add_zero]
    push_cast
    linear_combination (i : ℚ) * hk - (1 / 2 * (D.a : ℚ)⁻¹) * hm' + (-(m : ℚ)) * e1

theorem Valid.profilesAdmissible (hD : D.Valid) : D.ProfilesAdmissible :=
  ⟨hD.admissible_child, hD.admissible_star, admissible_std hD.r_cases _ _,
    admissible_std hD.r_cases _ _, fun _ => admissible_std hD.r_cases _ _⟩

/-! ### Frames, the period of `R_{a,b}`, the opposite relations -/

theorem Valid.frames (hD : D.Valid) : D.Frames := by
  have hr := hD.r_cases
  have ha : (D.a : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hD.a_pos)
  have hc : (D.c : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hD.c_pos)
  refine ⟨fun hg => ?_, ?_, ?_⟩
  · have hg' : (D.g : ℚ) ≠ 0 := by exact_mod_cast hg
    obtain ⟨k, hk⟩ := hD.s_dvd_f
    refine stdFrame_of hr hg' (k := k) ?_
    rw [div_mul_cancel₀ _ hg']; exact_mod_cast hk
  · obtain ⟨k, hk⟩ := hD.s_dvd_two_b
    refine stdFrame_of hr ha (k := k) ?_
    have hk' : (2 * D.b : ℚ) = (vUnit D.r : ℚ) * k := by exact_mod_cast hk
    have e1 : (D.a : ℚ) * (D.a : ℚ)⁻¹ = 1 := mul_inv_cancel₀ ha
    push_cast
    linear_combination hk' + 2 * (D.b : ℚ) * e1
  · obtain ⟨k, hk⟩ := hD.s_dvd_d
    refine stdFrame_of hr hc (k := k) ?_
    rw [div_mul_cancel₀ _ hc]; exact_mod_cast hk

theorem Valid.stdPeriodic (hD : D.Valid) : D.StdPeriodic := by
  intro j i
  have ha : (D.a : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hD.a_pos)
  have e1 : (D.a : ℚ) * (D.a : ℚ)⁻¹ = 1 := mul_inv_cancel₀ ha
  have hn : (D.r : ℚ) * D.ix (2 * D.a) = 2 * D.a := by exact_mod_cast hD.r_mul_ix_two_a
  have := gridFun_add_period (a := D.r) (b := vUnit D.r) (L := stdProfile D.r D.a D.b)
    (n := D.ix (2 * D.a)) (c := 0) (α := 2 * D.b) (β := 0) (K := 0)
    (admissible_std hD.r_cases _ _) hD.s_dvd_two_b (dvd_zero _) (fun j i => by
      rw [stdProfile_eval, stdProfile_eval]; push_cast
      linear_combination ((D.b : ℚ) / D.a * i) * hn + 2 * (D.b : ℚ) * i * e1) j i
  simp only [add_zero, zero_mul] at this
  exact this

theorem Valid.starOpp (hD : D.Valid) : D.StarOpp := by
  intro j i
  have ha : (D.a : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hD.a_pos)
  have e1 : (D.a : ℚ) * (D.a : ℚ)⁻¹ = 1 := mul_inv_cancel₀ ha
  have hn : (D.r : ℚ) * D.ix (2 * D.a) = 2 * D.a := by exact_mod_cast hD.r_mul_ix_two_a
  have hdet : (D.b : ℚ) * D.h - D.a * D.ell = 1 := by exact_mod_cast hD.det_h
  have := gridFun_reflect (a := D.r) (b := vUnit D.r) (L := D.starProfile)
    (n := D.ix (2 * D.a)) (c := D.h) (α := -(2 * D.b)) (β := -(D.ell * D.r))
    (K := -(2 * D.a * D.ell + 1)) hD.admissible_star (dvd_neg.mpr hD.s_dvd_two_b)
    (dvd_neg.mpr (dvd_mul_left _ _)) (fun j i => by
      simp only [starProfile, xyProfile_eval]; push_cast
      linear_combination ((D.b : ℚ) * (D.a : ℚ)⁻¹ * (D.h - i) - 1 / 2 * (D.a : ℚ)⁻¹) * hn +
        (2 * D.b * D.h - 2 * D.b * i - 1 - D.r * j * D.ell : ℚ) * e1 +
        (2 - D.r * j * (D.a : ℚ)⁻¹) * hdet) j i
  unfold starGrid chartGrid
  rw [this]; ring

theorem Valid.childOpp (hD : D.Valid) : D.ChildOpp := by
  intro j i
  have hh : (D.h : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hD.h_pos)
  have e1 : (D.h : ℚ) * (D.h : ℚ)⁻¹ = 1 := mul_inv_cancel₀ hh
  have hn : (D.r : ℚ) * D.ix (2 * D.a) = 2 * D.a := by exact_mod_cast hD.r_mul_ix_two_a
  have hdet : (D.b : ℚ) * D.h - D.a * D.ell = 1 := by exact_mod_cast hD.det_h
  have := gridFun_reflect (a := D.r) (b := vUnit D.r) (L := D.childProfile)
    (n := D.ix (2 * D.a)) (c := D.h) (α := -(2 * D.b)) (β := -(D.ell * D.r))
    (K := -(2 * D.a * D.ell + 1)) hD.admissible_child (dvd_neg.mpr hD.s_dvd_two_b)
    (dvd_neg.mpr (dvd_mul_left _ _)) (fun j i => by
      simp only [childProfile, xyProfile_eval]; push_cast
      linear_combination ((D.ell : ℚ) * (D.h : ℚ)⁻¹ * (D.h - i)) * hn +
        (2 * D.a * D.ell - D.ell * (D.r * j) + 1 - 2 * D.b * i : ℚ) * e1 +
        (2 * i * (D.h : ℚ)⁻¹) * hdet) j i
  unfold childGrid chartGrid
  rw [this]; ring

/-! ### The strip rows (`q > 0`) -/

theorem star_eval (j i : ℤ) : D.starProfile.eval j i =
    (D.b : ℚ) / D.a * ((D.r : ℚ) * j) * i - (D.r : ℚ) * j / (2 * D.a) := by
  simp only [starProfile, xyProfile_eval]; ring

theorem Valid.star_le (hD : D.Valid) (j i : ℤ) :
    (D.starGrid j i : ℚ) ≤ (D.b : ℚ) / D.a * ((D.r : ℚ) * j) * i - (D.r : ℚ) * j / (2 * D.a) := by
  rw [← star_eval]; exact chartGrid_le hD.admissible_star j i

theorem Valid.star_hstep (hD : D.Valid) (j i : ℤ) :
    aFloor D.r (D.starProfile.hslope i) ≤ D.starGrid (j + 1) i - D.starGrid j i ∧
      D.starGrid (j + 1) i - D.starGrid j i ≤ aCeil D.r (D.starProfile.hslope i) :=
  chartGrid_hstep hD.admissible_star j i

theorem Valid.star_vstep (hD : D.Valid) (j i : ℤ) :
    aFloor (vUnit D.r) (D.starProfile.vslope j) ≤ D.starGrid j (i + 1) - D.starGrid j i ∧
      D.starGrid j (i + 1) - D.starGrid j i ≤ aCeil (vUnit D.r) (D.starProfile.vslope j) :=
  chartGrid_vstep hD.admissible_star j i

/-- `x = 0` is an axis of `L_*`, where `J_*` vanishes. -/
theorem Valid.star_zero (hD : D.Valid) (i : ℤ) : D.starGrid 0 i = 0 := by
  show chartGrid D.r D.starProfile 0 i = 0
  have := chartGrid_axis hD.admissible_star (j := 0) (i := i)
    (Or.inr ⟨0, by simp [Profile.vslope, starProfile, xyProfile]⟩)
  rw [star_eval] at this
  exact_mod_cast (by simpa using this)

/-- `x = 2a` is an axis of `L_*`, where `J_* = 2 b y - 1`. -/
theorem Valid.star_right (hD : D.Valid) (i : ℤ) :
    D.starGrid (D.ix (2 * D.a)) i = 2 * D.b * i - 1 := by
  show chartGrid D.r D.starProfile _ i = _
  have ha : (D.a : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hD.a_pos)
  have e1 : (D.a : ℚ) * (D.a : ℚ)⁻¹ = 1 := mul_inv_cancel₀ ha
  have hn : (D.r : ℚ) * D.ix (2 * D.a) = 2 * D.a := by exact_mod_cast hD.r_mul_ix_two_a
  obtain ⟨k, hk⟩ := hD.s_dvd_two_b
  have hk' : (2 * D.b : ℚ) = (vUnit D.r : ℚ) * k := by exact_mod_cast hk
  have := chartGrid_axis hD.admissible_star (j := D.ix (2 * D.a)) (i := i)
    (Or.inr ⟨k, by
      simp only [Profile.vslope, starProfile, xyProfile, add_zero]
      linear_combination ((D.b : ℚ) * (D.a : ℚ)⁻¹) * hn + hk' + 2 * (D.b : ℚ) * e1⟩)
  rw [star_eval] at this
  have h2 : (chartGrid D.r D.starProfile (D.ix (2 * D.a)) i : ℚ) = 2 * D.b * i - 1 := by
    rw [this]
    linear_combination ((D.b : ℚ) * (D.a : ℚ)⁻¹ * i - 1 / 2 * (D.a : ℚ)⁻¹) * hn +
      (2 * D.b * i - 1 : ℚ) * e1
  exact_mod_cast h2

theorem aFloor_nonneg {m : ℕ} (hm : 0 < m) {x : ℚ} (hx : 0 ≤ x) : 0 ≤ aFloor m x := by
  unfold aFloor
  have : 0 ≤ ⌊x / m⌋ := Int.floor_nonneg.mpr (div_nonneg hx (by positivity))
  positivity

theorem aCeil_nonpos {m : ℕ} (hm : 0 < m) {x : ℚ} (hx : x ≤ 0) : aCeil m x ≤ 0 := by
  unfold aCeil
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have : ⌈x / m⌉ ≤ 0 := Int.ceil_le.mpr (by
    push_cast; rw [div_eq_mul_inv]; nlinarith [inv_pos.mpr hm'])
  have : (0 : ℤ) ≤ m := by positivity
  nlinarith

theorem Valid.g_pos (hD : D.Valid) (hq : 0 < D.q) : 0 < D.g := by
  have := hD.z_nonneg
  unfold g a; split <;> omega

theorem Valid.g_lt (hD : D.Valid) (hq : 0 < D.q) : D.g < 2 * D.a := by
  have := hD.z_nonneg
  unfold g a; split <;> omega

private theorem Valid.r_dvd_g (hD : D.Valid) : (D.r : ℤ) ∣ D.g := by
  rcases hD.r_cases with h | h
  · rw [h]; simp
  · obtain ⟨k, hk⟩ := (hD.chart_two h).2.1
    rw [h]
    unfold g a
    split
    · exact ⟨D.z + k, by push_cast; omega⟩
    · exact ⟨k, by push_cast; omega⟩

/-- The row `y = g` of `J_*`: `f x` on `0 ≤ x < 2a`, `f x + 1` at `x = 2a`. -/
theorem Valid.star_row_g (hD : D.Valid) {j : ℤ} (h0 : 0 ≤ (D.r : ℤ) * j)
    (h1 : (D.r : ℤ) * j ≤ 2 * D.a) :
    D.starGrid j D.g = D.f * ((D.r : ℤ) * j) + (if (D.r : ℤ) * j = 2 * D.a then 1 else 0) := by
  have hr := hD.r_cases
  have hrpos : (0 : ℤ) < D.r := by exact_mod_cast r_pos_of hr
  have hapos := hD.a_pos
  have ha : (D.a : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hapos)
  have e1 : (D.a : ℚ) * (D.a : ℚ)⁻¹ = 1 := mul_inv_cancel₀ ha
  have hdetQ : (D.b : ℚ) * D.g - D.a * D.f = 1 := by exact_mod_cast hD.det
  have hn := hD.r_mul_ix_two_a
  split_ifs with hx
  · have hj : j = D.ix (2 * D.a) := mul_left_cancel₀ (ne_of_gt hrpos) (by rw [hx, hn])
    rw [hj, hD.star_right, hn]
    linear_combination 2 * hD.det
  · -- lower bound by the floors of the slopes from `x = 0`
    have step : ∀ j, (D.r : ℤ) * D.f ≤ D.starGrid (j + 1) D.g - D.starGrid j D.g := by
      intro j
      have h1 := (hD.star_hstep j D.g).1
      have hs : D.starProfile.hslope D.g =
          (D.r : ℚ) / (2 * D.a) + (((D.r : ℤ) * D.f : ℤ) : ℚ) := by
        simp only [Profile.hslope, starProfile, xyProfile]; push_cast
        linear_combination ((D.r : ℚ) * (D.a : ℚ)⁻¹) * hdetQ + ((D.r : ℚ) * D.f) * e1
      rw [hs, aFloor_add_int (dvd_mul_right _ _)] at h1
      have h2 := aFloor_nonneg (r_pos_of hr) (x := (D.r : ℚ) / (2 * D.a)) (by positivity)
      linarith
    have hj0 : 0 ≤ j := by nlinarith
    have hlow := le_of_step_ge (F := fun j => D.starGrid j D.g) step (j0 := 0) j.toNat
    simp only [Int.toNat_of_nonneg hj0, zero_add, hD.star_zero] at hlow
    -- upper bound by `J_* ≤ L_*`
    have hlt : (D.r : ℤ) * j < 2 * D.a := lt_of_le_of_ne h1 hx
    have hup : (D.starGrid j D.g : ℚ) < D.f * ((D.r : ℚ) * j) + 1 := by
      have h1 := hD.star_le j D.g
      have h2 : (D.b : ℚ) / D.a * ((D.r : ℚ) * j) * D.g - (D.r : ℚ) * j / (2 * D.a) =
          D.f * ((D.r : ℚ) * j) + (D.r : ℚ) * j / (2 * D.a) := by
        linear_combination ((D.r : ℚ) * j * (D.a : ℚ)⁻¹) * hdetQ + (D.f * ((D.r : ℚ) * j)) * e1
      have h3 : (D.r : ℚ) * j / (2 * D.a) < 1 := by
        rw [div_lt_one (by positivity)]; exact_mod_cast hlt
      linarith
    have hup' : D.starGrid j D.g < D.f * ((D.r : ℤ) * j) + 1 := by exact_mod_cast hup
    linarith

/-- The row `y = a` of `J_*`: `0` at `x = 0`, `b x - 1` on `0 < x ≤ 2a`. -/
theorem Valid.star_row_a (hD : D.Valid) {j : ℤ} (h0 : 0 ≤ (D.r : ℤ) * j)
    (h1 : (D.r : ℤ) * j ≤ 2 * D.a) :
    D.starGrid j D.a = D.b * ((D.r : ℤ) * j) - (if 0 < (D.r : ℤ) * j then 1 else 0) := by
  have hr := hD.r_cases
  have hrpos : (0 : ℤ) < D.r := by exact_mod_cast r_pos_of hr
  have hapos := hD.a_pos
  have ha : (D.a : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hapos)
  have e1 : (D.a : ℚ) * (D.a : ℚ)⁻¹ = 1 := mul_inv_cancel₀ ha
  have hn := hD.r_mul_ix_two_a
  split_ifs with hx
  · -- lower bound by the ceilings of the slopes from `x = 2a`
    have step : ∀ j, -((D.r : ℤ) * D.b) ≤ -D.starGrid (j + 1) D.a - -D.starGrid j D.a := by
      intro j
      have h1 := (hD.star_hstep j D.a).2
      have hs : D.starProfile.hslope D.a =
          -((D.r : ℚ) / (2 * D.a)) + (((D.r : ℤ) * D.b : ℤ) : ℚ) := by
        simp only [Profile.hslope, starProfile, xyProfile]; push_cast
        linear_combination ((D.r : ℚ) * D.b) * e1
      rw [hs, aCeil_add_int (dvd_mul_right _ _)] at h1
      have h2 := aCeil_nonpos (r_pos_of hr) (x := -((D.r : ℚ) / (2 * D.a)))
        (by have : (0 : ℚ) ≤ (D.r : ℚ) / (2 * D.a) := by positivity
            linarith)
      linarith
    have hjn : j ≤ D.ix (2 * D.a) := by nlinarith
    have hlow := le_of_step_ge (F := fun j => -D.starGrid j D.a) step (j0 := j)
      (D.ix (2 * D.a) - j).toNat
    simp only [Int.toNat_of_nonneg (sub_nonneg.mpr hjn), add_sub_cancel, hD.star_right] at hlow
    have hup : (D.starGrid j D.a : ℚ) < D.b * ((D.r : ℚ) * j) := by
      have h1 := hD.star_le j D.a
      have h2 : (D.b : ℚ) / D.a * ((D.r : ℚ) * j) * D.a - (D.r : ℚ) * j / (2 * D.a) =
          D.b * ((D.r : ℚ) * j) - (D.r : ℚ) * j / (2 * D.a) := by
        linear_combination (D.b * ((D.r : ℚ) * j)) * e1
      have h3 : (0 : ℚ) < (D.r : ℚ) * j / (2 * D.a) := by
        apply div_pos _ (by positivity); exact_mod_cast hx
      linarith
    have hup' : D.starGrid j D.a < D.b * ((D.r : ℤ) * j) := by exact_mod_cast hup
    have hb : (D.r : ℤ) * D.b * D.ix (2 * D.a) = 2 * D.b * D.a := by linear_combination D.b * hn
    linarith
  · have hj : j = 0 := by nlinarith
    rw [hj, hD.star_zero]; ring

/-- The column `x = g` of `J_*` between the heights `g` and `a` reads `f y`. -/
theorem Valid.star_col_g (hD : D.Valid) (hq : 0 < D.q) {i : ℤ} (h0 : min D.g D.a ≤ i)
    (hi1 : i ≤ max D.g D.a) : D.starGrid (D.ix D.g) i = D.f * i := by
  have hr := hD.r_cases
  have hapos := hD.a_pos
  have hgpos := hD.g_pos hq
  have hglt := hD.g_lt hq
  have ha : (D.a : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hapos)
  have e1 : (D.a : ℚ) * (D.a : ℚ)⁻¹ = 1 := mul_inv_cancel₀ ha
  have hdetQ : (D.b : ℚ) * D.g - D.a * D.f = 1 := by exact_mod_cast hD.det
  have hG := hD.r_mul_ix hD.r_dvd_g
  have hGQ : (D.r : ℚ) * D.ix D.g = D.g := by exact_mod_cast hG
  -- the value at the lower end
  have hlo : D.starGrid (D.ix D.g) (min D.g D.a) = D.f * min D.g D.a := by
    rcases le_total D.g D.a with h | h
    · rw [min_eq_left h, hD.star_row_g (by omega) (by omega), hG, if_neg (by omega)]; ring
    · rw [min_eq_right h, hD.star_row_a (by omega) (by omega), hG, if_pos hgpos]
      linear_combination hD.det
  have step : ∀ i, D.f ≤ D.starGrid (D.ix D.g) (i + 1) - D.starGrid (D.ix D.g) i := by
    intro i
    have h1 := (hD.star_vstep (D.ix D.g) i).1
    have hs : D.starProfile.vslope (D.ix D.g) = (D.a : ℚ)⁻¹ + ((D.f : ℤ) : ℚ) := by
      simp only [Profile.vslope, starProfile, xyProfile, add_zero]
      linear_combination ((D.b : ℚ) * (D.a : ℚ)⁻¹) * hGQ + (D.a : ℚ)⁻¹ * hdetQ + (D.f : ℚ) * e1
    rw [hs, aFloor_add_int (show ((vUnit D.r : ℕ) : ℤ) ∣ D.f from hD.s_dvd_f)] at h1
    have h2 := aFloor_nonneg (vUnit_pos hr) (x := (D.a : ℚ)⁻¹) (by positivity)
    linarith
  have hlow := le_of_step_ge (F := fun i => D.starGrid (D.ix D.g) i) step (j0 := min D.g D.a)
    (i - min D.g D.a).toNat
  simp only [Int.toNat_of_nonneg (sub_nonneg.mpr h0), add_sub_cancel, hlo] at hlow
  have hup : (D.starGrid (D.ix D.g) i : ℚ) < D.f * i + 1 := by
    have h1 := hD.star_le (D.ix D.g) i
    rw [hGQ] at h1
    have h2 : (D.b : ℚ) / D.a * D.g * i - D.g / (2 * D.a) =
        D.f * i + (2 * i - D.g) / (2 * D.a) := by
      linear_combination ((i : ℚ) * (D.a : ℚ)⁻¹) * hdetQ + ((D.f : ℚ) * i) * e1
    have h3 : ((2 * i - D.g : ℤ) : ℚ) / (2 * D.a) < 1 := by
      rw [div_lt_one (by positivity)]
      have : 2 * i - D.g < 2 * D.a := by
        rcases le_max_iff.mp hi1 with h | h <;> omega
      exact_mod_cast this
    push_cast at h3
    linarith
  have hup' : D.starGrid (D.ix D.g) i < D.f * i + 1 := by exact_mod_cast hup
  linarith

theorem Valid.stripRows (hD : D.Valid) : D.StripRows := fun hq =>
  ⟨fun _ h0 h1 => ⟨hD.star_row_g h0 h1, hD.star_row_a h0 h1⟩, fun _ h0 h1 => hD.star_col_g hq h0 h1⟩

/-! ### The two columns for `q = 0` (the proof of Lemma 9.4) -/

/-- The reading of a piece on the columns `x = 0, 2`. -/
def TwoColOn (P : Piece) : Prop :=
  ∀ p ∈ P.region, 0 ≤ p.1 → p.1 ≤ 1 → P.val p.1 p.2 = D.twoCol p.1 p.2

theorem twoCol_zero {i : ℤ} (hi : i ≠ D.h) : D.twoCol 0 i = 0 := by simp [twoCol, hi]

theorem twoCol_zero_h : D.twoCol 0 D.h = 1 := by simp [twoCol]

theorem twoCol_one_zero : D.twoCol 1 0 = 0 := by simp [twoCol]

theorem twoCol_one {i : ℤ} (hi : i ≠ 0) : D.twoCol 1 i = 2 * D.b * i - 1 := by simp [twoCol, hi]

/-- The opposite of a piece reading `twoCol` reads `twoCol`. -/
theorem Valid.twoColOn_opp (hD : D.Valid) (hq : D.q = 0) {P : Piece} (hP : D.TwoColOn P) :
    D.TwoColOn (D.oppPiece P) := by
  obtain ⟨hr2, hz1⟩ := hD.q_zero hq
  have ha1 : D.a = 1 := by unfold a; omega
  have hrZ : (D.r : ℤ) = 2 := by rw [hr2]; rfl
  have hix : D.ix (2 * D.a) = 1 := by unfold ix; rw [ha1, hrZ]; rfl
  have hdet := hD.det_h
  rw [ha1] at hdet
  rintro ⟨j, i⟩ hp h0 h1
  simp only at h0 h1
  have hp' : D.oppPt (j, i) ∈ P.region := hp
  simp only [oppPt, hix] at hp'
  have hv := hP _ hp' (by simp only; omega) (by simp only; omega)
  simp only at hv
  simp only [oppPiece]
  rw [hix, hv, ha1, hrZ]
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · by_cases hi : i = D.h
    · rw [hi, sub_self, sub_zero, twoCol_one_zero, twoCol_zero_h]; ring
    · rw [sub_zero, twoCol_one (i := D.h - i) (by omega), twoCol_zero hi]; ring
  · by_cases hi : i = 0
    · subst hi
      rw [sub_zero, show (1 : ℤ) - 1 = 0 by rfl, twoCol_zero_h, twoCol_one_zero]
      linear_combination -2 * hdet
    · rw [show (1 : ℤ) - 1 = 0 by rfl, twoCol_zero (by omega), twoCol_one hi]
      linear_combination -2 * hdet

theorem Valid.stripTwoCol (hD : D.Valid) : D.StripTwoCol := by
  intro hq
  have hr := hD.r_cases
  obtain ⟨hr2, hz1⟩ := hD.q_zero hq
  have ha1 : D.a = 1 := by unfold a; omega
  have hrZ : (D.r : ℤ) = 2 := by rw [hr2]; rfl
  have hix2 : D.ix 2 = 1 := by unfold ix; rw [hrZ]; rfl
  have hixa : D.ix (2 * D.a) = 1 := by rw [ha1]; exact hix2
  have hix0 : D.ix 0 = 0 := by unfold ix; simp
  have hdet := hD.det
  rw [ha1] at hdet
  have hs0 : ∀ u w i, stdGrid D.r u w 0 i = 0 := stdGrid_zero hr
  have hs1 : ∀ (u w k : ℤ), (w : ℚ) / u * 2 = k → ∀ i, stdGrid D.r u w 1 i = k * i := by
    intro u w k hk i
    have := stdGrid_col hr u w 1 (k := k) (by rw [hr2]; push_cast; rw [mul_one, hk]; simp [vUnit]) i
    have h2 : (stdGrid D.r u w 1 i : ℚ) = k * i := by
      rw [this, hr2]; push_cast; rw [← hk]; ring
    exact_mod_cast h2
  have hJ0 : ∀ i, D.starGrid 0 i = 0 := hD.star_zero
  have hJ1 : ∀ i, D.starGrid 1 i = 2 * D.b * i - 1 := by
    intro i; have := hD.star_right i; rwa [hixa] at this
  -- `S_*` (both cases)
  have hS : D.TwoColOn D.pieceS := by
    rintro ⟨j, i⟩ hp h0 h1
    simp only at h0 h1
    simp only [pieceS, xyBox, Set.mem_setOf_eq, ha1, hrZ] at hp
    have hj : j = 1 := by omega
    subst hj
    simp only [pieceS]
    rw [hixa, sub_self, hs0, twoCol_one (by omega), ha1, hrZ]; ring
  -- the lower pieces
  have hlow : ∀ P ∈ D.lowerPieces, D.TwoColOn P := by
    intro P hP
    unfold lowerPieces at hP
    cases hone : D.one
    · -- `δ = 2`: `g = 0`, `f = -1`
      have hg : D.g = 0 := by simp [g, hone, hq]
      have hf : D.f = -1 := by rw [hg] at hdet; linarith
      have hh3 : 3 ≤ D.h := by
        have := hD.g_zero hg
        unfold h t; rw [ha1, hg]; push_cast; omega
      rw [if_pos hg] at hP
      simp only [List.nil_append, List.mem_append, List.mem_map, List.mem_range,
        List.mem_singleton] at hP
      rcases hP with ⟨k, hk, rfl⟩ | rfl
      · rintro ⟨j, i⟩ hp h0 h1
        simp only at h0 h1
        simp only [pieceP, xyBox, Set.mem_setOf_eq, uP, hg, ha1, hrZ] at hp
        rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
        · have hu : D.ix (D.uP 0) = 0 := by simp [uP, hg, hix0]
          have hadj : D.adjP j i = bump (0, 1) j i := by
            simp only [adjP, hq, hone, Bool.false_eq_true, not_false_eq_true, and_self,
              if_true, hg, ha1, hix0]
          simp only [pieceP, if_true, hu, sub_zero, Nat.cast_zero, mul_zero, zero_mul,
            add_zero, hadj, hf, ha1]
          rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
            rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
          · rw [hs0, twoCol_zero (by omega)]; norm_num [bump]
          · rw [hs0, twoCol_zero (by omega)]; norm_num [bump]
          · rw [hs1 1 D.b (2 * D.b) (by push_cast; ring), twoCol_one_zero]; norm_num [bump]
          · rw [hs1 1 D.b (2 * D.b) (by push_cast; ring), twoCol_one one_ne_zero]
            norm_num [bump]; ring
        · have hj : j = 1 := by omega
          subst hj
          have hu : D.ix (D.uP 1) = 1 := by simp [uP, hg, ha1, hix2]
          simp only [pieceP, one_ne_zero, if_false, hu, sub_self, Nat.cast_one, mul_one,
            add_zero, hs0, hf, ha1, zero_add]
          rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
          · rw [twoCol_one_zero]; ring
          · rw [twoCol_one one_ne_zero]; ring
      · exact hS
    · -- `δ = 1`: `g = 2`, `f = 2 b - 1`
      have hg : D.g = 2 := by simp only [g, hone, if_true, ha1]; omega
      have hf : D.f = 2 * D.b - 1 := by rw [hg] at hdet; linarith
      have hh3 : D.h = D.t + 3 := by unfold h; rw [ha1, hg]; ring
      rw [if_neg (by omega)] at hP
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hP
      rcases hP with (rfl | ⟨k, hk, rfl⟩) | rfl
      · rintro ⟨j, i⟩ hp h0 h1
        simp only at h0 h1
        simp only [pieceF, xyBox, Set.mem_setOf_eq, hg, hrZ] at hp
        have hadj : D.adjF j i = bump (1, 2) j i := by
          simp only [adjF, hq, hone, and_self, if_true, hg, hix2]
        simp only [pieceF, hadj, hg]
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
        · rw [hs0, twoCol_zero (by omega)]; norm_num [bump]
        · rw [hs1 2 D.f D.f (by push_cast; ring)]
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
          · rw [twoCol_one_zero]; norm_num [bump]
          · rw [twoCol_one one_ne_zero, hf]; norm_num [bump]
          · rw [twoCol_one two_ne_zero, hf]; norm_num [bump]; ring
      · rintro ⟨j, i⟩ hp h0 h1
        simp only at h0 h1
        simp only [pieceP, xyBox, Set.mem_setOf_eq, uP, hg, ha1, hrZ] at hp
        have hk0 : k = 0 := by omega
        subst hk0
        have hj : j = 1 := by omega
        subst hj
        have hu : D.ix (D.uP 0) = 1 := by simp [uP, hg, hix2]
        have hadj : D.adjP 1 i = 0 := by simp [adjP, hone]
        simp only [pieceP, if_true, hu, sub_self, hs0, Nat.cast_zero, mul_zero, zero_mul,
          add_zero, zero_add, hadj, hf]
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · rw [twoCol_one_zero]; ring
        · rw [twoCol_one one_ne_zero]; ring
      · exact hS
  -- the strip
  have hstrip : ∀ k < D.t, D.TwoColOn (D.pieceJ k) := by
    intro k hk
    rintro ⟨j, i⟩ hp h0 h1
    simp only at h0 h1
    have hp' : (j, i) ∈ D.regionJ k := hp
    simp only [pieceJ, stripVal]
    cases hone : D.one
    · have hadj : D.adjJ j i = bump (1, 0) j i + bump (0, D.h) j i := by
        simp only [adjJ, hq, hone, Bool.false_eq_true, not_false_eq_true, and_self, if_true,
          hix2]
      rw [hadj]
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · rw [hJ0]
        by_cases hi : i = D.h
        · rw [hi, twoCol_zero_h]; norm_num [bump]
        · rw [twoCol_zero hi]; simp [bump, hi]
      · rw [hJ1]
        by_cases hi : i = 0
        · subst hi; rw [twoCol_one_zero]; norm_num [bump]
        · rw [twoCol_one hi]; simp [bump, hi]
    · have hg : D.g = 2 := by simp only [g, hone, if_true, ha1]; omega
      have hh3 : D.h = D.t + 3 := by unfold h; rw [ha1, hg]; ring
      have hadj : D.adjJ j i = 0 := by simp [adjJ, hone]
      rw [hadj, add_zero]
      simp only [regionJ, xyBox, Set.mem_union, Set.mem_setOf_eq, hg, ha1, hq, hrZ] at hp'
      have hk' : (k : ℤ) < D.t := by exact_mod_cast hk
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · rw [hJ0, twoCol_zero (by omega)]
      · rw [hJ1, twoCol_one (by omega)]
  intro P hP p hp h0 h1
  simp only [pieces, List.mem_append, List.mem_map, stripPieces, List.mem_range] at hP
  rcases hP with (hP | ⟨Q, hQ, rfl⟩) | ⟨k, hk, rfl⟩
  · exact hlow P hP p hp h0 h1
  · exact hD.twoColOn_opp hq (hlow Q hQ) p hp h0 h1
  · exact hstrip k hk p hp h0 h1

/-! ### The readings -/

end RectData

/-- **The readings of the rectangle rule** (Section 9.5): at valid numbers, the profiles are
admissible, the lower standards equal their profiles on their frames, `R_{a,b}` has the period
`2a`, the strip rows and the `q = 0` columns are as stated, and `J_*` and the child's grid obey
the opposite relation. -/
theorem readingsStatement : ReadingsStatement := fun _ hD =>
  ⟨hD.profilesAdmissible, hD.frames, hD.stdPeriodic, hD.stripRows, hD.stripTwoCol, hD.starOpp,
    hD.childOpp⟩

end FLatticePaper.Section9.SlopeGrid
