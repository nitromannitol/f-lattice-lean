import FLatticePaper.Section9.SlopeGrid.ChartAssembly

/-! # Slope bounds of the rectangle rule: containment and the numbers (the proof of Lemma 9.4)

The allowed interval `[aFloor m x, aCeil m x]` of a slope `x` lies in that of `y` when no allowed
value lies strictly between `x` and `y` on either side. With the slopes written as fractions
`p₁ / q₁` (piece) and `p₂ / q₂` (child), `q₁ p₂ = q₂ p₁ + E`, where `E / (q₁ q₂)` is the change of
slope in the table of the paper; the containment becomes a statement about the integers
`p₁, q₁, p₂, q₂, E` (`hbound_two`, `vbound_two`: `|E| < q₂`; `hbound_one`, `vbound_one`:
`0 ≤ E < 2 q₂`, where only the next value above can be reached).

Also: the standard and strip profiles are admissible, and the identities of the numbers of the
rectangle (`a ℓ - b h = -1`, `g ℓ - f h = t + 1`, `c ℓ - d h = 1 + ε`, …). -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper

noncomputable section

/-! ### Containment of allowed intervals -/

theorem aFloor_le_mul_of_lt {m : ℕ} (hm : 0 < m) {x : ℚ} {k : ℤ}
    (h : x < (m : ℚ) * (k + 1)) : aFloor m x ≤ m * k := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have hk : ⌊x / m⌋ ≤ k := by
    rw [Int.floor_le_iff, div_lt_iff₀ hm']; linarith
  unfold aFloor
  exact mul_le_mul_of_nonneg_left hk (by positivity)

theorem mul_le_aCeil_of_lt {m : ℕ} (hm : 0 < m) {x : ℚ} {k : ℤ}
    (h : (m : ℚ) * (k - 1) < x) : (m : ℤ) * k ≤ aCeil m x := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have hk : k ≤ ⌈x / m⌉ := by
    rw [Int.le_ceil_iff, lt_div_iff₀ hm']; linarith
  unfold aCeil
  exact mul_le_mul_of_nonneg_left hk (by positivity)

theorem aFloor_le_self {m : ℕ} (hm : 0 < m) (x : ℚ) : (aFloor m x : ℚ) ≤ x := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have := Int.floor_le (x / m)
  rw [le_div_iff₀ hm'] at this
  unfold aFloor; push_cast; linarith

theorem le_aCeil_self {m : ℕ} (hm : 0 < m) (x : ℚ) : x ≤ (aCeil m x : ℚ) := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have := Int.le_ceil (x / m)
  rw [div_le_iff₀ hm'] at this
  unfold aCeil; push_cast; linarith

/-- If every allowed value strictly above `x` is strictly above `y`, and every allowed value
strictly below `x` is strictly below `y`, the allowed interval of `x` lies in that of `y`. -/
theorem bounds_of_lattice {m : ℕ} (hm : 0 < m) {x y : ℚ} {Δ : ℤ}
    (hΔ : aFloor m x ≤ Δ ∧ Δ ≤ aCeil m x)
    (hup : ∀ n : ℤ, x < (m : ℚ) * n → y < (m : ℚ) * n)
    (hlo : ∀ n : ℤ, (m : ℚ) * n < x → (m : ℚ) * n < y) :
    aFloor m y ≤ Δ ∧ Δ ≤ aCeil m y := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have hm0 : (0 : ℤ) ≤ m := by positivity
  constructor
  · have hk : ⌊y / m⌋ ≤ ⌊x / m⌋ := by
      by_contra hc
      rw [not_le] at hc
      have h1 : x < (m : ℚ) * ((⌊x / m⌋ + 1 : ℤ) : ℚ) := by
        have := Int.lt_floor_add_one (x / m)
        rw [div_lt_iff₀ hm'] at this; push_cast; linarith
      have h2 := hup _ h1
      have h3 : ((⌊x / m⌋ + 1 : ℤ) : ℚ) ≤ (⌊y / m⌋ : ℚ) := by exact_mod_cast hc
      have h4 := Int.floor_le (y / m)
      rw [le_div_iff₀ hm'] at h4
      nlinarith
    have := hΔ.1
    unfold aFloor at this ⊢
    nlinarith
  · have hk : ⌈x / m⌉ ≤ ⌈y / m⌉ := by
      by_contra hc
      rw [not_le] at hc
      have h1 : (m : ℚ) * ((⌈x / m⌉ - 1 : ℤ) : ℚ) < x := by
        have := Int.ceil_lt_add_one (x / m)
        have h5 : (⌈x / m⌉ : ℚ) - 1 < x / m := by linarith
        rw [lt_div_iff₀ hm'] at h5
        push_cast; linarith
      have h2 := hlo _ h1
      have h3 : (⌈y / m⌉ : ℚ) ≤ ((⌈x / m⌉ - 1 : ℤ) : ℚ) := by
        have : ⌈y / m⌉ ≤ ⌈x / m⌉ - 1 := by omega
        exact_mod_cast this
      have h4 := Int.le_ceil (y / m)
      rw [div_le_iff₀ hm'] at h4
      nlinarith
    have := hΔ.2
    unfold aCeil at this ⊢
    nlinarith

/-- Two fractions `p₁ / q₁`, `p₂ / q₂` with `q₁ p₂ = q₂ p₁ + E`, `|E| < q₂`, are not
separated by any integer. -/
theorem lattice_two {p₁ q₁ p₂ q₂ E : ℤ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hE : q₁ * p₂ = q₂ * p₁ + E) (hlo : -q₂ < E) (hhi : E < q₂) (N : ℤ) :
    ((p₁ : ℚ) / q₁ < N → (p₂ : ℚ) / q₂ < N) ∧ ((N : ℚ) < p₁ / q₁ → (N : ℚ) < p₂ / q₂) := by
  have hq₁' : (0 : ℚ) < q₁ := by exact_mod_cast hq₁
  have hq₂' : (0 : ℚ) < q₂ := by exact_mod_cast hq₂
  constructor
  · intro h
    rw [div_lt_iff₀ hq₁'] at h
    rw [div_lt_iff₀ hq₂']
    have h' : p₁ < N * q₁ := by exact_mod_cast h
    have : p₂ < N * q₂ := by nlinarith
    exact_mod_cast this
  · intro h
    rw [lt_div_iff₀ hq₁'] at h
    rw [lt_div_iff₀ hq₂']
    have h' : N * q₁ < p₁ := by exact_mod_cast h
    have : N * q₂ < p₂ := by nlinarith
    exact_mod_cast this

/-- With `0 ≤ E < 2 q₂` the child's fraction is not below the piece's, and an integer can lie
in between only if it is the next value `(p₁ + 1) / q₁` and `E ≥ q₂`. -/
theorem lattice_one {p₁ q₁ p₂ q₂ E : ℤ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hE : q₁ * p₂ = q₂ * p₁ + E) (h0 : 0 ≤ E) (h2 : E < 2 * q₂) (N : ℤ) :
    ((p₁ : ℚ) / q₁ < N → (p₂ : ℚ) / q₂ < N ∨ (N * q₁ = p₁ + 1 ∧ q₂ ≤ E)) ∧
      ((N : ℚ) < p₁ / q₁ → (N : ℚ) < p₂ / q₂) := by
  have hq₁' : (0 : ℚ) < q₁ := by exact_mod_cast hq₁
  have hq₂' : (0 : ℚ) < q₂ := by exact_mod_cast hq₂
  constructor
  · intro h
    rw [div_lt_iff₀ hq₁'] at h
    rw [div_lt_iff₀ hq₂']
    have h' : p₁ < N * q₁ := by exact_mod_cast h
    by_cases hp : p₂ < N * q₂
    · left; exact_mod_cast hp
    · right
      rw [not_lt] at hp
      have h3 : q₂ * (N * q₁ - p₁) ≤ E := by nlinarith
      have h4 : N * q₁ - p₁ < 2 := by
        by_contra h5; rw [not_lt] at h5; nlinarith
      constructor
      · omega
      · nlinarith
  · intro h
    rw [lt_div_iff₀ hq₁'] at h
    rw [lt_div_iff₀ hq₂']
    have h' : N * q₁ < p₁ := by exact_mod_cast h
    have : N * q₂ < p₂ := by nlinarith
    exact_mod_cast this

/-- Horizontal containment (slopes `m · p / q`, allowed values `m ℤ`), two-sided case. -/
theorem hbound_two {m : ℕ} (hm : 0 < m) {p₁ q₁ p₂ q₂ E Δ : ℤ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hE : q₁ * p₂ = q₂ * p₁ + E) (hlo : -q₂ < E) (hhi : E < q₂)
    (hΔ : aFloor m (m * ((p₁ : ℚ) / q₁)) ≤ Δ ∧ Δ ≤ aCeil m (m * ((p₁ : ℚ) / q₁))) :
    aFloor m (m * ((p₂ : ℚ) / q₂)) ≤ Δ ∧ Δ ≤ aCeil m (m * ((p₂ : ℚ) / q₂)) := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  refine bounds_of_lattice hm hΔ (fun n hn => ?_) (fun n hn => ?_)
  · rw [mul_lt_mul_iff_right₀ hm'] at hn ⊢
    exact (lattice_two hq₁ hq₂ hE hlo hhi n).1 hn
  · rw [mul_lt_mul_iff_right₀ hm'] at hn ⊢
    exact (lattice_two hq₁ hq₂ hE hlo hhi n).2 hn

/-- Vertical containment (slopes `p / q`, allowed values `m ℤ`), two-sided case. -/
theorem vbound_two {m : ℕ} (hm : 0 < m) {p₁ q₁ p₂ q₂ E Δ : ℤ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hE : q₁ * p₂ = q₂ * p₁ + E) (hlo : -q₂ < E) (hhi : E < q₂)
    (hΔ : aFloor m ((p₁ : ℚ) / q₁) ≤ Δ ∧ Δ ≤ aCeil m ((p₁ : ℚ) / q₁)) :
    aFloor m ((p₂ : ℚ) / q₂) ≤ Δ ∧ Δ ≤ aCeil m ((p₂ : ℚ) / q₂) := by
  refine bounds_of_lattice hm hΔ (fun n hn => ?_) (fun n hn => ?_)
  · have := (lattice_two hq₁ hq₂ hE hlo hhi (m * n)).1 (by push_cast; exact hn)
    push_cast at this; exact this
  · have := (lattice_two hq₁ hq₂ hE hlo hhi (m * n)).2 (by push_cast; exact hn)
    push_cast at this; exact this

/-- Horizontal containment, one-sided case: only the next value above can be reached. -/
theorem hbound_one {m : ℕ} (hm : 0 < m) {p₁ q₁ p₂ q₂ E Δ : ℤ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hE : q₁ * p₂ = q₂ * p₁ + E) (h0 : 0 ≤ E) (h2 : E < 2 * q₂)
    (hex : ∀ N : ℤ, N * q₁ = p₁ + 1 → q₂ ≤ E → False)
    (hΔ : aFloor m (m * ((p₁ : ℚ) / q₁)) ≤ Δ ∧ Δ ≤ aCeil m (m * ((p₁ : ℚ) / q₁))) :
    aFloor m (m * ((p₂ : ℚ) / q₂)) ≤ Δ ∧ Δ ≤ aCeil m (m * ((p₂ : ℚ) / q₂)) := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  refine bounds_of_lattice hm hΔ (fun n hn => ?_) (fun n hn => ?_)
  · rw [mul_lt_mul_iff_right₀ hm'] at hn ⊢
    rcases (lattice_one hq₁ hq₂ hE h0 h2 n).1 hn with h | ⟨h, h'⟩
    · exact h
    · exact (hex n h h').elim
  · rw [mul_lt_mul_iff_right₀ hm'] at hn ⊢
    exact (lattice_one hq₁ hq₂ hE h0 h2 n).2 hn

/-- Vertical containment, one-sided case. -/
theorem vbound_one {m : ℕ} (hm : 0 < m) {p₁ q₁ p₂ q₂ E Δ : ℤ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hE : q₁ * p₂ = q₂ * p₁ + E) (h0 : 0 ≤ E) (h2 : E < 2 * q₂)
    (hex : ∀ n : ℤ, (m : ℤ) * n * q₁ = p₁ + 1 → q₂ ≤ E → False)
    (hΔ : aFloor m ((p₁ : ℚ) / q₁) ≤ Δ ∧ Δ ≤ aCeil m ((p₁ : ℚ) / q₁)) :
    aFloor m ((p₂ : ℚ) / q₂) ≤ Δ ∧ Δ ≤ aCeil m ((p₂ : ℚ) / q₂) := by
  refine bounds_of_lattice hm hΔ (fun n hn => ?_) (fun n hn => ?_)
  · rcases (lattice_one hq₁ hq₂ hE h0 h2 (m * n)).1 (by push_cast; exact hn) with h | ⟨h, h'⟩
    · push_cast at h; exact h
    · exact (hex n h h').elim
  · have := (lattice_one hq₁ hq₂ hE h0 h2 (m * n)).2 (by push_cast; exact hn)
    push_cast at this; exact this

/-! ### Admissibility of the standard and strip profiles -/

theorem admissible_std {r : ℕ} (hr : r = 1 ∨ r = 2) (u w : ℤ) :
    Admissible r (vUnit r) (stdProfile r u w) where
  a_pos := by rcases hr with rfl | rfl <;> norm_num
  b_pos := by rcases hr with rfl | rfl <;> decide
  exists_axis := ⟨0, 0, Or.inl ⟨0, by simp [stdProfile, xyProfile, Profile.hslope]⟩⟩
  integral := by
    rintro j i (⟨k, hk⟩ | ⟨k, hk⟩)
    · refine ⟨r * k * j, ?_⟩
      simp only [stdProfile, xyProfile, Profile.hslope, Profile.eval] at hk ⊢
      push_cast
      linear_combination (j : ℚ) * hk
    · refine ⟨vUnit r * k * i, ?_⟩
      simp only [stdProfile, xyProfile, Profile.vslope, Profile.eval] at hk ⊢
      push_cast
      linear_combination (i : ℚ) * hk

theorem std_diff {r : ℕ} (hr : r = 1 ∨ r = 2) (u w j i : ℤ) :
    (aFloor r ((r : ℚ) * (((w * i : ℤ) : ℚ) / (u : ℚ))) ≤
        stdGrid r u w (j + 1) i - stdGrid r u w j i ∧
      stdGrid r u w (j + 1) i - stdGrid r u w j i ≤
        aCeil r ((r : ℚ) * (((w * i : ℤ) : ℚ) / (u : ℚ)))) ∧
    (aFloor (vUnit r) (((w * (r * j) : ℤ) : ℚ) / (u : ℚ)) ≤
        stdGrid r u w j (i + 1) - stdGrid r u w j i ∧
      stdGrid r u w j (i + 1) - stdGrid r u w j i ≤
        aCeil (vUnit r) (((w * (r * j) : ℤ) : ℚ) / (u : ℚ))) := by
  have hG := (gridFun_spec (admissible_std hr u w)).1.1
  have e1 : (stdProfile r u w).hslope i = (r : ℚ) * (((w * i : ℤ) : ℚ) / (u : ℚ)) := by
    simp only [stdProfile, xyProfile, Profile.hslope]; push_cast; ring
  have e2 : (stdProfile r u w).vslope j = (((w * (r * j) : ℤ) : ℚ) / (u : ℚ)) := by
    simp only [stdProfile, xyProfile, Profile.vslope]; push_cast; ring
  rw [← e1, ← e2]
  exact ⟨hG.1 j i, hG.2 j i⟩

namespace RectData

variable {D : RectData}

/-! ### The numbers of the rectangle -/

theorem t_cast : (D.t : ℤ) = 2 * D.N + D.eps := by unfold t; push_cast; ring

theorem Valid.ell_rel (hD : D.Valid) : D.a * D.ell - D.b * D.h = -1 := by
  have := hD.det; unfold ell h; linear_combination (-1 : ℤ) * this

theorem Valid.g_rel (hD : D.Valid) : D.g * D.ell - D.f * D.h = D.t + 1 := by
  have := hD.det; unfold ell h; linear_combination ((D.t : ℤ) + 1) * this

theorem Valid.c_rel (hD : D.Valid) : D.c * D.ell - D.d * D.h = 1 + D.eps := by
  have h1 := hD.g_rel; have h2 := hD.ell_rel; have h3 := t_cast (D := D)
  unfold c d; linear_combination h1 + 2 * (D.N : ℤ) * h2 + h3

theorem Valid.bc_rel (hD : D.Valid) : D.b * D.c - D.a * D.d = 1 := by
  have := hD.det; unfold c d; linear_combination this

theorem h_sub_c : D.h - D.c = (D.eps + 1) * D.a := by
  have h3 := t_cast (D := D); unfold h c; rw [h3]; ring

theorem Valid.g_le (hD : D.Valid) : D.g ≤ 2 * D.a := by
  have := hD.z_nonneg; have := hD.q_nonneg
  unfold g a; split_ifs <;> omega

theorem Valid.ta_g_pos (hD : D.Valid) : 0 < (D.t : ℤ) * D.a + D.g := by
  have ha := hD.a_pos; have hg := hD.g_nonneg
  rcases hg.lt_or_eq with hg | hg
  · have : (0 : ℤ) ≤ D.t * D.a := by positivity
    omega
  · have hN := hD.g_zero hg.symm
    have h3 := t_cast (D := D)
    have : (2 : ℤ) ≤ D.t := by omega
    nlinarith

theorem Valid.a_lt_h (hD : D.Valid) : D.a < D.h := by
  have := hD.ta_g_pos; unfold h; nlinarith

theorem Valid.c_pos (hD : D.Valid) : 0 < D.c := by
  have ha := hD.a_pos; have hg := hD.g_nonneg
  unfold c
  rcases hg.lt_or_eq with hg | hg
  · have : (0 : ℤ) ≤ 2 * D.N * D.a := by positivity
    omega
  · have hN := hD.g_zero hg.symm
    have : (2 : ℤ) * D.a ≤ 2 * D.N * D.a := by
      have : (1 : ℤ) ≤ D.N := by exact_mod_cast hN
      nlinarith
    omega

theorem Valid.c_lt_h (hD : D.Valid) : D.c < D.h := by
  have := h_sub_c (D := D); have := hD.a_pos
  have : (0 : ℤ) ≤ D.eps := by positivity
  nlinarith

theorem Valid.coprime_ab (hD : D.Valid) : IsCoprime D.a D.b :=
  ⟨-D.f, D.g, by linear_combination hD.det⟩

theorem Valid.coprime_gf (hD : D.Valid) : IsCoprime D.g D.f :=
  ⟨D.b, -D.a, by linear_combination hD.det⟩

theorem Valid.r_pos (hD : D.Valid) : 0 < D.r := by rcases hD.r_cases with h | h <;> omega

theorem Valid.s_pos (hD : D.Valid) : 0 < D.s := by
  unfold s vUnit; rcases hD.r_cases with h | h <;> rw [h] <;> norm_num

theorem Valid.r_dvd_g (hD : D.Valid) : (D.r : ℤ) ∣ D.g := by
  rcases hD.r_cases with hr | hr
  · rw [hr]; exact one_dvd _
  · obtain ⟨⟨m, hm⟩, ⟨n, hn⟩, -⟩ := hD.chart_two hr
    rw [hr]; unfold g; split_ifs
    · unfold a at hm ⊢; exact ⟨D.z + n, by push_cast; omega⟩
    · exact ⟨n, by push_cast; omega⟩

theorem Valid.r_dvd_two_mul (hD : D.Valid) (x : ℤ) : (D.r : ℤ) ∣ 2 * x := by
  rcases hD.r_cases with hr | hr <;> rw [hr]
  · exact one_dvd _
  · exact dvd_mul_right _ _

theorem Valid.r_mul_ix (_hD : D.Valid) {x : ℤ} (hx : (D.r : ℤ) ∣ x) : (D.r : ℤ) * D.ix x = x :=
  Int.mul_ediv_cancel' hx

theorem Valid.r_dvd_uP (hD : D.Valid) (k : ℕ) : (D.r : ℤ) ∣ D.uP k := by
  unfold uP
  exact dvd_add hD.r_dvd_g (by rw [mul_assoc]; exact hD.r_dvd_two_mul _)

theorem Valid.s_dvd_two_mul (hD : D.Valid) (x : ℤ) : (D.s : ℤ) ∣ 2 * x := by
  unfold s vUnit; rcases hD.r_cases with hr | hr <;> rw [hr]
  · exact dvd_mul_right _ _
  · exact one_dvd _

/-- The allowed value `b` is never reached at an abscissa `x = a` (`b` odd in chart one, `a` odd
in chart two, while `x = 2 j`). -/
theorem Valid.not_reach_b (hD : D.Valid) {n j : ℤ} (hn : (D.s : ℤ) * n = D.b)
    (hj : (D.r : ℤ) * j = D.a) : False := by
  unfold s vUnit at hn
  rcases hD.r_cases with hr | hr
  · obtain ⟨⟨k, hk⟩, -, -⟩ := hD.chart_one hr
    rw [hr] at hn; norm_num at hn; omega
  · obtain ⟨⟨k, hk⟩, -, -⟩ := hD.chart_two hr
    rw [hr] at hj; norm_num at hj; omega

/-- The strip profile is admissible (Lemma 9.4 ff.; `a` odd in chart two, `b` odd in chart
one). -/
theorem Valid.admissible_star (hD : D.Valid) : Admissible D.r D.s D.starProfile where
  a_pos := hD.r_pos
  b_pos := hD.s_pos
  exists_axis := ⟨0, 0, Or.inr ⟨0, by simp [starProfile, xyProfile, Profile.vslope]⟩⟩
  integral := by
    have ha : (D.a : ℚ) ≠ 0 := by exact_mod_cast hD.a_pos.ne'
    rintro j i (⟨k, hk⟩ | ⟨k, hk⟩)
    · exfalso
      simp only [starProfile, xyProfile, Profile.hslope] at hk
      have hr : (D.r : ℚ) ≠ 0 := by exact_mod_cast hD.r_pos.ne'
      have h1 : ((2 * (D.b * i) - 1 : ℤ) : ℚ) = ((2 * (D.a * k) : ℤ) : ℚ) := by
        push_cast; field_simp at hk; linear_combination hk
      have h2 : 2 * (D.b * i) - 1 = 2 * (D.a * k) := by exact_mod_cast h1
      omega
    · simp only [starProfile, xyProfile, Profile.vslope] at hk
      have h1 : ((D.r * D.b * j : ℤ) : ℚ) = ((D.s * k * D.a : ℤ) : ℚ) := by
        push_cast; field_simp at hk; linear_combination hk
      have h2 : (D.r : ℤ) * D.b * j = D.s * k * D.a := by exact_mod_cast h1
      have hm : ∃ m : ℤ, (D.r : ℤ) * j = 2 * D.a * m := by
        unfold s vUnit at h2
        rcases hD.r_cases with hr | hr
        · obtain ⟨hb, -, -⟩ := hD.chart_one hr
          rw [hr] at h2; norm_num at h2
          have hdvd : D.a ∣ j * D.b := ⟨2 * k, by linarith⟩
          obtain ⟨m, rfl⟩ := hD.coprime_ab.dvd_of_dvd_mul_right hdvd
          have h3 : D.b * m = 2 * k := by
            have := hD.a_pos
            have : D.a * (D.b * m) = D.a * (2 * k) := by linarith
            exact mul_left_cancel₀ (ne_of_gt hD.a_pos) this
          have hm2 : Even m := by
            have : Even (D.b * m) := ⟨k, by omega⟩
            rcases Int.even_mul.1 this with h | h
            · exact absurd h (Int.not_even_iff_odd.2 hb)
            · exact h
          obtain ⟨m', hm'⟩ := hm2
          exact ⟨m', by rw [hr, hm']; push_cast; ring⟩
        · obtain ⟨⟨c, hc⟩, -, -⟩ := hD.chart_two hr
          rw [hr] at h2; norm_num at h2
          have hdvd : D.a ∣ (2 * j) * D.b := ⟨k, by linarith⟩
          have h2a : D.a ∣ 2 * j := hD.coprime_ab.dvd_of_dvd_mul_right hdvd
          have hco : IsCoprime D.a 2 := ⟨1, -c, by rw [hc]; ring⟩
          have : D.a ∣ j * 2 := by rw [mul_comm]; exact h2a
          obtain ⟨m, rfl⟩ := hco.dvd_of_dvd_mul_right this
          exact ⟨m, by rw [hr]; push_cast; ring⟩
      obtain ⟨m, hm⟩ := hm
      refine ⟨D.s * k * i - m, ?_⟩
      have hm' : ((D.r : ℤ) : ℚ) * j = 2 * D.a * m := by exact_mod_cast hm
      simp only [starProfile, xyProfile, Profile.eval]
      push_cast at hm' ⊢
      have e : (D.r : ℚ) * (-1 / (2 * (D.a : ℚ))) * j = -m := by
        rw [show (D.r : ℚ) * (-1 / (2 * (D.a : ℚ))) * j = -((D.r * j) / (2 * D.a)) by ring, hm']
        field_simp
      rw [e]
      linear_combination (i : ℚ) * hk

end RectData

end

end FLatticePaper.Section9.SlopeGrid
