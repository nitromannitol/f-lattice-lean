import FLatticePaper.Section9.SlopeGrid.ChartSupportCases

/-! # Support and axes of the rectangle rule (the proof of Lemma 9.4)

Every candidate has support everywhere and equals `L` on the axes of `L`. -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper

noncomputable section

namespace RectData

variable {D : RectData}

/-- Support of a candidate at every point of the fundamental domain off the axes: for `P` the
box `-c < x < 2a + c`, for `H` the column `0 ≤ x ≤ 2a`, the right block below `h - a` and the
left block above `h - a`. -/
private theorem Valid.supp_dom (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V) {j i : ℤ}
    (hi0 : 0 < i) (hi1 : i < D.h)
    (hdom : (D.eps = 0 ∧ -D.c < (D.r : ℤ) * j ∧ (D.r : ℤ) * j < 2 * D.a + D.c) ∨
      (D.eps = 1 ∧ ((0 ≤ (D.r : ℤ) * j ∧ (D.r : ℤ) * j ≤ 2 * D.a) ∨
        (2 * D.a < (D.r : ℤ) * j ∧ (D.r : ℤ) * j < 2 * D.a + D.c ∧ i ≤ D.h - D.a) ∨
        (-D.c < (D.r : ℤ) * j ∧ (D.r : ℤ) * j < 0 ∧ D.h - D.a < i)))) :
    SuppAt_spt D.r D.s V j i := by
  have hF := hD.facts_spt hi0 hi1 hdom
  rcases lt_trichotomy ((D.r : ℤ) * j) (2 * D.a - D.q) with hc0 | hc0 | hc0
  · rcases lt_trichotomy ((D.r : ℤ) * j) (0) with hc1 | hc1 | hc1
    · rcases lt_trichotomy (i) (D.h - D.a) with hc2 | hc2 | hc2
      · exact hD.supLeaf0_spt hV hF hc0 hc1 hc2
      · exact hD.supLeaf1_spt hV hF hc0 hc1 hc2
      · exact hD.supLeaf2_spt hV hF hc0 hc1 hc2
    · rcases lt_trichotomy (i) (D.h - D.a) with hc2 | hc2 | hc2
      · by_cases hc3 : D.q = 0
        · exact hD.supLeaf3_spt hV hF hc0 hc1 hc2 hc3
        · exact hD.supLeaf4_spt hV hF hc0 hc1 hc2 hc3
      · rcases lt_trichotomy (i) (D.a) with hc3 | hc3 | hc3
        · exact hD.supLeaf5_spt hV hF hc0 hc1 hc2 hc3
        · exact hD.supLeaf6_spt hV hF hc0 hc1 hc2 hc3
        · by_cases hc4 : D.q = 0
          · exact hD.supLeaf7_spt hV hF hc0 hc1 hc2 hc3 hc4
          · exact hD.supLeaf8_spt hV hF hc0 hc1 hc2 hc3 hc4
      · exact hD.supLeaf9_spt hV hF hc0 hc1 hc2
    · rcases lt_trichotomy ((D.r : ℤ) * j) (2 * D.a - D.g) with hc2 | hc2 | hc2
      · rcases lt_trichotomy (i) (D.h - D.a) with hc3 | hc3 | hc3
        · rcases lt_trichotomy (i) (D.g) with hc4 | hc4 | hc4
          · rcases lt_trichotomy ((D.r : ℤ) * j) (D.q) with hc5 | hc5 | hc5
            · exact hD.supLeaf10_spt hV hF hc0 hc1 hc2 hc3 hc4 hc5
            · exact hD.supLeaf11_spt hV hF hc0 hc1 hc2 hc3 hc4 hc5
            · exact hD.supLeaf12_spt hV hF hc0 hc1 hc2 hc3 hc4 hc5
          · rcases lt_trichotomy ((D.r : ℤ) * j) (D.q) with hc5 | hc5 | hc5
            · exact hD.supLeaf13_spt hV hF hc0 hc1 hc2 hc3 hc4 hc5
            · exact hD.supLeaf14_spt hV hF hc0 hc1 hc2 hc3 hc4 hc5
            · exact hD.supLeaf15_spt hV hF hc0 hc1 hc2 hc3 hc4 hc5
          · exact hD.supLeaf16_spt hV hF hc0 hc1 hc2 hc3 hc4
        · exact hD.supLeaf17_spt hV hF hc0 hc1 hc2 hc3
        · exact hD.supLeaf18_spt hV hF hc0 hc1 hc2 hc3
      · rcases lt_trichotomy (i) (D.g) with hc3 | hc3 | hc3
        · exact hD.supLeaf19_spt hV hF hc0 hc1 hc2 hc3
        · exact hD.supLeaf20_spt hV hF hc0 hc1 hc2 hc3
        · rcases lt_trichotomy (i) (D.h - D.g) with hc4 | hc4 | hc4
          · exact hD.supLeaf21_spt hV hF hc0 hc1 hc2 hc3 hc4
          · exact hD.supLeaf22_spt hV hF hc0 hc1 hc2 hc3 hc4
          · exact hD.supLeaf23_spt hV hF hc0 hc1 hc2 hc3 hc4
      · rcases lt_trichotomy (i) (D.g) with hc3 | hc3 | hc3
        · exact hD.supLeaf24_spt hV hF hc0 hc1 hc2 hc3
        · exact hD.supLeaf25_spt hV hF hc0 hc1 hc2 hc3
        · rcases lt_trichotomy (i) (D.h - D.g) with hc4 | hc4 | hc4
          · exact hD.supLeaf26_spt hV hF hc0 hc1 hc2 hc3 hc4
          · exact hD.supLeaf27_spt hV hF hc0 hc1 hc2 hc3 hc4
          · exact hD.supLeaf28_spt hV hF hc0 hc1 hc2 hc3 hc4
  · by_cases hc1 : D.q = 0
    · exact hD.supLeaf29_spt hV hF hc0 hc1
    · rcases lt_trichotomy ((D.r : ℤ) * j) (2 * D.a - D.g) with hc2 | hc2 | hc2
      · exact hD.supLeaf30_spt hV hF hc0 hc1 hc2
      · rcases lt_trichotomy (i) (D.a) with hc3 | hc3 | hc3
        · exact hD.supLeaf31_spt hV hF hc0 hc1 hc2 hc3
        · rcases lt_trichotomy (i) (D.h - D.a) with hc4 | hc4 | hc4
          · by_cases hc5 : D.z = 0
            · exact hD.supLeaf32_spt hV hF hc0 hc1 hc2 hc3 hc4 hc5
            · exact hD.supLeaf33_spt hV hF hc0 hc1 hc2 hc3 hc4 hc5
          · exact hD.supLeaf34_spt hV hF hc0 hc1 hc2 hc3 hc4
          · exact hD.supLeaf35_spt hV hF hc0 hc1 hc2 hc3 hc4
        · rcases lt_trichotomy (i) (D.h - D.a) with hc4 | hc4 | hc4
          · exact hD.supLeaf36_spt hV hF hc0 hc1 hc2 hc3 hc4
          · by_cases hc5 : D.z = 0
            · exact hD.supLeaf37_spt hV hF hc0 hc1 hc2 hc3 hc4 hc5
            · exact hD.supLeaf38_spt hV hF hc0 hc1 hc2 hc3 hc4 hc5
          · exact hD.supLeaf39_spt hV hF hc0 hc1 hc2 hc3 hc4
      · rcases lt_trichotomy (i) (D.h - D.g) with hc3 | hc3 | hc3
        · rcases lt_trichotomy (i) (D.g) with hc4 | hc4 | hc4
          · exact hD.supLeaf40_spt hV hF hc0 hc1 hc2 hc3 hc4
          · exact hD.supLeaf41_spt hV hF hc0 hc1 hc2 hc3 hc4
          · exact hD.supLeaf42_spt hV hF hc0 hc1 hc2 hc3 hc4
        · exact hD.supLeaf43_spt hV hF hc0 hc1 hc2 hc3
        · exact hD.supLeaf44_spt hV hF hc0 hc1 hc2 hc3
  · rcases lt_trichotomy (i) (D.a) with hc1 | hc1 | hc1
    · exact hD.supLeaf45_spt hV hF hc0 hc1
    · exact hD.supLeaf46_spt hV hF hc0 hc1
    · rcases lt_trichotomy ((D.r : ℤ) * j) (2 * D.a) with hc2 | hc2 | hc2
      · rcases lt_trichotomy (i) (D.h - D.g) with hc3 | hc3 | hc3
        · exact hD.supLeaf47_spt hV hF hc0 hc1 hc2 hc3
        · exact hD.supLeaf48_spt hV hF hc0 hc1 hc2 hc3
        · exact hD.supLeaf49_spt hV hF hc0 hc1 hc2 hc3
      · exact hD.supLeaf50_spt hV hF hc0 hc1 hc2
      · rcases lt_trichotomy (i) (D.h - D.a) with hc3 | hc3 | hc3
        · exact hD.supLeaf51_spt hV hF hc0 hc1 hc2 hc3
        · rcases lt_trichotomy (i) (D.a + D.c) with hc4 | hc4 | hc4
          · exact hD.supLeaf52_spt hV hF hc0 hc1 hc2 hc3 hc4
          · exact hD.supLeaf53_spt hV hF hc0 hc1 hc2 hc3 hc4
          · exact hD.supLeaf54_spt hV hF hc0 hc1 hc2 hc3 hc4
        · exact hD.supLeaf55_spt hV hF hc0 hc1 hc2 hc3

/-! ### Support everywhere -/

/-- Points of the axes have support: the candidate equals `L` along the whole axis, whose
slope is allowed. -/
private theorem suppAt_of_axisL {a b : ℕ} {L : Profile} {V : ℤ → ℤ → ℤ}
    (hAx : ∀ j i, OnAxis a b L j i → (V j i : ℚ) = L.eval j i) {j i : ℤ}
    (hax : OnAxis a b L j i) : SuppAt_spt a b V j i := by
  rcases hax with ⟨k, hk⟩ | ⟨k, hk⟩
  · have e : ∀ j', (V j' i : ℚ) = L.eval j' i := fun j' => hAx j' i (Or.inl ⟨k, hk⟩)
    have d : ∀ j', V (j' + 1) i - V j' i = (a : ℤ) * k := by
      intro j'
      have : ((V (j' + 1) i - V j' i : ℤ) : ℚ) = (a : ℚ) * k := by
        push_cast; rw [e, e, ← hk]; simp only [Profile.eval, Profile.hslope]; push_cast; ring
      exact_mod_cast this
    refine suppAt_h_spt (k := k) ?_ ?_
    · have := d (j - 1); rw [sub_add_cancel] at this; rw [this]
    · rw [d j]
  · have e : ∀ i', (V j i' : ℚ) = L.eval j i' := fun i' => hAx j i' (Or.inr ⟨k, hk⟩)
    have d : ∀ i', V j (i' + 1) - V j i' = (b : ℤ) * k := by
      intro i'
      have : ((V j (i' + 1) - V j i' : ℤ) : ℚ) = (b : ℚ) * k := by
        push_cast; rw [e, e, ← hk]; simp only [Profile.eval, Profile.vslope]; push_cast; ring
      exact_mod_cast this
    refine suppAt_v_spt (k := k) ?_ ?_
    · have := d (i - 1); rw [sub_add_cancel] at this; rw [this]
    · rw [d i]

/-- **Support** (the proof of Lemma 9.4): every candidate has support everywhere. -/
private theorem Valid.candSupport (hD : D.Valid) (hcov : D.Coverage) : D.CandSupport := by
  intro V hV j i
  have hAx : ∀ j i, OnAxis D.r D.s D.childProfile j i → (V j i : ℚ) = D.childProfile.eval j i :=
    fun j i h => hD.candAxis_spt hcov V hV j i h
  have hh := hD.h_pos
  have ha := hD.a_pos
  have hc := hD.c_pos
  have hce := hD.c_eq_h_spt
  have he := hD.eps_le
  have hr0 : (0 : ℤ) < D.r := by exact_mod_cast r_pos_of hD.r_cases
  have hPJ := hD.r_mul_perJ_spt
  -- the vertical reduction
  have hdi := Int.mul_ediv_add_emod i D.h
  have hi0 := Int.emod_nonneg i hh.ne'
  have hi1 := Int.emod_lt_of_pos i hh
  set i' := i % D.h with hi'
  have hiI : i + (-(i / D.h)) * D.perI = i' := by unfold perI; linear_combination (-1 : ℤ) * hdi
  -- the horizontal reduction into `[x₀, x₀ + r perJ)`
  have hred : ∀ x0 : ℤ, (D.r : ℤ) * D.ix x0 = x0 → ∃ k : ℤ, x0 ≤ (D.r : ℤ) * (j + k * D.perJ) ∧
      (D.r : ℤ) * (j + k * D.perJ) < x0 + D.r * D.perJ := by
    intro x0 hx0
    have hP0 : 0 < D.perJ := by
      by_contra hneg
      have : (D.r : ℤ) * D.perJ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr0.le (by omega)
      rw [hPJ] at this; split_ifs at this <;> omega
    have hd := Int.mul_ediv_add_emod (j - D.ix x0) D.perJ
    have he0 := Int.emod_nonneg (j - D.ix x0) hP0.ne'
    have he1 := Int.emod_lt_of_pos (j - D.ix x0) hP0
    refine ⟨-((j - D.ix x0) / D.perJ), ?_, ?_⟩
    · have hj : j + -((j - D.ix x0) / D.perJ) * D.perJ = D.ix x0 + (j - D.ix x0) % D.perJ := by
        linear_combination (-1 : ℤ) * hd
      rw [hj, mul_add, hx0]
      have : 0 ≤ (D.r : ℤ) * ((j - D.ix x0) % D.perJ) := mul_nonneg hr0.le he0
      omega
    · have hj : j + -((j - D.ix x0) / D.perJ) * D.perJ = D.ix x0 + (j - D.ix x0) % D.perJ := by
        linear_combination (-1 : ℤ) * hd
      rw [hj, mul_add, hx0]
      have : (D.r : ℤ) * ((j - D.ix x0) % D.perJ) < D.r * D.perJ :=
        mul_lt_mul_of_pos_left he1 hr0
      omega
  -- support at the reduced point
  have hrow : ∀ j', SuppAt_spt D.r D.s V j' 0 := fun j' =>
    suppAt_of_axisL hAx (Or.inl ⟨0, by simp [Profile.hslope, childProfile, xyProfile]⟩)
  rcases (by omega : D.eps = 0 ∨ D.eps = 1) with e | e
  · have hcd : (D.r : ℤ) ∣ D.c := by
      unfold c
      rw [show 2 * (D.N : ℤ) * D.a = D.N * (2 * D.a) by ring]
      exact dvd_add hD.r_dvd_g (Dvd.dvd.mul_left hD.r_dvd_two_a _)
    have hx0 : (D.r : ℤ) * D.ix (-D.c) = -D.c := hD.r_mul_ix (dvd_neg.2 hcd)
    obtain ⟨k, hk0, hk1⟩ := hred (-D.c) hx0
    rw [hPJ, if_pos e] at hk1
    rw [e] at hce; push_cast at hce
    apply hD.suppAt_of_period_spt hV.2 k (-(i / D.h))
    rw [hiI]
    by_cases hz : i' = 0
    · rw [hz]; exact hrow _
    by_cases hxc : (D.r : ℤ) * (j + k * D.perJ) = -D.c
    · -- the column `x = -c` is an axis with slope `-d`
      obtain ⟨d', hd'⟩ := hD.s_dvd_d
      refine suppAt_of_axisL hAx (Or.inr ⟨-d', ?_⟩)
      have hhq : (D.h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
      have hdet : (D.b : ℚ) * D.h - D.a * D.ell = 1 := by exact_mod_cast hD.det_h
      have hx : ((D.r : ℤ) * (j + k * D.perJ) : ℚ) = D.a - D.h := by
        have : (D.r : ℤ) * (j + k * D.perJ) = D.a - D.h := by linarith
        exact_mod_cast this
      have hl : (D.ell : ℚ) = D.b + d' * (vUnit D.r : ℚ) := by
        have : D.ell = D.b + D.d := by unfold ell d t; rw [e]; push_cast; ring
        rw [hd'] at this; exact_mod_cast (by rw [this]; ring)
      simp only [Profile.vslope, childProfile, xyProfile]
      push_cast at hx ⊢
      rw [show (D.r : ℚ) * (D.ell / D.h) * (j + k * D.perJ) =
        D.ell / D.h * ((D.r : ℚ) * (j + k * D.perJ)) by ring, hx]
      field_simp
      have hsv : (D.s : ℚ) = (vUnit D.r : ℚ) := rfl
      rw [hl] at hdet ⊢
      rw [hsv]
      first
        | linear_combination hdet | linear_combination (-1 : ℚ) * hdet
        | linear_combination 2 * hdet | linear_combination (-2 : ℚ) * hdet
    · exact hD.supp_dom hV (by omega) hi1 (Or.inl ⟨e, by omega, by omega⟩)
  · have hx0 : (D.r : ℤ) * D.ix 0 = 0 := by simp [ix]
    obtain ⟨k, hk0, hk1⟩ := hred 0 hx0
    rw [hPJ, if_neg (by omega), one_mul] at hk1
    rw [e] at hce; push_cast at hce
    by_cases hz : i' = 0
    · apply hD.suppAt_of_period_spt hV.2 k (-(i / D.h))
      rw [hiI, hz]; exact hrow _
    by_cases hcorner : 2 * D.a < (D.r : ℤ) * (j + k * D.perJ) ∧ D.h - D.a < i'
    · apply hD.suppAt_of_period_spt hV.2 (k - 1) (-(i / D.h))
      rw [hiI]
      have hj : (D.r : ℤ) * (j + (k - 1) * D.perJ) = D.r * (j + k * D.perJ) - D.h := by
        rw [show j + (k - 1) * D.perJ = j + k * D.perJ - D.perJ by ring, mul_sub, hPJ,
          if_neg (by omega), one_mul]
      exact hD.supp_dom hV (by omega) hi1 (Or.inr ⟨e, Or.inr (Or.inr
        ⟨by rw [hj]; linarith, by rw [hj]; linarith, hcorner.2⟩)⟩)
    · apply hD.suppAt_of_period_spt hV.2 k (-(i / D.h))
      rw [hiI]
      exact hD.supp_dom hV (by omega) hi1 (Or.inr ⟨e, by
        by_cases hx : (D.r : ℤ) * (j + k * D.perJ) ≤ 2 * D.a
        · exact Or.inl ⟨hk0, hx⟩
        · exact Or.inr (Or.inl ⟨by omega, by linarith, by
            by_contra hc; exact hcorner ⟨by omega, by omega⟩⟩)⟩)

end RectData

/-- **Support and axes** (the proof of Lemma 9.4): for valid data whose pieces cover the plane modulo the
periods, every candidate (a function equal to every piece on its region, with the increments of
`L` along the periods) has support everywhere and equals `L` on the axes of `L`. -/
theorem supportStatement : SupportStatement :=
  fun _ hD _ _ _ _ _ hcov => ⟨hD.candSupport hcov, hD.candAxis_spt hcov⟩

end

end FLatticePaper.Section9.SlopeGrid
