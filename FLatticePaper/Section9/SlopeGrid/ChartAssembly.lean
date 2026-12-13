import FLatticePaper.Section9.SlopeGrid.ChartRect

/-! # Assembly of the rectangle rule (the proof of Lemma 9.4)

From the clauses of the proof (agreement modulo the periods, coverage, slope bounds, support and
axes) the candidate `V` is built: reduce a point modulo the periods into a covered square and take
the piece's reading there, corrected by the increment of the child's profile `L`. It has the
difference bounds, support, agrees with `L` on the axes, and `L - V` is periodic, hence bounded.
So `V` is the grid function of `L` (Lemma "grid"), and `V` equals every piece on its region. -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper

noncomputable section

/-- A horizontal unit step of the profile is its horizontal slope. -/
theorem Profile.eval_succ_j (L : Profile) (j i : ℤ) :
    L.eval (j + 1) i - L.eval j i = L.hslope i := by
  simp only [Profile.eval, Profile.hslope]; push_cast; ring

/-- A vertical unit step of the profile is its vertical slope. -/
theorem Profile.eval_succ_i (L : Profile) (j i : ℤ) :
    L.eval j (i + 1) - L.eval j i = L.vslope j := by
  simp only [Profile.eval, Profile.vslope]; push_cast; ring

namespace RectData

variable {D : RectData}

/-- The factor `2` (for `P`) or `1` (for `H`) of the horizontal period `perJ` in `x`-units. -/
def perC (D : RectData) : ℤ := if D.eps = 0 then 2 else 1

/-- The size `a` of the odd parent at `v δ` is positive. -/
theorem Valid.a_pos (hD : D.Valid) : 0 < D.a := by
  have := hD.z_nonneg; have := hD.q_nonneg
  rcases hD.r_cases with h | h
  · have := (hD.chart_one h).2.2; unfold a; omega
  · have := (hD.chart_two h).2.2; unfold a; omega

/-- The size `g` of the even parent at `v δ` is nonnegative. -/
theorem Valid.g_nonneg (hD : D.Valid) : 0 ≤ D.g := by
  have := hD.a_pos; have := hD.z_nonneg; have := hD.q_nonneg
  unfold g; split_ifs <;> omega

/-- The size `h` of the child is positive. -/
theorem Valid.h_pos (hD : D.Valid) : 0 < D.h := by
  have := hD.a_pos; have := hD.g_nonneg
  have ht : (0 : ℤ) ≤ (D.t : ℤ) := by positivity
  unfold h; nlinarith

/-- For `H`, `t + 1` is even. -/
theorem t_add_one_of_eps (hD : D.Valid) (he : D.eps ≠ 0) : (D.t : ℤ) + 1 = 2 * (D.N + 1) := by
  have := hD.eps_le
  unfold t; push_cast; omega

/-- In chart two, `h` is even for `H`. -/
theorem two_dvd_h (hD : D.Valid) (hr : D.r = 2) (he : D.eps ≠ 0) : (2 : ℤ) ∣ D.h := by
  obtain ⟨ha, hq, -⟩ := hD.chart_two hr
  have hg : (2 : ℤ) ∣ D.g := by
    obtain ⟨m, hm⟩ := ha; obtain ⟨n, hn⟩ := hq
    unfold g; split_ifs
    · unfold a at hm ⊢; exact ⟨D.z + n, by omega⟩
    · exact ⟨n, by omega⟩
  unfold h; rw [t_add_one_of_eps hD he]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right 2 _) _) hg

/-- In chart one, `ℓ` is even for `H`. -/
theorem two_dvd_ell (hD : D.Valid) (hr : D.r = 1) (he : D.eps ≠ 0) : (2 : ℤ) ∣ D.ell := by
  obtain ⟨-, hf, -⟩ := hD.chart_one hr
  unfold ell; rw [t_add_one_of_eps hD he]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right 2 _) _) (even_iff_two_dvd.1 hf)

/-- `r · perJ = 2h` for `P` and `h` for `H`. -/
theorem r_mul_perJ (hD : D.Valid) : (D.r : ℤ) * D.perJ = D.perC * D.h := by
  unfold perJ ix perC
  rcases hD.r_cases with hr | hr <;> rw [hr] <;> split_ifs with he
  · push_cast; rw [Int.ediv_one]; ring
  · push_cast; rw [Int.ediv_one]
  · push_cast; rw [Int.mul_ediv_cancel_left _ (by norm_num)]
  · push_cast; rw [Int.mul_ediv_cancel' (two_dvd_h hD hr he)]; ring

/-- The horizontal period is positive. -/
theorem perJ_pos (hD : D.Valid) : 0 < D.perJ := by
  have h1 := r_mul_perJ hD
  have h2 := hD.h_pos
  have hc : 0 < D.perC := by unfold perC; split_ifs <;> norm_num
  have hr : (0 : ℤ) < D.r := by rcases hD.r_cases with h | h <;> rw [h] <;> norm_num
  by_contra hn
  have hn := not_lt.1 hn
  nlinarith [mul_pos hc h2]

/-- `ℓ · (r perJ / h)` is a multiple of the vertical unit `s`. -/
theorem s_dvd_ell_perC (hD : D.Valid) : (D.s : ℤ) ∣ D.ell * D.perC := by
  unfold s vUnit perC
  rcases hD.r_cases with hr | hr <;> rw [hr] <;> split_ifs with he
  · exact Dvd.intro_left _ rfl
  · obtain ⟨m, hm⟩ := two_dvd_ell hD hr he; exact ⟨m, by rw [hm]; norm_num⟩
  · exact ⟨D.ell * 2, by norm_num⟩
  · exact ⟨D.ell, by norm_num⟩

/-- The increments of the child's profile along multiples of the periods are integers. -/
theorem childProfile_inc (hD : D.Valid) (j i k l : ℤ) : ∃ n : ℤ,
    (n : ℚ) = D.childProfile.eval (j + k * D.perJ) (i + l * D.perI) - D.childProfile.eval j i := by
  have hP : ((D.r : ℤ) : ℚ) * D.perJ = D.perC * D.h := by exact_mod_cast r_mul_perJ hD
  have hh : (D.h : ℚ) ≠ 0 := by exact_mod_cast hD.h_pos.ne'
  have hu : (D.h : ℚ)⁻¹ * D.h = 1 := inv_mul_cancel₀ hh
  refine ⟨D.r * D.ell * l * j + D.ell * D.perC * k * i + D.ell * D.perC * k * l * D.h + l, ?_⟩
  simp only [childProfile, xyProfile_eval, perI]
  push_cast at hP ⊢
  rw [div_eq_mul_inv, div_eq_mul_inv]
  linear_combination (-(D.ell * i * k * (D.h : ℚ)⁻¹ + D.ell * (D.h : ℚ)⁻¹ * l * D.h * k)) * hP +
    (-(D.ell * i * k * D.perC + D.r * D.ell * l * j + D.ell * l * D.h * k * D.perC + l)) * hu

/-- The horizontal slope of `L` changes by the multiple `r ℓ l` of `r` along `l` vertical
periods. -/
theorem childProfile_hslope (hD : D.Valid) (i l : ℤ) :
    D.childProfile.hslope (i + l * D.perI) =
      D.childProfile.hslope i + (((D.r : ℤ) * (D.ell * l) : ℤ) : ℚ) := by
  have hh : (D.h : ℚ) ≠ 0 := by exact_mod_cast hD.h_pos.ne'
  simp only [childProfile, xyProfile, Profile.hslope, perI]
  push_cast
  field_simp
  ring

/-- The vertical slope of `L` changes by a multiple of `s` along horizontal periods. -/
theorem childProfile_vslope (hD : D.Valid) (j k : ℤ) : ∃ n : ℤ,
    D.childProfile.vslope (j + k * D.perJ) =
      D.childProfile.vslope j + (((D.s : ℤ) * n : ℤ) : ℚ) := by
  obtain ⟨m, hm⟩ := s_dvd_ell_perC hD
  have hP : ((D.r : ℤ) : ℚ) * D.perJ = D.perC * D.h := by exact_mod_cast r_mul_perJ hD
  have hm' : ((D.ell : ℤ) : ℚ) * D.perC = (D.s : ℚ) * m := by exact_mod_cast hm
  have hh : (D.h : ℚ) ≠ 0 := by exact_mod_cast hD.h_pos.ne'
  have hu : (D.h : ℚ)⁻¹ * D.h = 1 := inv_mul_cancel₀ hh
  refine ⟨m * k, ?_⟩
  simp only [childProfile, xyProfile, Profile.vslope]
  push_cast at hP hm' ⊢
  rw [div_eq_mul_inv]
  linear_combination (D.ell * (D.h : ℚ)⁻¹ * k) * hP + (D.ell * D.perC * k) * hu + k * hm'

end RectData

open RectData in
/-- **Assembly** (the proof of Lemma 9.4): from agreement modulo the periods, coverage, the slope bounds,
support and the axes, the child's grid equals every piece on its region. -/
theorem assemblyStatement : AssemblyStatement := by
  intro D hD hadm hagree hcov hslope hsupp haxis
  set L := D.childProfile with hL
  have hInc := childProfile_inc hD
  choose nI hnI using hInc
  choose kk ll PP hPP hsq using hcov
  set V : ℤ → ℤ → ℤ := fun j i =>
    (PP j i).val (j + kk j i * D.perJ) (i + ll j i * D.perI) - nI j i (kk j i) (ll j i)
    with hVdef
  have hV : ∀ j i, (V j i : ℚ) = (PP j i).val (j + kk j i * D.perJ) (i + ll j i * D.perI) -
      L.eval (j + kk j i * D.perJ) (i + ll j i * D.perI) + L.eval j i := by
    intro j i; simp only [hVdef]; push_cast; rw [hnI]; ring
  clear_value V
  have hmem : ∀ j i, (j + kk j i * D.perJ, i + ll j i * D.perI) ∈ (PP j i).region :=
    fun j i => hsq j i (by simp [square])
  have hrep : ∀ j i k l : ℤ, ∀ P ∈ D.pieces, ∀ j' i', j' = j + k * D.perJ →
      i' = i + l * D.perI → (j', i') ∈ P.region →
        (V j i : ℚ) = P.val j' i' - L.eval j' i' + L.eval j i := by
    intro j i k l P hP j' i' hj hi hm
    have := hagree (PP j i) (hPP j i) P hP _ (hmem j i) (k - kk j i) (l - ll j i)
    have e1 : j + kk j i * D.perJ + (k - kk j i) * D.perJ = j' := by rw [hj]; ring
    have e2 : i + ll j i * D.perI + (l - ll j i) * D.perI = i' := by rw [hi]; ring
    simp only [e1, e2] at this
    have := this hm
    rw [hV]; linarith
  -- the candidate
  have hcand : D.Candidate V := by
    refine ⟨fun P hP p hp => ?_, fun j i => ⟨?_, ?_⟩⟩
    · have := hrep p.1 p.2 0 0 P hP p.1 p.2 (by ring) (by ring) hp
      exact_mod_cast (by linarith : (V p.1 p.2 : ℚ) = P.val p.1 p.2)
    · have := hrep (j + D.perJ) i (kk j i - 1) (ll j i) (PP j i) (hPP j i) _ _ (by ring) rfl
        (hmem j i)
      rw [this, hV]; ring
    · have := hrep j (i + D.perI) (kk j i) (ll j i - 1) (PP j i) (hPP j i) _ _ rfl (by ring)
        (hmem j i)
      rw [this, hV]; ring
  -- difference bounds
  have hdiff : DiffBounds D.r D.s L V := by
    refine ⟨fun j i => ?_, fun j i => ?_⟩
    · have hm1 : (j + kk j i * D.perJ + 1, i + ll j i * D.perI) ∈ (PP j i).region :=
        hsq j i (by simp [square])
      have h1 := hrep (j + 1) i (kk j i) (ll j i) (PP j i) (hPP j i) _ _ (by ring) rfl hm1
      have h0 := hV j i
      have hb := (hslope _ (hPP j i)).1 _ _ (hmem j i) hm1
      have hs := childProfile_hslope hD i (ll j i)
      have e1 := L.eval_succ_j j i
      have e2 := L.eval_succ_j (j + kk j i * D.perJ) (i + ll j i * D.perI)
      have hq : ((V (j + 1) i - V j i : ℤ) : ℚ) =
          (((PP j i).val (j + kk j i * D.perJ + 1) (i + ll j i * D.perI) -
            (PP j i).val (j + kk j i * D.perJ) (i + ll j i * D.perI) -
            (D.r : ℤ) * (D.ell * ll j i) : ℤ) : ℚ) := by
        push_cast at hs ⊢; rw [h1, h0]; linarith
      have hz := Int.cast_injective hq
      rw [← hL] at hb
      rw [hs, aFloor_add_int (dvd_mul_right _ _), aCeil_add_int (dvd_mul_right _ _)] at hb
      constructor <;> linarith [hb.1, hb.2]
    · have hm1 : (j + kk j i * D.perJ, i + ll j i * D.perI + 1) ∈ (PP j i).region :=
        hsq j i (by simp [square])
      have h1 := hrep j (i + 1) (kk j i) (ll j i) (PP j i) (hPP j i) _ _ rfl (by ring) hm1
      have h0 := hV j i
      have hb := (hslope _ (hPP j i)).2 _ _ (hmem j i) hm1
      obtain ⟨n, hs⟩ := childProfile_vslope hD j (kk j i)
      have e1 := L.eval_succ_i j i
      have e2 := L.eval_succ_i (j + kk j i * D.perJ) (i + ll j i * D.perI)
      have hq : ((V j (i + 1) - V j i : ℤ) : ℚ) =
          (((PP j i).val (j + kk j i * D.perJ) (i + ll j i * D.perI + 1) -
            (PP j i).val (j + kk j i * D.perJ) (i + ll j i * D.perI) -
            (D.s : ℤ) * n : ℤ) : ℚ) := by
        push_cast at hs ⊢; rw [h1, h0]; linarith
      have hz := Int.cast_injective hq
      rw [← hL] at hb
      rw [hs, aFloor_add_int (dvd_mul_right _ _), aCeil_add_int (dvd_mul_right _ _)] at hb
      constructor <;> linarith [hb.1, hb.2]
  -- bounded deficit
  have hshift : ∀ j i k l : ℤ, L.eval (j + k * D.perJ) (i + l * D.perI) -
      (V (j + k * D.perJ) (i + l * D.perI) : ℚ) = L.eval j i - V j i := by
    intro j i k l
    have := hrep (j + k * D.perJ) (i + l * D.perI) (kk j i - k) (ll j i - l) (PP j i) (hPP j i)
      _ _ (by ring) (by ring) (hmem j i)
    rw [this, hV]; ring
  have hJ := perJ_pos hD
  have hI : 0 < D.perI := hD.h_pos
  have hbdd : ∃ B : ℚ, ∀ j i, |L.eval j i - V j i| ≤ B := by
    refine ⟨∑ p ∈ Finset.Ico 0 D.perJ ×ˢ Finset.Ico 0 D.perI, |L.eval p.1 p.2 - V p.1 p.2|,
      fun j i => ?_⟩
    have := hshift (j % D.perJ) (i % D.perI) (j / D.perJ) (i / D.perI)
    have ej : j % D.perJ + j / D.perJ * D.perJ = j := Int.emod_add_ediv_mul j D.perJ
    have ei : i % D.perI + i / D.perI * D.perI = i := Int.emod_add_ediv_mul i D.perI
    rw [ej, ei] at this
    have hmemF : (j % D.perJ, i % D.perI) ∈ Finset.Ico 0 D.perJ ×ˢ Finset.Ico 0 D.perI := by
      simp only [Finset.mem_product, Finset.mem_Ico]
      exact ⟨⟨Int.emod_nonneg _ hJ.ne', Int.emod_lt_of_pos _ hJ⟩,
        ⟨Int.emod_nonneg _ hI.ne', Int.emod_lt_of_pos _ hI⟩⟩
    calc |L.eval j i - V j i|
        = |L.eval (j % D.perJ) (i % D.perI) - V (j % D.perJ) (i % D.perI)| := by rw [this]
      _ ≤ ∑ p ∈ Finset.Ico 0 D.perJ ×ˢ Finset.Ico 0 D.perI, |L.eval p.1 p.2 - V p.1 p.2| := by
          have key := Finset.single_le_sum
            (f := fun p : ℤ × ℤ => |L.eval p.1 p.2 - (V p.1 p.2 : ℚ)|)
            (fun _ _ => abs_nonneg _) hmemF
          exact key
  have hG : IsGridFun D.r D.s L V :=
    ⟨⟨hdiff, hsupp V hcand⟩, haxis V hcand, hbdd⟩
  have heq := eq_gridFun hadm.1 hG
  intro P hP p hp
  show gridFun D.r D.s L p.1 p.2 = P.val p.1 p.2
  rw [← heq]
  exact hcand.1 P hP p hp

end

end FLatticePaper.Section9.SlopeGrid
