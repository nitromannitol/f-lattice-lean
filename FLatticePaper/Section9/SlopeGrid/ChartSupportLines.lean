import FLatticePaper.Section9.SlopeGrid.ChartSupportBase

/-! # Support of the rectangle rule: values of candidates and support inside pieces and along
straight lines (the proof of Lemma 9.4) -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper

noncomputable section

namespace RectData

variable {D : RectData}

/-! ### Values of a candidate on the pieces -/

/-- An index `k ≤ n` with `k A ≤ x ≤ k A + A`. -/
theorem exists_idx_spt {A x : ℤ} (hA : 0 < A) (n : ℕ) (h0 : 0 ≤ x)
    (h1 : x ≤ ((n : ℤ) + 1) * A) : ∃ k : ℕ, k ≤ n ∧ (k : ℤ) * A ≤ x ∧ x ≤ (k : ℤ) * A + A := by
  have hd := Int.mul_ediv_add_emod x A
  have hm0 := Int.emod_nonneg x (ne_of_gt hA)
  have hm1 := Int.emod_lt_of_pos x hA
  set m := x / A
  have hm : 0 ≤ m := Int.ediv_nonneg h0 (le_of_lt hA)
  by_cases hmn : m ≤ n
  · refine ⟨m.toNat, by omega, ?_, ?_⟩ <;> rw [Int.toNat_of_nonneg hm] <;> nlinarith
  · refine ⟨n, le_rfl, ?_, ?_⟩
    · have : ((n : ℤ) + 1) * A ≤ m * A := mul_le_mul_of_nonneg_right (by omega) (le_of_lt hA)
      nlinarith
    · linarith

theorem Valid.ix_uP_spt (hD : D.Valid) (k : ℕ) :
    D.ix (D.uP k) = D.ix D.g + k * D.ix (2 * D.a) := by
  have hr0 : (0 : ℤ) < D.r := by exact_mod_cast r_pos_of hD.r_cases
  have h1 : (D.r : ℤ) * D.ix (D.uP k) = D.uP k := by
    apply hD.r_mul_ix
    unfold uP
    rw [show D.g + 2 * (k : ℤ) * D.a = D.g + k * (2 * D.a) by ring]
    exact dvd_add hD.r_dvd_g (Dvd.dvd.mul_left hD.r_dvd_two_a _)
  have h2 := hD.r_mul_ix hD.r_dvd_g
  have h3 := hD.r_mul_ix_two_a
  apply mul_left_cancel₀ (ne_of_gt hr0)
  rw [h1, mul_add, h2, show (D.r : ℤ) * (k * D.ix (2 * D.a)) = k * (D.r * D.ix (2 * D.a)) by ring,
    h3]
  unfold uP; ring

theorem Valid.std_periodic_k_spt (hD : D.Valid) (k : ℕ) (j i : ℤ) :
    stdGrid D.r D.a D.b (j + k * D.ix (2 * D.a)) i = stdGrid D.r D.a D.b j i + k *
        (2 * D.b) * i := by
  induction k with
  | zero => simp
  | succ n ih =>
    have := hD.stdPeriodic (j + n * D.ix (2 * D.a)) i
    push_cast
    rw [show j + ((n : ℤ) + 1) * D.ix (2 * D.a) = j + n * D.ix (2 * D.a) + D.ix (2 * D.a) by ring,
      this, ih]
    ring

variable (D) in
/-- The one reading of all `P_k`: `R_{a,b}(x - g, y) + f y`. -/
def pRead_spt (j i : ℤ) : ℤ := stdGrid D.r D.a D.b (j - D.ix D.g) i + D.f * i

theorem Valid.cand_P_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V) {j i : ℤ}
    (h1 : D.g ≤ (D.r : ℤ) * j) (h2 : (D.r : ℤ) * j ≤ 2 * D.a + D.c) (h3 : 0 ≤ i) (h4 : i ≤ D.a)
    (hadj : D.adjP j i = 0) : V j i = D.pRead_spt j i := by
  have ha := hD.a_pos
  obtain ⟨k, hk, hk1, hk2⟩ := exists_idx_spt (A := 2 * D.a) (x := (D.r : ℤ) * j - D.g)
      (by omega) D.N
    (by omega) (by unfold c at h2; nlinarith)
  have hm : (D.pieceP k).region (j, i) := by
    simp only [pieceP, xyBox, Set.mem_setOf_eq, uP]
    refine ⟨by nlinarith, by nlinarith, h3, h4⟩
  have := hV.1 _ (mem_pieces_lower_spt (pieceP_mem_spt hk)) _ hm
  rw [this]
  simp only [pieceP, pRead_spt]
  have hp := hD.std_periodic_k_spt k (j - D.ix (D.uP k)) i
  rw [hD.ix_uP_spt k, show j - (D.ix D.g + k * D.ix (2 * D.a)) + k * D.ix
      (2 * D.a) = j - D.ix D.g by
    ring] at hp
  rw [hD.ix_uP_spt k, hp]
  split_ifs <;> simp [hadj] <;> ring

theorem Valid.cand_F_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V) (hg : D.g ≠ 0)
    {j i : ℤ} (h1 : 0 ≤ (D.r : ℤ) * j) (h2 : (D.r : ℤ) * j ≤ D.g) (h3 : 0 ≤ i) (h4 : i ≤ D.g) :
    V j i = stdGrid D.r D.g D.f j i + D.adjF j i :=
  hV.1 _ (mem_pieces_lower_spt (pieceF_mem_spt hg)) (j, i) ⟨h1, h2, h3, h4⟩

theorem candS_spt {V : ℤ → ℤ → ℤ} (hV : D.Candidate V) {j i : ℤ}
    (h1 : 2 * D.a ≤ (D.r : ℤ) * j) (h2 : (D.r : ℤ) * j ≤ 2 * D.a + D.c) (h3 : D.a ≤ i)
    (h4 : i ≤ D.a + D.c) : V j i = D.pieceS.val j i :=
  hV.1 _ (mem_pieces_lower_spt pieceS_mem_spt) (j, i) ⟨h1, h2, h3, h4⟩

/-- `t a = h - a - g`. -/
theorem ta_eq'_spt : (D.t : ℤ) * D.a = D.h - D.a - D.g := by unfold h; ring

theorem Valid.cand_J_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V) (ht : 1 ≤ D.t)
    {j i : ℤ} (hm : (0 ≤ (D.r : ℤ) * j ∧ (D.r : ℤ) * j ≤ 2 * D.a - D.q ∧ D.g ≤ i ∧ i ≤ D.h - D.a) ∨
      (D.q ≤ (D.r : ℤ) * j ∧ (D.r : ℤ) * j ≤ 2 * D.a ∧ D.a ≤ i ∧ i ≤ D.h - D.g)) :
    V j i = D.stripVal j i := by
  have ha := hD.a_pos
  have hta := ta_eq'_spt (D := D)
  have htn : ((D.t - 1 : ℕ) : ℤ) + 1 = D.t := by rw [Nat.cast_sub ht]; push_cast; ring
  rcases hm with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · obtain ⟨k, hk, hk1, hk2⟩ := exists_idx_spt (A := D.a) (x := i - D.g) ha (D.t - 1) (by omega)
      (by rw [htn]; linarith)
    have := hV.1 _ (mem_pieces_J_spt (k := k) (by omega)) (j, i)
      (Or.inl ⟨h1, h2, by linarith, by linarith⟩)
    exact this
  · obtain ⟨k, hk, hk1, hk2⟩ := exists_idx_spt (A := D.a) (x := i - D.a) ha (D.t - 1) (by omega)
      (by rw [htn]; linarith)
    have := hV.1 _ (mem_pieces_J_spt (k := k) (by omega)) (j, i)
      (Or.inr ⟨h1, h2, by linarith, by linarith⟩)
    exact this

theorem candOpp_spt {V : ℤ → ℤ → ℤ} (hV : D.Candidate V) {L : Piece}
    (hL : L ∈ D.lowerPieces) {j i : ℤ} (hm : (D.ix (2 * D.a) - j, D.h - i) ∈ L.region) :
    V j i = L.val (D.ix (2 * D.a) - j) (D.h - i) - D.ell * (2 * D.a - (D.r : ℤ) * j) -
      2 * D.b * (D.h - i) + 2 * D.a * D.ell + 1 :=
  hV.1 _ (mem_pieces_opp_spt hL) (j, i) hm

/-! ### Values of a candidate on the straight lines -/

theorem adjF_pos_spt (hq : 0 < D.q) (j i : ℤ) : D.adjF j i = 0 := by
  simp [adjF, hq.ne']

theorem adjP_pos_spt (hq : 0 < D.q) (j i : ℤ) : D.adjP j i = 0 := by
  simp [adjP, hq.ne']

theorem stripVal_pos_spt (hq : 0 < D.q) (j i : ℤ) : D.stripVal j i = D.starGrid j i := by
  simp [stripVal, adjJ, hq.ne']

theorem Valid.c_eq_h_spt (hD : D.Valid) : D.a + D.c = D.h - D.eps * D.a := by
  unfold c h t; push_cast; ring

/-- The column `x = 0` reads `0` on `0 ≤ y ≤ h - a` (`q > 0`). -/
theorem Valid.line_C0_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V) (hq : 0 < D.q)
    {i : ℤ} (h0 : 0 ≤ i) (h1 : i ≤ D.h - D.a) : V 0 i = 0 := by
  have ha := hD.a_pos
  have hc := hD.c_eq_h_spt
  have hrm := hD.r_mul_ix_two_a
  have he := hD.eps_le
  by_cases hi : (D.eps : ℤ) * D.a ≤ i
  · have hmem : (D.ix (2 * D.a) - 0, D.h - i) ∈ D.pieceS.region := by
      simp only [pieceS, xyBox, Set.mem_setOf_eq, sub_zero, hrm]
      refine ⟨le_rfl, by linarith [hD.c_pos], by linarith, by linarith⟩
    have := candOpp_spt hV pieceS_mem_spt hmem
    rw [this]
    simp only [pieceS, sub_zero, sub_self, stdGrid_zero hD.r_cases]
    rw [mul_comm (D.b) ((D.r : ℤ) * _), mul_assoc, ← mul_assoc (D.r : ℤ), hrm]
    ring
  · have he1 : D.eps = 1 := by
      by_contra hne
      have : D.eps = 0 := by omega
      rw [this] at hi; push_cast at hi; omega
    have ht : 1 ≤ D.t := by unfold t; omega
    have hg := hD.g_pos hq
    have hqa : D.q ≤ D.a := by have := hD.z_nonneg; unfold a; omega
    by_cases hig : i ≤ D.g
    · rw [hD.cand_F_spt hV hg.ne' (by simp) (by simp; omega) h0 hig, stdGrid_zero hD.r_cases,
        adjF_pos_spt hq]; rfl
    · rw [hD.cand_J_spt hV ht (Or.inl ⟨by simp, by simp; linarith [hD.q_nonneg], by omega, h1⟩),
        stripVal_pos_spt hq, hD.star_zero]

/-- The column `x = g` reads `f y` on `0 ≤ y ≤ max(g, a)` (`q > 0`). -/
theorem Valid.line_Cg_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V) (hq : 0 < D.q)
    {i : ℤ} (h0 : 0 ≤ i) (h1 : i ≤ D.g ∨ i ≤ D.a) : V (D.ix D.g) i = D.f * i := by
  have hg := hD.g_pos hq
  have hrg := hD.r_mul_ix hD.r_dvd_g
  rcases h1 with h1 | h1
  · rw [hD.cand_F_spt hV hg.ne' (by rw [hrg]; omega) (by rw [hrg]) h0 h1, adjF_pos_spt hq, add_zero]
    have := (hD.frames.1 hg.ne') (D.ix D.g) i (Or.inr (Or.inl hrg))
    have hg' : (D.g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
    have hrg' : (D.r : ℚ) * D.ix D.g = D.g := by exact_mod_cast hrg
    rw [hrg'] at this
    have : (stdGrid D.r D.g D.f (D.ix D.g) i : ℚ) = D.f * i := by rw [this]; field_simp
    exact_mod_cast this
  · have hN : (0 : ℤ) ≤ D.N := by positivity
    have ha := hD.a_pos
    rw [hD.cand_P_spt hV (by rw [hrg]) (by rw [hrg]; unfold c; nlinarith) h0 h1
        (adjP_pos_spt hq _ _)]
    simp [pRead_spt, stdGrid_zero hD.r_cases]

/-- The row `y = g` reads `f x` on `0 ≤ x ≤ g` (`q > 0`). -/
theorem Valid.line_Rg_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V) (hq : 0 < D.q)
    {j : ℤ} (h0 : 0 ≤ (D.r : ℤ) * j) (h1 : (D.r : ℤ) * j ≤ D.g) :
    V j D.g = D.f * ((D.r : ℤ) * j) := by
  have hg := hD.g_pos hq
  rw [hD.cand_F_spt hV hg.ne' h0 h1 hg.le le_rfl, adjF_pos_spt hq, add_zero]
  have := (hD.frames.1 hg.ne') j D.g (Or.inr (Or.inr (Or.inr rfl)))
  have hg' : (D.g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
  have : (stdGrid D.r D.g D.f j D.g : ℚ) = D.f * ((D.r : ℤ) * j) := by
    rw [this]; push_cast; field_simp
  exact_mod_cast this

/-- The row `y = a` reads `b x - 1` on `g ≤ x ≤ 2a + c` (off the raised corner). -/
theorem Valid.line_Ra_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V) {j : ℤ}
    (h0 : D.g ≤ (D.r : ℤ) * j) (h1 : (D.r : ℤ) * j ≤ 2 * D.a + D.c)
    (hq : 0 < D.q ∨ 2 ≤ (D.r : ℤ) * j) : V j D.a = D.b * ((D.r : ℤ) * j) - 1 := by
  have ha := hD.a_pos
  have hadj : D.adjP j D.a = 0 := by
    rcases hq with hq | hq
    · exact adjP_pos_spt hq _ _
    · unfold adjP
      split_ifs with hc
      · have hg : D.g = 0 := by unfold g; simp [hc.2]; exact hc.1
        have : D.ix D.g = 0 := by rw [hg]; simp [ix]
        unfold bump; rw [this]
        have : j ≠ 0 := by rintro rfl; simp at hq
        simp [this]
      · rfl
  rw [hD.cand_P_spt hV h0 h1 ha.le le_rfl hadj]
  simp only [pRead_spt]
  have := hD.frames.2.1 (j - D.ix D.g) D.a (Or.inr (Or.inr (Or.inr rfl)))
  have ha' : (D.a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hrg : (D.r : ℚ) * D.ix D.g = D.g := by exact_mod_cast hD.r_mul_ix hD.r_dvd_g
  have hdet : (D.b : ℚ) * D.g - D.a * D.f = 1 := by exact_mod_cast hD.det
  have : (stdGrid D.r D.a D.b (j - D.ix D.g) D.a : ℚ) + D.f * D.a = D.b * ((D.r : ℤ) * j) - 1 := by
    rw [this]; push_cast; rw [mul_sub, hrg]; field_simp; linear_combination (-1 : ℚ) * hdet
  exact_mod_cast this

/-- The top `y = a + c` of `S_*` reads `(b + d) x + 1`. -/
theorem Valid.line_RSt_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V) {j : ℤ}
    (h0 : 2 * D.a ≤ (D.r : ℤ) * j) (h1 : (D.r : ℤ) * j ≤ 2 * D.a + D.c) :
    V j (D.a + D.c) = (D.b + D.d) * ((D.r : ℤ) * j) + 1 := by
  have hc := hD.c_pos
  have ha := hD.a_pos
  rw [candS_spt hV h0 h1 (by linarith) le_rfl]
  simp only [pieceS, add_sub_cancel_left]
  have := hD.frames.2.2 (j - D.ix (2 * D.a)) D.c (Or.inr (Or.inr (Or.inr rfl)))
  have hc' : (D.c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  have hrm : (D.r : ℚ) * D.ix (2 * D.a) = 2 * D.a := by exact_mod_cast hD.r_mul_ix_two_a
  have hdet : (D.b : ℚ) * D.c - D.a * D.d = 1 := by exact_mod_cast hD.det_c
  have : (stdGrid D.r D.c D.d (j - D.ix (2 * D.a)) D.c : ℚ) + D.b * ((D.r : ℤ) * j) +
      2 * D.b * D.c - 1 = (D.b + D.d) * ((D.r : ℤ) * j) + 1 := by
    rw [this]; push_cast; rw [mul_sub, hrm]; field_simp; linear_combination 2 * hdet
  exact_mod_cast this

/-! ### Support from the readings -/

theorem Valid.supp_std_spt (hD : D.Valid) (u w j i : ℤ) :
    SuppAt_spt D.r D.s (stdGrid D.r u w) j i :=
  suppAt_chartGrid_spt (admissible_std hD.r_cases u w) j i

theorem Valid.supp_pRead_spt (hD : D.Valid) (j i : ℤ) : SuppAt_spt D.r D.s D.pRead_spt j i :=
  suppAt_shift_spt (W := stdGrid D.r D.a D.b) (m := D.ix D.g) (n := 0) (A := 0) (B := D.f) (K := 0)
    (dvd_zero _) hD.s_dvd_f (fun j i => by simp [pRead_spt]) (hD.supp_std_spt _ _) j i

theorem Valid.supp_S_spt (hD : D.Valid) (j i : ℤ) : SuppAt_spt D.r D.s D.pieceS.val j i :=
  suppAt_shift_spt (W := stdGrid D.r D.c D.d) (m := D.ix (2 * D.a)) (n := D.a) (A := D.b * D.r)
    (B := 2 * D.b) (K := -(2 * D.b * D.a) - 1) (dvd_mul_left _ _) hD.s_dvd_two_b
    (fun j i => by simp only [pieceS]; ring) (hD.supp_std_spt _ _) j i

theorem Valid.supp_star_spt (hD : D.Valid) (j i : ℤ) : SuppAt_spt D.r D.s D.starGrid j i :=
  suppAt_chartGrid_spt hD.admissible_star j i

theorem rj_sub_spt (r j : ℤ) : r * (j - 1) = r * j - r := by ring
theorem rj_add_spt (r j : ℤ) : r * (j + 1) = r * j + r := by ring

/-- Interior of `F_*`. -/
theorem Valid.patch_F_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V) {j i : ℤ}
    (hq : 0 < D.q) (h1 : 0 ≤ (D.r : ℤ) * j - D.r) (h2 : (D.r : ℤ) * j + D.r ≤ D.g) (h3 : 1 ≤ i)
    (h4 : i + 1 ≤ D.g) : SuppAt_spt D.r D.s V j i := by
  have hg := (hD.g_pos hq).ne'
  have hr : (0 : ℤ) < D.r := by exact_mod_cast r_pos_of hD.r_cases
  have e : ∀ j' i', 0 ≤ (D.r : ℤ) * j' → (D.r : ℤ) * j' ≤ D.g → 0 ≤ i' → i' ≤ D.g →
      V j' i' = stdGrid D.r D.g D.f j' i' := fun j' i' a1 a2 a3 a4 => by
    rw [hD.cand_F_spt hV hg a1 a2 a3 a4, adjF_pos_spt hq, add_zero]
  refine suppAt_of_agree_spt (e _ _ (by rw [rj_sub_spt]; omega) (by rw [rj_sub_spt]; omega)
      (by omega)
    (by omega)) (e _ _ (by omega) (by omega) (by omega) (by omega))
    (e _ _ (by rw [rj_add_spt]; omega) (by rw [rj_add_spt]; omega) (by omega) (by omega))
    (e _ _ (by omega) (by omega) (by omega) (by omega))
    (e _ _ (by omega) (by omega) (by omega) (by omega)) (hD.supp_std_spt _ _ _ _)

/-- Interior of the lower band `P_0 ∪ … ∪ P_N`. -/
theorem Valid.patch_B_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V) {j i : ℤ}
    (hq : 0 < D.q) (h1 : D.g ≤ (D.r : ℤ) * j - D.r) (h2 : (D.r : ℤ) * j + D.r ≤ 2 * D.a + D.c)
    (h3 : 1 ≤ i) (h4 : i + 1 ≤ D.a) : SuppAt_spt D.r D.s V j i := by
  have hr : (0 : ℤ) < D.r := by exact_mod_cast r_pos_of hD.r_cases
  have e : ∀ j' i', D.g ≤ (D.r : ℤ) * j' → (D.r : ℤ) * j' ≤ 2 * D.a + D.c → 0 ≤ i' → i' ≤ D.a →
      V j' i' = D.pRead_spt j' i' := fun j' i' a1 a2 a3 a4 =>
    hD.cand_P_spt hV a1 a2 a3 a4 (adjP_pos_spt hq _ _)
  refine suppAt_of_agree_spt (e _ _ (by rw [rj_sub_spt]; omega) (by rw [rj_sub_spt]; omega)
      (by omega)
    (by omega)) (e _ _ (by omega) (by omega) (by omega) (by omega))
    (e _ _ (by rw [rj_add_spt]; omega) (by rw [rj_add_spt]; omega) (by omega) (by omega))
    (e _ _ (by omega) (by omega) (by omega) (by omega))
    (e _ _ (by omega) (by omega) (by omega) (by omega)) (hD.supp_pRead_spt _ _)

/-- Interior of `S_*`. -/
theorem Valid.patch_S_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V) {j i : ℤ}
    (h1 : 2 * D.a ≤ (D.r : ℤ) * j - D.r) (h2 : (D.r : ℤ) * j + D.r ≤ 2 * D.a + D.c)
    (h3 : D.a + 1 ≤ i) (h4 : i + 1 ≤ D.a + D.c) : SuppAt_spt D.r D.s V j i := by
  have hr : (0 : ℤ) < D.r := by exact_mod_cast r_pos_of hD.r_cases
  have e : ∀ j' i', 2 * D.a ≤ (D.r : ℤ) * j' → (D.r : ℤ) * j' ≤ 2 * D.a + D.c → D.a ≤ i' →
      i' ≤ D.a + D.c → V j' i' = D.pieceS.val j' i' := fun j' i' a1 a2 a3 a4 =>
    candS_spt hV a1 a2 a3 a4
  refine suppAt_of_agree_spt (e _ _ (by rw [rj_sub_spt]; omega) (by rw [rj_sub_spt]; omega)
      (by omega)
    (by omega)) (e _ _ (by omega) (by omega) (by omega) (by omega))
    (e _ _ (by rw [rj_add_spt]; omega) (by rw [rj_add_spt]; omega) (by omega) (by omega))
    (e _ _ (by omega) (by omega) (by omega) (by omega))
    (e _ _ (by omega) (by omega) (by omega) (by omega)) (hD.supp_S_spt _ _)

variable (D) in
/-- The union of the strip parts, in `x`-units. -/
def InJ_spt (X Y : ℤ) : Prop :=
  (0 ≤ X ∧ X ≤ 2 * D.a - D.q ∧ D.g ≤ Y ∧ Y ≤ D.h - D.a) ∨
    (D.q ≤ X ∧ X ≤ 2 * D.a ∧ D.a ≤ Y ∧ Y ≤ D.h - D.g)

/-- Interior of the strip. -/
theorem Valid.patch_J_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V) {j i : ℤ}
    (hq : 0 < D.q) (ht : 1 ≤ D.t) (h1 : D.InJ_spt ((D.r : ℤ) * j - D.r) i)
    (h0 : D.InJ_spt ((D.r : ℤ) * j) i) (h2 : D.InJ_spt ((D.r : ℤ) * j + D.r) i)
    (h3 : D.InJ_spt ((D.r : ℤ) * j) (i - 1)) (h4 : D.InJ_spt ((D.r : ℤ) * j) (i + 1)) :
    SuppAt_spt D.r D.s V j i := by
  have e : ∀ j' i', D.InJ_spt ((D.r : ℤ) * j') i' → V j' i' = D.starGrid j' i' := fun j' i' a => by
    rw [hD.cand_J_spt hV ht a, stripVal_pos_spt hq]
  refine suppAt_of_agree_spt (e _ _ (by rw [rj_sub_spt]; exact h1)) (e _ _ h0)
    (e _ _ (by rw [rj_add_spt]; exact h2)) (e _ _ h3) (e _ _ h4) (hD.supp_star_spt _ _)

/-- The column `x = 0` below `h - a`. -/
theorem Valid.patch_C0_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V) {j i : ℤ}
    (hq : 0 < D.q) (hj : (D.r : ℤ) * j = 0) (h3 : 1 ≤ i) (h4 : i + 1 ≤ D.h - D.a) :
    SuppAt_spt D.r D.s V j i := by
  have hr : (0 : ℤ) < D.r := by exact_mod_cast r_pos_of hD.r_cases
  have hj0 : j = 0 := by
    rcases mul_eq_zero.1 hj with h | h
    · omega
    · exact h
  subst hj0
  refine suppAt_v_spt (k := 0) ?_ ?_ <;>
    rw [hD.line_C0_spt hV hq (by omega) (by omega), hD.line_C0_spt hV hq (by omega) (by omega)]
        <;> simp

/-- The column `x = g` below `max(g, a)`. -/
theorem Valid.patch_Cg_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V) {j i : ℤ}
    (hq : 0 < D.q) (hj : (D.r : ℤ) * j = D.g) (h3 : 1 ≤ i) (h4 : i + 1 ≤ D.g ∨ i + 1 ≤ D.a) :
    SuppAt_spt D.r D.s V j i := by
  have hr : (0 : ℤ) < D.r := by exact_mod_cast r_pos_of hD.r_cases
  have hj0 : j = D.ix D.g := by
    apply mul_left_cancel₀ (ne_of_gt hr); rw [hj, hD.r_mul_ix hD.r_dvd_g]
  subst hj0
  obtain ⟨f', hf'⟩ := hD.s_dvd_f
  refine suppAt_v_spt (k := f') ?_ ?_
  · rw [hD.line_Cg_spt hV hq (by omega) (by omega), hD.line_Cg_spt hV hq (by omega) (by omega)]
    rw [← hf']; ring_nf; rfl
  · rw [hD.line_Cg_spt hV hq (by omega) (by omega), hD.line_Cg_spt hV hq (by omega) (by omega)]
    rw [← hf']; ring_nf; rfl

/-- The row `y = g` inside `F_*`. -/
theorem Valid.patch_Rg_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V) {j i : ℤ}
    (hq : 0 < D.q) (hi : i = D.g) (h1 : 0 ≤ (D.r : ℤ) * j - D.r) (h2 : (D.r : ℤ) * j + D.r ≤ D.g) :
    SuppAt_spt D.r D.s V j i := by
  have hr : (0 : ℤ) < D.r := by exact_mod_cast r_pos_of hD.r_cases
  subst hi
  have e0 := hD.line_Rg_spt hV hq (j := j) (by omega) (by omega)
  have e1 := hD.line_Rg_spt hV hq (j := j - 1) (by rw [rj_sub_spt]; omega)
      (by rw [rj_sub_spt]; omega)
  have e2 := hD.line_Rg_spt hV hq (j := j + 1) (by rw [rj_add_spt]; omega)
      (by rw [rj_add_spt]; omega)
  refine suppAt_h_spt (k := D.f) ?_ ?_
  · rw [e0, e1]; ring_nf; rfl
  · rw [e0, e2]; ring_nf; rfl

/-- The row `y = a` from `g` to `2a + c`. -/
theorem Valid.patch_Ra_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V) {j i : ℤ}
    (hi : i = D.a) (h1 : D.g ≤ (D.r : ℤ) * j - D.r) (h2 : (D.r : ℤ) * j + D.r ≤ 2 * D.a + D.c)
    (hq : 0 < D.q ∨ 2 ≤ (D.r : ℤ) * j - D.r) : SuppAt_spt D.r D.s V j i := by
  have hr : (0 : ℤ) < D.r := by exact_mod_cast r_pos_of hD.r_cases
  subst hi
  have e0 := hD.line_Ra_spt hV (j := j) (by omega) (by omega) (by omega)
  have e1 := hD.line_Ra_spt hV (j := j - 1) (by rw [rj_sub_spt]; omega) (by rw [rj_sub_spt]; omega)
    (by rw [rj_sub_spt]; omega)
  have e2 := hD.line_Ra_spt hV (j := j + 1) (by rw [rj_add_spt]; omega) (by rw [rj_add_spt]; omega)
    (by rw [rj_add_spt]; omega)
  refine suppAt_h_spt (k := D.b) ?_ ?_
  · rw [e0, e1]; ring_nf; rfl
  · rw [e0, e2]; ring_nf; rfl

/-- The top of `S_*`. -/
theorem Valid.patch_RSt_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V) {j i : ℤ}
    (hi : i = D.a + D.c) (h1 : 2 * D.a ≤ (D.r : ℤ) * j - D.r)
    (h2 : (D.r : ℤ) * j + D.r ≤ 2 * D.a + D.c) : SuppAt_spt D.r D.s V j i := by
  have hr : (0 : ℤ) < D.r := by exact_mod_cast r_pos_of hD.r_cases
  subst hi
  have e0 := hD.line_RSt_spt hV (j := j) (by omega) (by omega)
  have e1 := hD.line_RSt_spt hV (j := j - 1) (by rw [rj_sub_spt]; omega) (by rw [rj_sub_spt]; omega)
  have e2 := hD.line_RSt_spt hV (j := j + 1) (by rw [rj_add_spt]; omega) (by rw [rj_add_spt]; omega)
  refine suppAt_h_spt (k := D.b + D.d) ?_ ?_
  · rw [e0, e1]; ring_nf; rfl
  · rw [e0, e2]; ring_nf; rfl

theorem Valid.mem_J_spt (hD : D.Valid) (ht : 1 ≤ D.t) {j i : ℤ} (hm : D.InJ_spt ((D.r : ℤ) * j) i) :
    ∃ P ∈ D.pieces, (j, i) ∈ P.region := by
  have ha := hD.a_pos
  have hta := ta_eq'_spt (D := D)
  have htn : ((D.t - 1 : ℕ) : ℤ) + 1 = D.t := by rw [Nat.cast_sub ht]; push_cast; ring
  rcases hm with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · obtain ⟨k, hk, hk1, hk2⟩ := exists_idx_spt (A := D.a) (x := i - D.g) ha (D.t - 1) (by omega)
      (by rw [htn]; linarith)
    exact ⟨_, mem_pieces_J_spt (k := k) (by omega), Or.inl ⟨h1, h2, by linarith, by linarith⟩⟩
  · obtain ⟨k, hk, hk1, hk2⟩ := exists_idx_spt (A := D.a) (x := i - D.a) ha (D.t - 1) (by omega)
      (by rw [htn]; linarith)
    exact ⟨_, mem_pieces_J_spt (k := k) (by omega), Or.inr ⟨h1, h2, by linarith, by linarith⟩⟩

/-- For `q = 0` the two columns read `twoCol`. -/
theorem Valid.cand_two_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V) (hq : D.q = 0)
    {j i : ℤ} (hj0 : 0 ≤ j) (hj1 : j ≤ 1) (hi0 : 0 ≤ i) (hi1 : i ≤ D.h) :
    V j i = D.twoCol j i := by
  obtain ⟨hz, hrz⟩ := (hD.q_zero hq)
  have ha : D.a = 1 := by unfold a; omega
  have hr : (D.r : ℤ) = 2 := by rw [hz]; rfl
  have hta := ta_eq'_spt (D := D)
  have hh := hD.h_pos
  have hex : ∃ P ∈ D.pieces, (j, i) ∈ P.region := by
    by_cases hone : D.one
    · have hg : D.g = 2 := by unfold g; simp [hone]; omega
      by_cases hi2 : i ≤ 2
      · exact ⟨_, mem_pieces_lower_spt (pieceF_mem_spt (by omega)), by
          simp only [pieceF, xyBox, Set.mem_setOf_eq]; rw [hr, hg]; omega⟩
      by_cases hih : D.h - 2 ≤ i
      · refine ⟨_, mem_pieces_opp_spt (pieceF_mem_spt (by omega)), ?_⟩
        show D.oppPt (j, i) ∈ D.pieceF.region
        have hm : D.ix (2 * D.a) = 1 := by unfold ix; rw [ha, hr]; rfl
        simp only [oppPt, pieceF, xyBox, Set.mem_setOf_eq, hm]; rw [hr, hg]; omega
      · have ht : 1 ≤ D.t := by
          by_contra hlt
          have : D.t = 0 := by omega
          rw [this] at hta; push_cast at hta; omega
        exact hD.mem_J_spt ht (Or.inl ⟨by rw [hr]; omega, by rw [hr, ha, hq]; omega, by omega,
          by rw [ha]; omega⟩)
    · have hg : D.g = 0 := by unfold g; simp [hone]; exact hq
      have hN := hD.g_zero hg
      have ht : 1 ≤ D.t := by unfold t; omega
      by_cases hih : i ≤ D.h - 1
      · exact hD.mem_J_spt ht (Or.inl ⟨by rw [hr]; omega, by rw [hr, ha, hq]; omega, by omega,
          by rw [ha]; omega⟩)
      · exact hD.mem_J_spt ht (Or.inr ⟨by rw [hr, hq]; omega, by rw [hr, ha]; omega, by omega,
          by omega⟩)
  obtain ⟨P, hP, hp⟩ := hex
  rw [hV.1 P hP _ hp]
  exact hD.stripTwoCol hq P hP _ hp hj0 hj1

/-- For `q = 0` the two columns have vertical support. -/
theorem Valid.patch_two_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V) {j i : ℤ}
    (hq : D.q = 0) (hj : (D.r : ℤ) * j = 0 ∨ (D.r : ℤ) * j = 2) (h3 : 1 ≤ i) (h4 : i + 1 ≤ D.h) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hz, hrz⟩ := (hD.q_zero hq)
  have hr : (D.r : ℤ) = 2 := by rw [hz]; rfl
  have hs : (D.s : ℤ) = 1 := by simp only [s, hz]; rfl
  have hj' : j = 0 ∨ j = 1 := by rw [hr] at hj; omega
  have e := fun i' (a1 : 0 ≤ i') (a2 : i' ≤ D.h) =>
    hD.cand_two_spt hV hq (j := j) (i := i') (by omega) (by omega) a1 a2
  have e0 := e i (by omega) (by omega)
  have e1 := e (i - 1) (by omega) (by omega)
  have e2 := e (i + 1) (by omega) (by omega)
  have hb : D.h ≠ 0 := by omega
  rcases hj' with rfl | rfl
  · refine suppAt_v_spt (k := 0) ?_ ?_
    · rw [e0, e1]; simp only [twoCol]; split_ifs <;> omega
    · rw [e0, e2]; simp only [twoCol]; split_ifs <;> omega
  · refine suppAt_v_spt (k := 2 * D.b) ?_ ?_
    · rw [e0, e1]; simp only [twoCol]; rw [hs]
      rcases eq_or_ne i 1 with rfl | hi1 <;> split_ifs <;> ring_nf <;> omega
    · rw [e0, e2]; simp only [twoCol]; rw [hs]; split_ifs <;> ring_nf <;> omega

/-- For `z = 0` the join point `(1, 1)` has horizontal slopes `f, b = f + 1`. -/
theorem Valid.patch_Z_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V) {j i : ℤ}
    (hz : D.z = 0) (hj : (D.r : ℤ) * j = 1) (hi : i = 1) : SuppAt_spt D.r D.s V j i := by
  obtain ⟨hr1, hq1⟩ := hD.z_zero hz
  have hr : (D.r : ℤ) = 1 := by rw [hr1]; rfl
  have ha : D.a = 1 := by unfold a; omega
  have hg : D.g = 1 := by unfold g; split <;> omega
  have hq : 0 < D.q := by omega
  have hdet := hD.det
  rw [hg, ha] at hdet
  have hc := hD.c_pos
  rw [hr] at hj
  have hj1 : j = 1 := by omega
  subst hj1 hi
  have e0 := hD.line_Rg_spt hV hq (j := 0) (by simp) (by simp; omega)
  have e1 := hD.line_Rg_spt hV hq (j := 1) (by rw [hr]; omega) (by rw [hr]; omega)
  have e2 := hD.line_Ra_spt hV (j := 2) (by rw [hr]; omega) (by rw [hr]; omega) (Or.inl hq)
  rw [hg] at e0 e1; rw [ha] at e2
  refine suppAt_h_spt (k := D.f) ?_ ?_
  · rw [show (1 : ℤ) - 1 = 0 by rfl, e0, e1, hr]; simp
  · rw [show (1 : ℤ) + 1 = 2 by rfl, e1, e2, hr]; linarith

end RectData

end

end FLatticePaper.Section9.SlopeGrid
