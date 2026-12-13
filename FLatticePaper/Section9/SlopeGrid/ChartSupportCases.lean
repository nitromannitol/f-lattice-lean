import FLatticePaper.Section9.SlopeGrid.ChartSupportAxes

/-! # Support of the rectangle rule: the cases of the fundamental domain (the proof of Lemma 9.4)

Each case is one patch: the interior of a piece, a straight line of allowed slope, the two
columns for `q = 0`, the join point for `z = 0`, or the opposite of one of these. -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper

noncomputable section

namespace RectData

variable {D : RectData}

/-! ### Support on a fundamental domain -/

variable (D) in
/-- The linear facts_spt on the numbers used by the case analysis of the fundamental domain. -/
def Facts_spt (j i : ℤ) : Prop :=
  0 < i ∧ i < D.h ∧
    ((D.eps = 0 ∧ -D.c < (D.r : ℤ) * j ∧ (D.r : ℤ) * j < 2 * D.a + D.c) ∨
      (D.eps = 1 ∧ ((0 ≤ (D.r : ℤ) * j ∧ (D.r : ℤ) * j ≤ 2 * D.a) ∨
        (2 * D.a < (D.r : ℤ) * j ∧ (D.r : ℤ) * j < 2 * D.a + D.c ∧ i ≤ D.h - D.a) ∨
        (-D.c < (D.r : ℤ) * j ∧ (D.r : ℤ) * j < 0 ∧ D.h - D.a < i)))) ∧
    0 < D.a ∧ 0 ≤ D.q ∧ 0 ≤ D.z ∧ D.a = D.z + D.q ∧ (D.g = D.q ∨ D.g = 2 * D.a - D.q) ∧
    (D.g = 0 → 1 ≤ D.N) ∧
    ((D.N = 0 ∧ (D.N : ℤ) * D.a = 0) ∨ (1 ≤ D.N ∧ D.a ≤ (D.N : ℤ) * D.a)) ∧
    D.c = D.g + 2 * ((D.N : ℤ) * D.a) ∧ D.eps ≤ 1 ∧
    ((D.eps = 0 ∧ D.h = 2 * ((D.N : ℤ) * D.a) + D.a + D.g) ∨
      (D.eps = 1 ∧ D.h = 2 * ((D.N : ℤ) * D.a) + 2 * D.a + D.g)) ∧
    D.t = 2 * D.N + D.eps ∧ ((D.r : ℤ) = 1 ∨ (D.r : ℤ) = 2) ∧
    ((D.r : ℤ) = 2 → ((D.r : ℤ) * j) % 2 = 0 ∧ D.a % 2 = 1 ∧ D.q % 2 = 0) ∧
    (D.q = 0 → (D.r : ℤ) = 2 ∧ D.z = 1) ∧ (D.z = 0 → (D.r : ℤ) = 1 ∧ D.q = 1) ∧
    (D.r : ℤ) * (D.ix (2 * D.a) - j) = 2 * D.a - D.r * j

theorem Valid.facts_spt (hD : D.Valid) {j i : ℤ} (hi0 : 0 < i) (hi1 : i < D.h)
    (hdom : (D.eps = 0 ∧ -D.c < (D.r : ℤ) * j ∧ (D.r : ℤ) * j < 2 * D.a + D.c) ∨
      (D.eps = 1 ∧ ((0 ≤ (D.r : ℤ) * j ∧ (D.r : ℤ) * j ≤ 2 * D.a) ∨
        (2 * D.a < (D.r : ℤ) * j ∧ (D.r : ℤ) * j < 2 * D.a + D.c ∧ i ≤ D.h - D.a) ∨
        (-D.c < (D.r : ℤ) * j ∧ (D.r : ℤ) * j < 0 ∧ D.h - D.a < i)))) : D.Facts_spt j i := by
  have ha := hD.a_pos
  have he := hD.eps_le
  refine ⟨hi0, hi1, hdom, ha, hD.q_nonneg, hD.z_nonneg, rfl, ?_, hD.g_zero, ?_, by unfold c; ring,
    he, ?_, rfl, ?_, ?_, ?_, ?_, by rw [mul_sub, hD.r_mul_ix_two_a]⟩
  · unfold g; split
    · right; unfold a; ring
    · left; rfl
  · rcases Nat.eq_zero_or_pos D.N with hN | hN
    · left; simp [hN]
    · right; refine ⟨hN, ?_⟩
      have : (1 : ℤ) ≤ D.N := by exact_mod_cast hN
      nlinarith
  · rcases (by omega : D.eps = 0 ∨ D.eps = 1) with e | e
    · left; refine ⟨e, ?_⟩; unfold h t; rw [e]; push_cast; ring
    · right; refine ⟨e, ?_⟩; unfold h t; rw [e]; push_cast; ring
  · rcases hD.r_cases with h | h <;> rw [h] <;> simp
  · intro h2
    have h2' : D.r = 2 := by exact_mod_cast h2
    obtain ⟨⟨a', ha'⟩, ⟨q', hq'⟩, -⟩ := hD.chart_two h2'
    rw [h2]; omega
  · intro h0; obtain ⟨h1, h2⟩ := hD.q_zero h0; exact ⟨by rw [h1]; rfl, h2⟩
  · intro h0; obtain ⟨h1, h2⟩ := hD.z_zero h0; exact ⟨by rw [h1]; rfl, h2⟩

/-- Support in the case 0 of the fundamental domain. -/
theorem Valid.supLeaf0_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j < 2 * D.a - D.q) (hc1 : (D.r : ℤ) * j < 0)
    (hc2 : i < D.h - D.a) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.suppAt_of_opp_spt (hD.patch_S_spt (hD.candidate_oppFun_spt hV)
    (j := D.ix (2 * D.a) - j) (i := D.h - i)
    (by omega) (by omega) (by omega) (by omega))

/-- Support in the case 1 of the fundamental domain. -/
theorem Valid.supLeaf1_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j < 2 * D.a - D.q) (hc1 : (D.r : ℤ) * j < 0)
    (hc2 : i = D.h - D.a) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.suppAt_of_opp_spt (hD.patch_Ra_spt (hD.candidate_oppFun_spt hV)
    (j := D.ix (2 * D.a) - j) (i := D.h - i)
    (by omega) (by omega) (by omega) (by omega))

/-- Support in the case 2 of the fundamental domain. -/
theorem Valid.supLeaf2_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j < 2 * D.a - D.q) (hc1 : (D.r : ℤ) * j < 0)
    (hc2 : D.h - D.a < i) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.suppAt_of_opp_spt (hD.patch_B_spt (hD.candidate_oppFun_spt hV)
    (j := D.ix (2 * D.a) - j) (i := D.h - i)
    (by omega) (by omega) (by omega) (by omega) (by omega))

/-- Support in the case 3 of the fundamental domain. -/
theorem Valid.supLeaf3_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (_hc0 : (D.r : ℤ) * j < 2 * D.a - D.q) (hc1 : (D.r : ℤ) * j = 0)
    (_hc2 : i < D.h - D.a) (hc3 : D.q = 0) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.patch_two_spt hV
    (by omega) (by omega) (by omega) (by omega)

/-- Support in the case 4 of the fundamental domain. -/
theorem Valid.supLeaf4_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (_hc0 : (D.r : ℤ) * j < 2 * D.a - D.q) (hc1 : (D.r : ℤ) * j = 0)
    (hc2 : i < D.h - D.a) (hc3 : ¬ D.q = 0) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.patch_C0_spt hV
    (by omega) (by omega) (by omega) (by omega)

/-- Support in the case 5 of the fundamental domain. -/
theorem Valid.supLeaf5_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j < 2 * D.a - D.q) (hc1 : (D.r : ℤ) * j = 0)
    (hc2 : i = D.h - D.a) (hc3 : i < D.a) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.suppAt_of_opp_spt (hD.patch_Ra_spt (hD.candidate_oppFun_spt hV)
    (j := D.ix (2 * D.a) - j) (i := D.h - i)
    (by omega) (by omega) (by omega) (by omega))

/-- Support in the case 6 of the fundamental domain. -/
theorem Valid.supLeaf6_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j < 2 * D.a - D.q) (hc1 : (D.r : ℤ) * j = 0)
    (hc2 : i = D.h - D.a) (hc3 : i = D.a) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.suppAt_of_opp_spt (hD.patch_Ra_spt (hD.candidate_oppFun_spt hV)
    (j := D.ix (2 * D.a) - j) (i := D.h - i)
    (by omega) (by omega) (by omega) (by omega))

/-- Support in the case 7 of the fundamental domain. -/
theorem Valid.supLeaf7_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j < 2 * D.a - D.q) (hc1 : (D.r : ℤ) * j = 0)
    (hc2 : i = D.h - D.a) (_hc3 : D.a < i) (hc4 : D.q = 0) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.patch_two_spt hV
    (by omega) (by omega) (by omega) (by omega)

/-- Support in the case 8 of the fundamental domain. -/
theorem Valid.supLeaf8_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j < 2 * D.a - D.q) (hc1 : (D.r : ℤ) * j = 0)
    (hc2 : i = D.h - D.a) (hc3 : D.a < i) (hc4 : ¬ D.q = 0) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.suppAt_of_opp_spt (hD.patch_Ra_spt (hD.candidate_oppFun_spt hV)
    (j := D.ix (2 * D.a) - j) (i := D.h - i)
    (by omega) (by omega) (by omega) (by omega))

/-- Support in the case 9 of the fundamental domain. -/
theorem Valid.supLeaf9_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j < 2 * D.a - D.q) (hc1 : (D.r : ℤ) * j = 0)
    (hc2 : D.h - D.a < i) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.suppAt_of_opp_spt (hD.patch_B_spt (hD.candidate_oppFun_spt hV)
    (j := D.ix (2 * D.a) - j) (i := D.h - i)
    (by omega) (by omega) (by omega) (by omega) (by omega))

/-- Support in the case 10 of the fundamental domain. -/
theorem Valid.supLeaf10_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j < 2 * D.a - D.q) (hc1 : 0 < (D.r : ℤ) * j)
    (hc2 : (D.r : ℤ) * j < 2 * D.a - D.g) (hc3 : i < D.h - D.a) (hc4 : i < D.g)
    (hc5 : (D.r : ℤ) * j < D.q) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.patch_F_spt hV
    (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Support in the case 11 of the fundamental domain. -/
theorem Valid.supLeaf11_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j < 2 * D.a - D.q) (hc1 : 0 < (D.r : ℤ) * j)
    (hc2 : (D.r : ℤ) * j < 2 * D.a - D.g) (_hc3 : i < D.h - D.a) (hc4 : i < D.g)
    (hc5 : (D.r : ℤ) * j = D.q) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.patch_Cg_spt hV
    (by omega) (by omega) (by omega) (by omega)

/-- Support in the case 12 of the fundamental domain. -/
theorem Valid.supLeaf12_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j < 2 * D.a - D.q) (hc1 : 0 < (D.r : ℤ) * j)
    (hc2 : (D.r : ℤ) * j < 2 * D.a - D.g) (hc3 : i < D.h - D.a) (hc4 : i < D.g)
    (hc5 : D.q < (D.r : ℤ) * j) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.patch_B_spt hV
    (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Support in the case 13 of the fundamental domain. -/
theorem Valid.supLeaf13_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j < 2 * D.a - D.q) (hc1 : 0 < (D.r : ℤ) * j)
    (hc2 : (D.r : ℤ) * j < 2 * D.a - D.g) (hc3 : i < D.h - D.a) (hc4 : i = D.g)
    (hc5 : (D.r : ℤ) * j < D.q) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.patch_Rg_spt hV
    (by omega) (by omega) (by omega) (by omega)

/-- Support in the case 14 of the fundamental domain. -/
theorem Valid.supLeaf14_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j < 2 * D.a - D.q) (hc1 : 0 < (D.r : ℤ) * j)
    (hc2 : (D.r : ℤ) * j < 2 * D.a - D.g) (hc3 : i < D.h - D.a) (hc4 : i = D.g)
    (hc5 : (D.r : ℤ) * j = D.q) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.patch_Cg_spt hV
    (by omega) (by omega) (by omega) (by omega)

/-- Support in the case 15 of the fundamental domain. -/
theorem Valid.supLeaf15_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j < 2 * D.a - D.q) (hc1 : 0 < (D.r : ℤ) * j)
    (hc2 : (D.r : ℤ) * j < 2 * D.a - D.g) (hc3 : i < D.h - D.a) (hc4 : i = D.g)
    (hc5 : D.q < (D.r : ℤ) * j) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.patch_B_spt hV
    (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Support in the case 16 of the fundamental domain. -/
theorem Valid.supLeaf16_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j < 2 * D.a - D.q) (hc1 : 0 < (D.r : ℤ) * j)
    (hc2 : (D.r : ℤ) * j < 2 * D.a - D.g) (hc3 : i < D.h - D.a) (hc4 : D.g < i) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.patch_J_spt hV
    (by omega) (by omega) (by simp only [InJ_spt]; omega) (by simp only [InJ_spt]; omega)
    (by simp only [InJ_spt]; omega) (by simp only [InJ_spt]; omega)
    (by simp only [InJ_spt]; omega)

/-- Support in the case 17 of the fundamental domain. -/
theorem Valid.supLeaf17_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j < 2 * D.a - D.q) (hc1 : 0 < (D.r : ℤ) * j)
    (hc2 : (D.r : ℤ) * j < 2 * D.a - D.g) (hc3 : i = D.h - D.a) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.suppAt_of_opp_spt (hD.patch_Ra_spt (hD.candidate_oppFun_spt hV)
    (j := D.ix (2 * D.a) - j) (i := D.h - i)
    (by omega) (by omega) (by omega) (by omega))

/-- Support in the case 18 of the fundamental domain. -/
theorem Valid.supLeaf18_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j < 2 * D.a - D.q) (hc1 : 0 < (D.r : ℤ) * j)
    (hc2 : (D.r : ℤ) * j < 2 * D.a - D.g) (hc3 : D.h - D.a < i) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.suppAt_of_opp_spt (hD.patch_B_spt (hD.candidate_oppFun_spt hV)
    (j := D.ix (2 * D.a) - j) (i := D.h - i)
    (by omega) (by omega) (by omega) (by omega) (by omega))

/-- Support in the case 19 of the fundamental domain. -/
theorem Valid.supLeaf19_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j < 2 * D.a - D.q) (hc1 : 0 < (D.r : ℤ) * j)
    (hc2 : (D.r : ℤ) * j = 2 * D.a - D.g) (hc3 : i < D.g) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.patch_F_spt hV
    (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Support in the case 20 of the fundamental domain. -/
theorem Valid.supLeaf20_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j < 2 * D.a - D.q) (hc1 : 0 < (D.r : ℤ) * j)
    (hc2 : (D.r : ℤ) * j = 2 * D.a - D.g) (hc3 : i = D.g) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.patch_Rg_spt hV
    (by omega) (by omega) (by omega) (by omega)

/-- Support in the case 21 of the fundamental domain. -/
theorem Valid.supLeaf21_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j < 2 * D.a - D.q) (hc1 : 0 < (D.r : ℤ) * j)
    (hc2 : (D.r : ℤ) * j = 2 * D.a - D.g) (hc3 : D.g < i) (hc4 : i < D.h - D.g) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.patch_J_spt hV
    (by omega) (by omega) (by simp only [InJ_spt]; omega) (by simp only [InJ_spt]; omega)
    (by simp only [InJ_spt]; omega) (by simp only [InJ_spt]; omega)
    (by simp only [InJ_spt]; omega)

/-- Support in the case 22 of the fundamental domain. -/
theorem Valid.supLeaf22_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j < 2 * D.a - D.q) (hc1 : 0 < (D.r : ℤ) * j)
    (hc2 : (D.r : ℤ) * j = 2 * D.a - D.g) (hc3 : D.g < i) (hc4 : i = D.h - D.g) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.patch_J_spt hV
    (by omega) (by omega) (by simp only [InJ_spt]; omega) (by simp only [InJ_spt]; omega)
    (by simp only [InJ_spt]; omega) (by simp only [InJ_spt]; omega)
    (by simp only [InJ_spt]; omega)

/-- Support in the case 23 of the fundamental domain. -/
theorem Valid.supLeaf23_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j < 2 * D.a - D.q) (hc1 : 0 < (D.r : ℤ) * j)
    (hc2 : (D.r : ℤ) * j = 2 * D.a - D.g) (_hc3 : D.g < i) (hc4 : D.h - D.g < i) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.suppAt_of_opp_spt (hD.patch_Cg_spt (hD.candidate_oppFun_spt hV)
    (j := D.ix (2 * D.a) - j) (i := D.h - i)
    (by omega) (by omega) (by omega) (by omega))

/-- Support in the case 24 of the fundamental domain. -/
theorem Valid.supLeaf24_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j < 2 * D.a - D.q) (hc1 : 0 < (D.r : ℤ) * j)
    (hc2 : 2 * D.a - D.g < (D.r : ℤ) * j) (hc3 : i < D.g) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.patch_F_spt hV
    (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Support in the case 25 of the fundamental domain. -/
theorem Valid.supLeaf25_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j < 2 * D.a - D.q) (hc1 : 0 < (D.r : ℤ) * j)
    (hc2 : 2 * D.a - D.g < (D.r : ℤ) * j) (hc3 : i = D.g) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.patch_Rg_spt hV
    (by omega) (by omega) (by omega) (by omega)

/-- Support in the case 26 of the fundamental domain. -/
theorem Valid.supLeaf26_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j < 2 * D.a - D.q) (hc1 : 0 < (D.r : ℤ) * j)
    (hc2 : 2 * D.a - D.g < (D.r : ℤ) * j) (hc3 : D.g < i) (hc4 : i < D.h - D.g) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.patch_J_spt hV
    (by omega) (by omega) (by simp only [InJ_spt]; omega) (by simp only [InJ_spt]; omega)
    (by simp only [InJ_spt]; omega) (by simp only [InJ_spt]; omega)
    (by simp only [InJ_spt]; omega)

/-- Support in the case 27 of the fundamental domain. -/
theorem Valid.supLeaf27_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j < 2 * D.a - D.q) (hc1 : 0 < (D.r : ℤ) * j)
    (hc2 : 2 * D.a - D.g < (D.r : ℤ) * j) (hc3 : D.g < i) (hc4 : i = D.h - D.g) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.suppAt_of_opp_spt (hD.patch_Rg_spt (hD.candidate_oppFun_spt hV)
    (j := D.ix (2 * D.a) - j) (i := D.h - i)
    (by omega) (by omega) (by omega) (by omega))

/-- Support in the case 28 of the fundamental domain. -/
theorem Valid.supLeaf28_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j < 2 * D.a - D.q) (hc1 : 0 < (D.r : ℤ) * j)
    (hc2 : 2 * D.a - D.g < (D.r : ℤ) * j) (_hc3 : D.g < i) (hc4 : D.h - D.g < i) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.suppAt_of_opp_spt (hD.patch_F_spt (hD.candidate_oppFun_spt hV)
    (j := D.ix (2 * D.a) - j) (i := D.h - i)
    (by omega) (by omega) (by omega) (by omega) (by omega))

/-- Support in the case 29 of the fundamental domain. -/
theorem Valid.supLeaf29_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j = 2 * D.a - D.q) (hc1 : D.q = 0) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.patch_two_spt hV
    (by omega) (by omega) (by omega) (by omega)

/-- Support in the case 30 of the fundamental domain. -/
theorem Valid.supLeaf30_spt (_hD : D.Valid) {V : ℤ → ℤ → ℤ} (_hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j = 2 * D.a - D.q) (_hc1 : ¬ D.q = 0)
    (hc2 : (D.r : ℤ) * j < 2 * D.a - D.g) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exfalso; omega

/-- Support in the case 31 of the fundamental domain. -/
theorem Valid.supLeaf31_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j = 2 * D.a - D.q) (_hc1 : ¬ D.q = 0)
    (hc2 : (D.r : ℤ) * j = 2 * D.a - D.g) (hc3 : i < D.a) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.patch_B_spt hV
    (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Support in the case 32 of the fundamental domain. -/
theorem Valid.supLeaf32_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j = 2 * D.a - D.q) (_hc1 : ¬ D.q = 0)
    (hc2 : (D.r : ℤ) * j = 2 * D.a - D.g) (hc3 : i = D.a) (_hc4 : i < D.h - D.a) (hc5 : D.z = 0) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.patch_Z_spt hV
    (by omega) (by omega) (by omega)

/-- Support in the case 33 of the fundamental domain. -/
theorem Valid.supLeaf33_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j = 2 * D.a - D.q) (hc1 : ¬ D.q = 0)
    (hc2 : (D.r : ℤ) * j = 2 * D.a - D.g) (hc3 : i = D.a) (hc4 : i < D.h - D.a) (hc5 : ¬ D.z = 0) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.patch_Ra_spt hV
    (by omega) (by omega) (by omega) (by omega)

/-- Support in the case 34 of the fundamental domain. -/
theorem Valid.supLeaf34_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j = 2 * D.a - D.q) (_hc1 : ¬ D.q = 0)
    (hc2 : (D.r : ℤ) * j = 2 * D.a - D.g) (hc3 : i = D.a) (hc4 : i = D.h - D.a) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.patch_Z_spt hV
    (by omega) (by omega) (by omega)

/-- Support in the case 35 of the fundamental domain. -/
theorem Valid.supLeaf35_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j = 2 * D.a - D.q) (_hc1 : ¬ D.q = 0)
    (hc2 : (D.r : ℤ) * j = 2 * D.a - D.g) (hc3 : i = D.a) (hc4 : D.h - D.a < i) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.suppAt_of_opp_spt (hD.patch_Cg_spt (hD.candidate_oppFun_spt hV)
    (j := D.ix (2 * D.a) - j) (i := D.h - i)
    (by omega) (by omega) (by omega) (by omega))

/-- Support in the case 36 of the fundamental domain. -/
theorem Valid.supLeaf36_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j = 2 * D.a - D.q) (hc1 : ¬ D.q = 0)
    (hc2 : (D.r : ℤ) * j = 2 * D.a - D.g) (hc3 : D.a < i) (hc4 : i < D.h - D.a) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.patch_J_spt hV
    (by omega) (by omega) (by simp only [InJ_spt]; omega) (by simp only [InJ_spt]; omega)
    (by simp only [InJ_spt]; omega) (by simp only [InJ_spt]; omega)
    (by simp only [InJ_spt]; omega)

/-- Support in the case 37 of the fundamental domain. -/
theorem Valid.supLeaf37_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j = 2 * D.a - D.q) (_hc1 : ¬ D.q = 0)
    (hc2 : (D.r : ℤ) * j = 2 * D.a - D.g) (_hc3 : D.a < i) (hc4 : i = D.h - D.a) (hc5 : D.z = 0) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.suppAt_of_opp_spt (hD.patch_Z_spt (hD.candidate_oppFun_spt hV)
    (j := D.ix (2 * D.a) - j) (i := D.h - i)
    (by omega) (by omega) (by omega))

/-- Support in the case 38 of the fundamental domain. -/
theorem Valid.supLeaf38_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j = 2 * D.a - D.q) (hc1 : ¬ D.q = 0)
    (hc2 : (D.r : ℤ) * j = 2 * D.a - D.g) (hc3 : D.a < i) (hc4 : i = D.h - D.a) (hc5 : ¬ D.z = 0) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.patch_J_spt hV
    (by omega) (by omega) (by simp only [InJ_spt]; omega) (by simp only [InJ_spt]; omega)
    (by simp only [InJ_spt]; omega) (by simp only [InJ_spt]; omega)
    (by simp only [InJ_spt]; omega)

/-- Support in the case 39 of the fundamental domain. -/
theorem Valid.supLeaf39_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j = 2 * D.a - D.q) (_hc1 : ¬ D.q = 0)
    (hc2 : (D.r : ℤ) * j = 2 * D.a - D.g) (_hc3 : D.a < i) (hc4 : D.h - D.a < i) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.suppAt_of_opp_spt (hD.patch_Cg_spt (hD.candidate_oppFun_spt hV)
    (j := D.ix (2 * D.a) - j) (i := D.h - i)
    (by omega) (by omega) (by omega) (by omega))

/-- Support in the case 40 of the fundamental domain. -/
theorem Valid.supLeaf40_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j = 2 * D.a - D.q) (hc1 : ¬ D.q = 0)
    (hc2 : 2 * D.a - D.g < (D.r : ℤ) * j) (hc3 : i < D.h - D.g) (hc4 : i < D.g) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.patch_Cg_spt hV
    (by omega) (by omega) (by omega) (by omega)

/-- Support in the case 41 of the fundamental domain. -/
theorem Valid.supLeaf41_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j = 2 * D.a - D.q) (hc1 : ¬ D.q = 0)
    (hc2 : 2 * D.a - D.g < (D.r : ℤ) * j) (hc3 : i < D.h - D.g) (hc4 : i = D.g) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.patch_J_spt hV
    (by omega) (by omega) (by simp only [InJ_spt]; omega) (by simp only [InJ_spt]; omega)
    (by simp only [InJ_spt]; omega) (by simp only [InJ_spt]; omega)
    (by simp only [InJ_spt]; omega)

/-- Support in the case 42 of the fundamental domain. -/
theorem Valid.supLeaf42_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j = 2 * D.a - D.q) (hc1 : ¬ D.q = 0)
    (hc2 : 2 * D.a - D.g < (D.r : ℤ) * j) (hc3 : i < D.h - D.g) (hc4 : D.g < i) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.patch_J_spt hV
    (by omega) (by omega) (by simp only [InJ_spt]; omega) (by simp only [InJ_spt]; omega)
    (by simp only [InJ_spt]; omega) (by simp only [InJ_spt]; omega)
    (by simp only [InJ_spt]; omega)

/-- Support in the case 43 of the fundamental domain. -/
theorem Valid.supLeaf43_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j = 2 * D.a - D.q) (hc1 : ¬ D.q = 0)
    (hc2 : 2 * D.a - D.g < (D.r : ℤ) * j) (hc3 : i = D.h - D.g) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.suppAt_of_opp_spt (hD.patch_Rg_spt (hD.candidate_oppFun_spt hV)
    (j := D.ix (2 * D.a) - j) (i := D.h - i)
    (by omega) (by omega) (by omega) (by omega))

/-- Support in the case 44 of the fundamental domain. -/
theorem Valid.supLeaf44_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : (D.r : ℤ) * j = 2 * D.a - D.q) (hc1 : ¬ D.q = 0)
    (hc2 : 2 * D.a - D.g < (D.r : ℤ) * j) (hc3 : D.h - D.g < i) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.suppAt_of_opp_spt (hD.patch_F_spt (hD.candidate_oppFun_spt hV)
    (j := D.ix (2 * D.a) - j) (i := D.h - i)
    (by omega) (by omega) (by omega) (by omega) (by omega))

/-- Support in the case 45 of the fundamental domain. -/
theorem Valid.supLeaf45_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : 2 * D.a - D.q < (D.r : ℤ) * j) (hc1 : i < D.a) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.patch_B_spt hV
    (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Support in the case 46 of the fundamental domain. -/
theorem Valid.supLeaf46_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : 2 * D.a - D.q < (D.r : ℤ) * j) (hc1 : i = D.a) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.patch_Ra_spt hV
    (by omega) (by omega) (by omega) (by omega)

/-- Support in the case 47 of the fundamental domain. -/
theorem Valid.supLeaf47_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : 2 * D.a - D.q < (D.r : ℤ) * j) (hc1 : D.a < i)
    (hc2 : (D.r : ℤ) * j < 2 * D.a) (hc3 : i < D.h - D.g) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.patch_J_spt hV
    (by omega) (by omega) (by simp only [InJ_spt]; omega) (by simp only [InJ_spt]; omega)
    (by simp only [InJ_spt]; omega) (by simp only [InJ_spt]; omega)
    (by simp only [InJ_spt]; omega)

/-- Support in the case 48 of the fundamental domain. -/
theorem Valid.supLeaf48_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : 2 * D.a - D.q < (D.r : ℤ) * j) (hc1 : D.a < i)
    (hc2 : (D.r : ℤ) * j < 2 * D.a) (hc3 : i = D.h - D.g) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.suppAt_of_opp_spt (hD.patch_Rg_spt (hD.candidate_oppFun_spt hV)
    (j := D.ix (2 * D.a) - j) (i := D.h - i)
    (by omega) (by omega) (by omega) (by omega))

/-- Support in the case 49 of the fundamental domain. -/
theorem Valid.supLeaf49_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : 2 * D.a - D.q < (D.r : ℤ) * j) (hc1 : D.a < i)
    (hc2 : (D.r : ℤ) * j < 2 * D.a) (hc3 : D.h - D.g < i) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.suppAt_of_opp_spt (hD.patch_F_spt (hD.candidate_oppFun_spt hV)
    (j := D.ix (2 * D.a) - j) (i := D.h - i)
    (by omega) (by omega) (by omega) (by omega) (by omega))

/-- Support in the case 50 of the fundamental domain. -/
theorem Valid.supLeaf50_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : 2 * D.a - D.q < (D.r : ℤ) * j) (hc1 : D.a < i)
    (hc2 : (D.r : ℤ) * j = 2 * D.a) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.suppAt_of_opp_spt (hD.patch_C0_spt (hD.candidate_oppFun_spt hV)
    (j := D.ix (2 * D.a) - j) (i := D.h - i)
    (by omega) (by omega) (by omega) (by omega))

/-- Support in the case 51 of the fundamental domain. -/
theorem Valid.supLeaf51_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (_hc0 : 2 * D.a - D.q < (D.r : ℤ) * j) (hc1 : D.a < i)
    (hc2 : 2 * D.a < (D.r : ℤ) * j) (hc3 : i < D.h - D.a) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.patch_S_spt hV
    (by omega) (by omega) (by omega) (by omega)

/-- Support in the case 52 of the fundamental domain. -/
theorem Valid.supLeaf52_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (_hc0 : 2 * D.a - D.q < (D.r : ℤ) * j) (hc1 : D.a < i)
    (hc2 : 2 * D.a < (D.r : ℤ) * j) (hc3 : i = D.h - D.a) (hc4 : i < D.a + D.c) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.patch_S_spt hV
    (by omega) (by omega) (by omega) (by omega)

/-- Support in the case 53 of the fundamental domain. -/
theorem Valid.supLeaf53_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (_hc0 : 2 * D.a - D.q < (D.r : ℤ) * j) (hc1 : D.a < i)
    (hc2 : 2 * D.a < (D.r : ℤ) * j) (hc3 : i = D.h - D.a) (hc4 : i = D.a + D.c) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.patch_RSt_spt hV
    (by omega) (by omega) (by omega)

/-- Support in the case 54 of the fundamental domain. -/
theorem Valid.supLeaf54_spt (_hD : D.Valid) {V : ℤ → ℤ → ℤ} (_hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (_hc0 : 2 * D.a - D.q < (D.r : ℤ) * j) (_hc1 : D.a < i)
    (_hc2 : 2 * D.a < (D.r : ℤ) * j) (hc3 : i = D.h - D.a) (hc4 : D.a + D.c < i) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exfalso; omega

/-- Support in the case 55 of the fundamental domain. -/
theorem Valid.supLeaf55_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V)
    {j i : ℤ} (hF : D.Facts_spt j i) (hc0 : 2 * D.a - D.q < (D.r : ℤ) * j) (hc1 : D.a < i)
    (hc2 : 2 * D.a < (D.r : ℤ) * j) (hc3 : D.h - D.a < i) :
    SuppAt_spt D.r D.s V j i := by
  obtain ⟨hi0, hi1, hdom, ha, hq0, hz0, haz, hgc, hgz, hNa, hc', he, hht, htt, hr, hpar, hq0',
    hz0', hXo⟩ := hF
  exact hD.patch_S_spt hV
    (by omega) (by omega) (by omega) (by omega)

end RectData

end

end FLatticePaper.Section9.SlopeGrid
