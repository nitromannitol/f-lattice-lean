import FLatticePaper.Section9.SlopeGrid.ChartSupportLines

/-! # Support of the rectangle rule: the axes of `L` (the proof of Lemma 9.4)

The axes of the child's profile inside the region, and every piece equals `L` there; hence every
candidate equals `L` on the axes. -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper

noncomputable section

namespace RectData

variable {D : RectData}

/-! ### The axes of `L` -/

theorem child_eval_spt (j i : ℤ) :
    D.childProfile.eval j i = (D.ell : ℚ) / D.h * ((D.r : ℚ) * j) * i + i / D.h := by
  simp only [childProfile, xyProfile_eval]; ring

variable (D) in
/-- The points of the axes inside the region `[-c, 2a + c] × [0, h]`. -/
def AxPt_spt (j i : ℤ) : Prop :=
  i = 0 ∨ i = D.h ∨ (D.eps = 0 ∧ ((D.r : ℤ) * j = 2 * D.a + D.c ∨ (D.r : ℤ) * j = -D.c))

theorem Valid.axPt_of_onAxis_spt (hD : D.Valid) {j i : ℤ}
    (hax : OnAxis D.r D.s D.childProfile j i) (h1 : -D.c ≤ (D.r : ℤ) * j)
    (h2 : (D.r : ℤ) * j ≤ 2 * D.a + D.c) (h3 : 0 ≤ i) (h4 : i ≤ D.h) : D.AxPt_spt j i := by
  have hh := hD.h_pos
  have ha := hD.a_pos
  have hdet := hD.det_h
  have hhq : (D.h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
  have hr0 : (D.r : ℚ) ≠ 0 := by exact_mod_cast (r_pos_of hD.r_cases).ne'
  rcases hax with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- a row: `h ∣ i`
    simp only [Profile.hslope, childProfile, xyProfile, mul_zero, add_zero] at hk
    have h0 : (D.ell : ℚ) / D.h * i = k := mul_left_cancel₀ hr0 (by rw [← hk]; ring)
    have h1 : (D.ell : ℚ) * i = k * D.h := by
      rw [div_mul_eq_mul_div, div_eq_iff hhq] at h0; exact h0
    have h1' : D.ell * i = k * D.h := by exact_mod_cast h1
    have hi : i = D.h * (D.b * i - D.a * k) := by linear_combination (-i) * hdet - D.a * h1'
    rcases lt_trichotomy (D.b * i - D.a * k) 0 with hm | hm | hm
    · nlinarith
    · left; rw [hi, hm, mul_zero]
    · right; left
      have : D.b * i - D.a * k ≤ 1 := by
        by_contra hc; push_neg at hc; nlinarith
      have : D.b * i - D.a * k = 1 := by omega
      rw [hi, this, mul_one]
  · -- a column: `x ≡ a (mod h)`
    simp only [Profile.vslope, childProfile, xyProfile, RectData.s] at hk
    have h1 : (D.ell : ℚ) * ((D.r : ℚ) * j) + 1 = (vUnit D.r : ℚ) * k * D.h := by
      have : (D.r : ℚ) * (D.ell / D.h) * j + 1 / D.h = (vUnit D.r : ℚ) * k := hk
      field_simp at this; linear_combination this
    have h1' : D.ell * ((D.r : ℤ) * j) + 1 = (vUnit D.r : ℤ) * k * D.h := by exact_mod_cast h1
    set X := (D.r : ℤ) * j with hX
    set m := D.b * X - D.a * (vUnit D.r : ℤ) * k with hm
    have hx : X - D.a = D.h * m := by linear_combination (-X) * hdet - D.a * h1'
    have hce := hD.c_eq_h_spt
    have he := hD.eps_le
    rcases lt_trichotomy m 0 with hm0 | hm0 | hm0
    · have : m = -1 := by
        by_contra hc
        have : m ≤ -2 := by omega
        have : D.h * m ≤ D.h * (-2) := mul_le_mul_of_nonneg_left this hh.le
        rcases (by omega : D.eps = 0 ∨ D.eps = 1) with e | e <;> rw [e] at hce
            <;> push_cast at hce <;>
          nlinarith
      rcases (by omega : D.eps = 0 ∨ D.eps = 1) with e | e
      · right; right; refine ⟨e, Or.inr ?_⟩
        rw [e] at hce; push_cast at hce; rw [this] at hx; linarith
      · exfalso; rw [e] at hce; push_cast at hce; rw [this] at hx; linarith
    · exfalso
      rw [hm0, mul_zero] at hx
      have hXa : X = D.a := by linarith
      rcases hD.r_cases with hr | hr
      · have hb := (hD.chart_one hr).1
        have hs : ((vUnit D.r : ℕ) : ℤ) = 2 := by rw [hr]; rfl
        rw [hs, hXa] at h1'
        have : D.b * D.h = 2 * k * D.h := by linear_combination h1' + hdet
        have := mul_right_cancel₀ hh.ne' this
        exact (Int.not_even_iff_odd.mpr hb) ⟨k, by rw [this]; ring⟩
      · have ha2 := (hD.chart_two hr).1
        have : X = 2 * j := by rw [hX, hr]; rfl
        exact (Int.not_even_iff_odd.mpr ha2) ⟨j, by omega⟩
    · have : m = 1 := by
        by_contra hc
        have : 2 ≤ m := by omega
        have : D.h * 2 ≤ D.h * m := mul_le_mul_of_nonneg_left this hh.le
        rcases (by omega : D.eps = 0 ∨ D.eps = 1) with e | e <;> rw [e] at hce
            <;> push_cast at hce <;>
          nlinarith
      rcases (by omega : D.eps = 0 ∨ D.eps = 1) with e | e
      · right; right; refine ⟨e, Or.inl ?_⟩
        rw [e] at hce; push_cast at hce; rw [this] at hx; linarith
      · exfalso; rw [e] at hce; push_cast at hce; rw [this] at hx; linarith

theorem lower_cases_spt {L : Piece} (h : L ∈ D.lowerPieces) :
    (D.g ≠ 0 ∧ L = D.pieceF) ∨ (∃ k : ℕ, k ≤ D.N ∧ L = D.pieceP k) ∨ L = D.pieceS := by
  simp only [lowerPieces, List.mem_append, List.mem_map, List.mem_range] at h
  rcases h with (h | ⟨k, hk, rfl⟩) | h
  · split_ifs at h with hg
    · simp at h
    · simp at h; exact Or.inl ⟨hg, h⟩
  · exact Or.inr (Or.inl ⟨k, by omega, rfl⟩)
  · simp at h; exact Or.inr (Or.inr h)

theorem child_row0_spt (j : ℤ) : D.childProfile.eval j 0 = 0 := by
  rw [child_eval_spt]; simp

theorem Valid.child_rowh_spt (hD : D.Valid) (j : ℤ) :
    D.childProfile.eval j D.h = D.ell * ((D.r : ℚ) * j) + 1 := by
  have hh : (D.h : ℚ) ≠ 0 := by exact_mod_cast hD.h_pos.ne'
  rw [child_eval_spt]; field_simp

/-- On the column `x = 2a + c` (for `P`) the profile is `(2b + d) y`. -/
theorem Valid.child_colR_spt (hD : D.Valid) (he : D.eps = 0) {j : ℤ}
    (hj : (D.r : ℤ) * j = 2 * D.a + D.c) (i : ℤ) :
    D.childProfile.eval j i = (2 * D.b + D.d) * i := by
  have hh : (D.h : ℚ) ≠ 0 := by exact_mod_cast hD.h_pos.ne'
  have hdet : (D.b : ℚ) * D.h - D.a * D.ell = 1 := by exact_mod_cast hD.det_h
  have hj' : (D.r : ℚ) * j = 2 * D.a + D.c := by exact_mod_cast hj
  have hc : (D.c : ℚ) = D.h - D.a := by
    have := hD.c_eq_h_spt; rw [he] at this; push_cast at this
    have : D.c = D.h - D.a := by linarith
    exact_mod_cast this
  have hl : (D.ell : ℚ) = D.b + D.d := by
    unfold ell d t; rw [he]; push_cast; ring
  rw [child_eval_spt, hj', hc]
  field_simp
  rw [hl] at hdet ⊢
  linear_combination (-(i : ℚ)) * hdet

theorem Valid.adjP_ne_spt (hD : D.Valid) {j i : ℤ} (hj : (D.r : ℤ) * j ≠ D.g) :
    D.adjP j i = 0 := by
  unfold adjP bump
  split_ifs with h1 h2 <;> try rfl
  exfalso; apply hj
  simp only [Prod.mk.injEq] at h2
  rw [h2.1]; exact hD.r_mul_ix hD.r_dvd_g

/-- The lower pieces equal `L` at the points of the axes. -/
theorem Valid.lower_axis_spt (hD : D.Valid) {L : Piece} (hL : L ∈ D.lowerPieces) {j i : ℤ}
    (hp : (j, i) ∈ L.region) (hax : D.AxPt_spt j i) :
    (L.val j i : ℚ) = D.childProfile.eval j i := by
  have ha := hD.a_pos
  have hc := hD.c_pos
  have hg0 := hD.g_nonneg
  have hh := hD.h_pos
  have hce := hD.c_eq_h_spt
  have he := hD.eps_le
  have hN : (0 : ℤ) ≤ D.N := by positivity
  have hgN := hD.g_zero
  have hcg : D.c = D.g + 2 * D.N * D.a := rfl
  have hht : D.h = (D.t : ℤ) * D.a + D.a + D.g := by unfold h; ring
  have hta : D.t = 2 * D.N + D.eps := rfl
  rcases lower_cases_spt hL with ⟨hg, rfl⟩ | ⟨k, hk, rfl⟩ | rfl
  · obtain ⟨h1, h2, h3, h4⟩ := hp
    have hhg : D.g < D.h := by nlinarith
    have hax' := hax
    rcases hax' with rfl | rfl | ⟨-, h5 | h5⟩
    · have hf := (hD.frames.1 hg) j 0 (Or.inr (Or.inr (Or.inl rfl)))
      have hadj : D.adjF j 0 = 0 := by
        unfold adjF bump; split_ifs with h6 h7 <;> try rfl
        simp only [Prod.mk.injEq] at h7; exact absurd h7.2.symm hg
      simp only [pieceF]; push_cast; rw [hf, hadj, child_row0_spt]; simp
    · exact absurd h4 (by omega)
    · nlinarith
    · linarith
  · obtain ⟨h1, h2, h3, h4⟩ := hp
    simp only [uP] at h1 h2
    have hkN : (k : ℤ) ≤ D.N := by exact_mod_cast hk
    have hha : D.a < D.h := by
      rcases Nat.eq_zero_or_pos D.t with ht | ht
      · have : D.g ≠ 0 := fun h0 => by have := hgN h0; omega
        rw [ht] at hht; push_cast at hht; omega
      · have : (1 : ℤ) ≤ D.t := by exact_mod_cast ht
        nlinarith
    have hax' := hax
    have hf := hD.frames.2.1
    have hrix : (D.r : ℤ) * (j - D.ix (D.uP k)) = (D.r : ℤ) * j - D.uP k := by
      rw [mul_sub, hD.ix_uP_spt, mul_add, hD.r_mul_ix hD.r_dvd_g,
        show (D.r : ℤ) * (k * D.ix (2 * D.a)) = k * (D.r * D.ix (2 * D.a)) by ring,
        hD.r_mul_ix_two_a]; unfold uP; ring
    rcases hax' with rfl | rfl | ⟨he0, h5 | h5⟩
    · have hf0 := hf (j - D.ix (D.uP k)) 0 (Or.inr (Or.inr (Or.inl rfl)))
      have hadj : D.adjP j 0 = 0 := by
        unfold adjP bump; split_ifs with h6 h7 <;> try rfl
        simp only [Prod.mk.injEq] at h7; omega
      simp only [pieceP]; push_cast; rw [hf0, child_row0_spt]; split_ifs <;> simp [hadj]
    · omega
    · have hkN' : (k : ℤ) = D.N := by
        by_contra hne
        have : (k : ℤ) + 1 ≤ D.N := by omega
        nlinarith
      have hx : (D.r : ℤ) * (j - D.ix (D.uP k)) = 2 * D.a := by
        rw [hrix]; unfold uP; rw [hkN']; linarith
      have hf0 := hf (j - D.ix (D.uP k)) i (Or.inr (Or.inl hx))
      have hadj : D.adjP j i = 0 := hD.adjP_ne_spt (by intro h6; nlinarith)
      have ha' : (D.a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
      have hx' : ((D.r : ℤ) * (j - D.ix (D.uP k)) : ℚ) = 2 * D.a := by exact_mod_cast hx
      simp only [pieceP]; push_cast
      rw [hf0, hD.child_colR_spt he0 h5, hadj]
      have hkQ : (k : ℚ) = D.N := by exact_mod_cast hkN'
      push_cast at hx' ⊢; rw [hx', hkQ]
      split_ifs <;> simp only [add_zero] <;> field_simp <;> unfold d <;> push_cast <;> ring
    · nlinarith
  · obtain ⟨h1, h2, h3, h4⟩ := hp
    have hax' := hax
    have hf := hD.frames.2.2
    have hrm := hD.r_mul_ix_two_a
    have hc' : (D.c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
    have hdet : (D.b : ℚ) * D.c - D.a * D.d = 1 := by exact_mod_cast hD.det_c
    have hrm' : (D.r : ℚ) * D.ix (2 * D.a) = 2 * D.a := by exact_mod_cast hrm
    rcases hax' with rfl | rfl | ⟨he0, h5 | h5⟩
    · omega
    · have he0 : D.eps = 0 := by
        by_contra hne
        have : D.eps = 1 := by omega
        rw [this] at hce; push_cast at hce; linarith
      have hhc : D.h - D.a = D.c := by rw [he0] at hce; push_cast at hce; linarith
      have hf0 := hf (j - D.ix (2 * D.a)) (D.h - D.a) (Or.inr (Or.inr (Or.inr hhc)))
      have hl : (D.ell : ℚ) = D.b + D.d := by unfold ell d t; rw [he0]; push_cast; ring
      have hhc' : (D.h : ℚ) - D.a = D.c := by exact_mod_cast hhc
      simp only [pieceS]; push_cast
      rw [hf0]; push_cast
      have hx2 : (D.r : ℚ) * ((j : ℚ) - D.ix (2 * D.a)) = D.r * j - 2 * D.a := by
        rw [mul_sub, hrm']
      rw [hD.child_rowh_spt, hl, hx2, hhc']
      field_simp
      linear_combination 2 * hdet
    · have hx : (D.r : ℤ) * (j - D.ix (2 * D.a)) = D.c := by rw [mul_sub, hrm]; linarith
      have hf0 := hf (j - D.ix (2 * D.a)) (i - D.a) (Or.inr (Or.inl hx))
      have hx' : ((D.r : ℤ) * (j - D.ix (2 * D.a)) : ℚ) = D.c := by exact_mod_cast hx
      have h5' : ((D.r : ℤ) * j : ℚ) = 2 * D.a + D.c := by exact_mod_cast h5
      simp only [pieceS]; push_cast
      rw [hf0, hD.child_colR_spt he0 h5]
      push_cast at hx' h5' ⊢
      rw [hx', h5']
      field_simp
      linear_combination hdet
    · linarith

theorem Valid.lower_bounds_spt (hD : D.Valid) {L : Piece} (hL : L ∈ D.lowerPieces) {j i : ℤ}
    (hp : (j, i) ∈ L.region) :
    0 ≤ (D.r : ℤ) * j ∧ (D.r : ℤ) * j ≤ 2 * D.a + D.c ∧ 0 ≤ i ∧ i ≤ D.h := by
  have ha := hD.a_pos
  have hg0 := hD.g_nonneg
  have hce := hD.c_eq_h_spt
  have he := hD.eps_le
  have hN : (0 : ℤ) ≤ D.N := by positivity
  have hcg : D.c = D.g + 2 * D.N * D.a := rfl
  have hht : D.h = (D.t : ℤ) * D.a + D.a + D.g := by unfold h; ring
  have hta : D.t = 2 * D.N + D.eps := rfl
  have hc1 : D.a + D.c ≤ D.h := by
    rcases (by omega : D.eps = 0 ∨ D.eps = 1) with e | e <;> rw [e] at hce <;> push_cast at hce <;>
      linarith
  rcases lower_cases_spt hL with ⟨hg, rfl⟩ | ⟨k, hk, rfl⟩ | rfl
  · obtain ⟨h1, h2, h3, h4⟩ := hp
    exact ⟨h1, by nlinarith, h3, by nlinarith⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hp
    simp only [uP] at h1 h2
    have hkN : (k : ℤ) ≤ D.N := by exact_mod_cast hk
    exact ⟨by nlinarith, by nlinarith, h3, by nlinarith⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hp
    exact ⟨by linarith, h2, by linarith, by linarith⟩

theorem Valid.axPt_opp_spt (hD : D.Valid) {j i : ℤ} (hax : D.AxPt_spt j i) :
    D.AxPt_spt (D.ix (2 * D.a) - j) (D.h - i) := by
  have hx : (D.r : ℤ) * (D.ix (2 * D.a) - j) = 2 * D.a - D.r * j := by
    rw [mul_sub, hD.r_mul_ix_two_a]
  unfold AxPt_spt at hax ⊢
  rw [hx]
  rcases hax with h | h | ⟨e, h | h⟩
  · right; left; omega
  · left; omega
  · right; right; exact ⟨e, Or.inr (by omega)⟩
  · right; right; exact ⟨e, Or.inl (by omega)⟩

/-- The strip parts equal `L` at the points of the axes (only `q = 0` reaches them). -/
theorem Valid.strip_axis_spt (hD : D.Valid) {k : ℕ} (hk : k < D.t) {j i : ℤ}
    (hp : (j, i) ∈ D.regionJ k) (hax : D.AxPt_spt j i) :
    (D.stripVal j i : ℚ) = D.childProfile.eval j i := by
  have ha := hD.a_pos
  have hg0 := hD.g_nonneg
  have hc := hD.c_pos
  have hq0 := hD.q_nonneg
  have hkq : (0 : ℤ) ≤ k * D.a := by positivity
  have hk1 : ((k : ℤ) + 1) * D.a ≤ D.t * D.a :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) ha.le
  have hht : D.h = (D.t : ℤ) * D.a + D.a + D.g := by unfold h; ring
  have hqa : D.q ≤ D.a := by have := hD.z_nonneg; unfold a; omega
  -- `g = 0` forces `q = 0`
  have hgq : D.g = 0 → D.q = 0 := by
    intro hg; unfold g at hg; split at hg
    · have := hD.z_nonneg; unfold a at hg; omega
    · exact hg
  have hmem : D.pieceJ k ∈ D.pieces := mem_pieces_J_spt hk
  have two : D.q = 0 → 0 ≤ j → j ≤ 1 → D.stripVal j i = D.twoCol j i := fun hq a1 a2 =>
    hD.stripTwoCol hq _ hmem (j, i) hp a1 a2
  rcases hp with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
    rcases hax with rfl | rfl | ⟨-, h5 | h5⟩
  · have hg : D.g = 0 := by nlinarith
    have hq := hgq hg
    obtain ⟨ha1, hr⟩ := hD.a_eq_one_of_q_spt hq
    have hr' : (D.r : ℤ) = 2 := by rw [hr]; rfl
    simp only at h1 h2
    rw [hr'] at h1 h2
    rw [two hq (by omega) (by omega)]
    have hh := hD.h_pos
    have : D.twoCol j 0 = 0 := by
      simp only [twoCol]; split_ifs <;> first | rfl | omega
    rw [this, child_row0_spt]; simp
  · nlinarith
  · linarith
  · linarith
  · linarith
  · have hg : D.g = 0 := by nlinarith
    have hq := hgq hg
    obtain ⟨ha1, hr⟩ := hD.a_eq_one_of_q_spt hq
    have hr' : (D.r : ℤ) = 2 := by rw [hr]; rfl
    have hdet := hD.det_h
    rw [ha1] at hdet
    simp only at h1 h2
    rw [hr'] at h1 h2
    rw [two hq (by omega) (by omega), hD.child_rowh_spt]
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl
    · simp [twoCol]
    · simp only [twoCol, one_ne_zero, if_false, hD.h_pos.ne']
      have hdq : (D.b : ℚ) * D.h - 1 * D.ell = 1 := by exact_mod_cast hdet
      have hrq : (D.r : ℚ) = 2 := by exact_mod_cast hr'
      push_cast; linear_combination 2 * hdq - (D.ell : ℚ) * hrq
  · linarith
  · linarith

/-- Every piece equals `L` at the points of the axes. -/
theorem Valid.piece_axis_spt (hD : D.Valid) {P : Piece} (hP : P ∈ D.pieces) {j i : ℤ}
    (hp : (j, i) ∈ P.region) (hax : OnAxis D.r D.s D.childProfile j i) :
    (P.val j i : ℚ) = D.childProfile.eval j i := by
  have hc := hD.c_pos
  have ha := hD.a_pos
  have hh := hD.h_pos
  rcases mem_pieces_cases_spt hP with hL | ⟨L, hL, rfl⟩ | ⟨k, hk, rfl⟩
  · obtain ⟨b1, b2, b3, b4⟩ := hD.lower_bounds_spt hL hp
    exact hD.lower_axis_spt hL hp (hD.axPt_of_onAxis_spt hax (by linarith) b2 b3 b4)
  · have hp' : (D.ix (2 * D.a) - j, D.h - i) ∈ L.region := hp
    obtain ⟨b1, b2, b3, b4⟩ := hD.lower_bounds_spt hL hp'
    have hx : (D.r : ℤ) * (D.ix (2 * D.a) - j) = 2 * D.a - D.r * j := by
      rw [mul_sub, hD.r_mul_ix_two_a]
    rw [hx] at b1 b2
    have hA := hD.axPt_opp_spt (hD.axPt_of_onAxis_spt hax (by linarith) (by linarith) (by linarith)
      (by linarith))
    have := hD.lower_axis_spt hL hp' hA
    simp only [oppPiece]
    push_cast
    rw [this, hD.child_opp_eval_spt]
    have hdet : (D.b : ℚ) * D.h - D.a * D.ell = 1 := by exact_mod_cast hD.det_h
    linear_combination (-2 : ℚ) * hdet
  · have hb : 0 ≤ (D.r : ℤ) * j ∧ (D.r : ℤ) * j ≤ 2 * D.a ∧ 0 ≤ i ∧ i ≤ D.h := by
      have hkq : (0 : ℤ) ≤ k * D.a := by positivity
      have hk1 : ((k : ℤ) + 1) * D.a ≤ D.t * D.a :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk) ha.le
      have hht : D.h = (D.t : ℤ) * D.a + D.a + D.g := by unfold h; ring
      have hg0 := hD.g_nonneg
      have hq0 := hD.q_nonneg
      rcases hp with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · exact ⟨h1, by linarith, by nlinarith, by nlinarith⟩
      · exact ⟨by linarith, h2, by nlinarith, by nlinarith⟩
    exact hD.strip_axis_spt hk hp (hD.axPt_of_onAxis_spt hax (by linarith)
        (by linarith) hb.2.2.1 hb.2.2.2)

/-- `λ` times the horizontal period is an allowed vertical change. -/
theorem Valid.lam_perJ_spt (hD : D.Valid) :
    D.childProfile.lam * D.perJ = (((if D.eps = 0 then 2 else 1) * D.ell : ℤ) : ℚ) := by
  have hh : (D.h : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hD.h_pos)
  have hPq : (D.r : ℚ) * D.perJ = (if D.eps = 0 then 2 else 1) * D.h := by
    have : ((D.r : ℤ) * D.perJ : ℤ) = (if D.eps = 0 then 2 else 1) * D.h := hD.r_mul_perJ_spt
    have h2 : (((if D.eps = 0 then 2 else 1 : ℤ)) : ℚ) = if D.eps = 0 then 2 else 1 := by
      split <;> simp
    rw [← h2]; exact_mod_cast this
  have h2 : (((if D.eps = 0 then 2 else 1 : ℤ)) : ℚ) = if D.eps = 0 then 2 else 1 := by
    split <;> simp
  rw [lam_child_spt]; push_cast
  calc (D.r : ℚ) * (D.ell / D.h) * D.perJ = D.ell / D.h * ((D.r : ℚ) * D.perJ) := by ring
    _ = _ := by rw [hPq]; field_simp

/-- **Axes**: every candidate equals `L` on the axes of `L`. -/
theorem Valid.candAxis_spt (hD : D.Valid) (hcov : D.Coverage) : D.CandAxis := by
  intro V hV j i hax
  obtain ⟨k, l, P, hP, hsq⟩ := hcov j i
  have hmem : (j + k * D.perJ, i + l * D.perI) ∈ P.region := hsq (by simp [square])
  have hax' : OnAxis D.r D.s D.childProfile (j + k * D.perJ) (i + l * D.perI) := by
    rcases hax with ⟨m, hm⟩ | ⟨m, hm⟩
    · left
      refine ⟨m + D.ell * l, ?_⟩
      have hh : (D.h : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hD.h_pos)
      simp only [Profile.hslope] at hm ⊢
      rw [lam_child_spt] at hm ⊢
      unfold perI; push_cast
      have : (D.r : ℚ) * (D.ell / D.h) * (i + l * D.h) + D.childProfile.tau =
          (D.r : ℚ) * (D.ell / D.h) * i + D.childProfile.tau + D.r * (D.ell * l) := by
        field_simp; ring
      rw [this, hm]; ring
    · right
      obtain ⟨m', hm'⟩ := hD.s_dvd_perB_spt
      refine ⟨m + k * m', ?_⟩
      simp only [Profile.vslope] at hm ⊢
      have hl := hD.lam_perJ_spt
      rw [hm'] at hl
      push_cast at hl ⊢
      rw [show D.childProfile.lam * (j + k * D.perJ) + D.childProfile.sig =
        D.childProfile.lam * j + D.childProfile.sig + k * (D.childProfile.lam * D.perJ) by ring,
        hm, hl]
      simp only [s]; ring
  have h1 := hD.piece_axis_spt hP hmem hax'
  have h2 := hV.1 P hP _ hmem
  have h3 := dfc_periodic_spt (hasInc_h_spt hV.2) (hasInc_v_spt hV.2) k l j i
  rw [h2, h1] at h3
  linarith

end RectData

end

end FLatticePaper.Section9.SlopeGrid
