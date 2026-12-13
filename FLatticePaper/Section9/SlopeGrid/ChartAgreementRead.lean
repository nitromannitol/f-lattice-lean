import FLatticePaper.Section9.SlopeGrid.ChartAgreementMerge

/-! # Agreement of the pieces of the rectangle rule: the readings in rewriting form

Each reading of a piece on a side, a corner or the overlap rectangle, stated with numerical
hypotheses so that the readings can be applied by rewriting with an arithmetic discharger. -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper

noncomputable section

namespace RectData

variable {D : RectData}

theorem agr_adjF_eval (hV : D.Valid) (hg : D.g ≠ 0) (j i : ℤ) :
    D.adjF j i = if D.q = 0 ∧ (D.r : ℤ) * j = D.g ∧ i = D.g then 1 else 0 := by
  obtain ⟨-, -, -, -, hgc, -⟩ := agr_facts hV
  have key : (j, i) = (D.ix D.g, D.g) ↔ ((D.r : ℤ) * j = D.g ∧ i = D.g) := by
    rw [Prod.mk.injEq, eq_comm (a := j), agr_ix_eq hV (agr_dvd hV).2.1, eq_comm (a := D.g)]
  unfold adjF bump
  by_cases h1 : D.q = 0
  · have ho : D.one = true := by
      rcases hgc with ⟨h, -⟩ | ⟨-, h⟩
      · exact h
      · exact absurd (h.trans h1) hg
    rw [if_pos ⟨h1, ho⟩]
    by_cases h2 : (D.r : ℤ) * j = D.g ∧ i = D.g
    · rw [if_pos (key.mpr h2), if_pos ⟨h1, h2⟩]
    · rw [if_neg (mt key.mp h2), if_neg (fun h => h2 h.2)]
  · rw [if_neg (fun h => h1 h.1), if_neg (fun h => h1 h.1)]

/-- The raised corner of `P_0` (`q = 0`, `δ = 2`) in terms of the axis coordinate. -/
theorem agr_adjP_eval (hV : D.Valid) (j i : ℤ) :
    D.adjP j i = if D.q = 0 ∧ D.g = 0 ∧ (D.r : ℤ) * j = 0 ∧ i = D.a then 1 else 0 := by
  obtain ⟨-, fz, -, ha, hgc, -⟩ := agr_facts hV
  unfold adjP bump
  by_cases h1 : D.q = 0 ∧ D.g = 0
  · have ho : ¬ D.one := by
      rcases hgc with ⟨-, h⟩ | ⟨h, -⟩
      · omega
      · simp [h]
    have key : (j, i) = (D.ix D.g, D.a) ↔ ((D.r : ℤ) * j = 0 ∧ i = D.a) := by
      rw [Prod.mk.injEq, eq_comm (a := j), agr_ix_eq hV (agr_dvd hV).2.1, h1.2, eq_comm (a := 0)]
    rw [if_pos ⟨h1.1, ho⟩]
    by_cases h2 : (D.r : ℤ) * j = 0 ∧ i = D.a
    · rw [if_pos (key.mpr h2), if_pos ⟨h1.1, h1.2, h2⟩]
    · rw [if_neg (mt key.mp h2), if_neg (fun h => h2 h.2.2)]
  · rw [if_neg (show ¬(D.q = 0 ∧ D.g = 0 ∧ _) from fun h => h1 ⟨h.1, h.2.1⟩)]
    by_cases h3 : D.q = 0
    · have ho : D.one = true := by
        rcases hgc with ⟨h, -⟩ | ⟨-, h⟩
        · exact h
        · exact absurd ⟨h3, h.trans h3⟩ h1
      rw [if_neg (show ¬(D.q = 0 ∧ ¬D.one = true) from fun h => h.2 ho)]
    · rw [if_neg (show ¬(D.q = 0 ∧ ¬D.one = true) from fun h => h3 h.1)]

/-- The raised corners of the strip (`q = 0`, `δ = 2`) in terms of the axis coordinate. -/
theorem agr_adjJ_eval (hV : D.Valid) (j i : ℤ) :
    D.adjJ j i = if D.q = 0 ∧ D.g = 0 ∧
      (((D.r : ℤ) * j = 2 ∧ i = 0) ∨ ((D.r : ℤ) * j = 0 ∧ i = D.h)) then 1 else 0 := by
  obtain ⟨-, fz, -, ha, hgc, -⟩ := agr_facts hV
  have hr := agr_r_pos hV
  have key1 : (j, i) = (D.ix 2, 0) ↔ ((D.r : ℤ) * j = 2 ∧ i = 0) := by
    rw [Prod.mk.injEq, eq_comm (a := j), agr_ix_eq hV (agr_dvd hV).2.2.2.2.2, eq_comm (a := 2)]
  have key2 : (j, i) = (0, D.h) ↔ ((D.r : ℤ) * j = 0 ∧ i = D.h) := by
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; simp
    · rintro ⟨h, rfl⟩
      exact ⟨by rcases mul_eq_zero.mp h with h | h <;> omega, rfl⟩
  unfold adjJ bump
  by_cases h1 : D.q = 0 ∧ D.g = 0
  · have ho : ¬ D.one := by
      rcases hgc with ⟨-, h⟩ | ⟨h, -⟩
      · omega
      · simp [h]
    rw [if_pos ⟨h1.1, ho⟩]
    by_cases h2 : (D.r : ℤ) * j = 2 ∧ i = 0
    · rw [if_pos (key1.mpr h2), if_neg (fun h => by have := key2.mp h; omega),
        if_pos ⟨h1.1, h1.2, Or.inl h2⟩]; norm_num
    · by_cases h3 : (D.r : ℤ) * j = 0 ∧ i = D.h
      · rw [if_neg (mt key1.mp h2), if_pos (key2.mpr h3), if_pos ⟨h1.1, h1.2, Or.inr h3⟩]
        norm_num
      · rw [if_neg (mt key1.mp h2), if_neg (mt key2.mp h3),
          if_neg (fun h => by rcases h.2.2 with h | h <;> contradiction)]; norm_num
  · rw [if_neg (show ¬(D.q = 0 ∧ D.g = 0 ∧ _) from fun h => h1 ⟨h.1, h.2.1⟩)]
    by_cases h3 : D.q = 0
    · have ho : D.one = true := by
        rcases hgc with ⟨h, -⟩ | ⟨-, h⟩
        · exact h
        · exact absurd ⟨h3, h.trans h3⟩ h1
      rw [if_neg (show ¬(D.q = 0 ∧ ¬D.one = true) from fun h => h.2 ho)]
    · rw [if_neg (show ¬(D.q = 0 ∧ ¬D.one = true) from fun h => h3 h.1)]

section Read

variable (hV : D.Valid) (hA : D.ProfilesAdmissible)
include hV hA

theorem agr_rF_left (hg : D.g ≠ 0) {j i : ℤ} (hj : (D.r : ℤ) * j = 0) :
    D.pieceF.val j i = 0 := agr_F_left hV hA hg hj

theorem agr_rF_bot (hg : D.g ≠ 0) {j i : ℤ} (hi : i = 0) : D.pieceF.val j i = 0 := by
  subst hi; exact agr_F_bot hV hA hg j

theorem agr_rF_right (hg : D.g ≠ 0) {j i : ℤ} (hj : (D.r : ℤ) * j = D.g) :
    D.pieceF.val j i = D.f * i + D.adjF j i := by
  simp only [pieceF]
  rw [agr_std_col (hA.2.2.2.2 hg) hg 1 j i (by rw [hj]; ring)
    (agr_vdvd hV _ (by intro h; simpa using agr_f_even hV h))]; ring

set_option linter.unusedSectionVars false in
theorem agr_rF_top (hg : D.g ≠ 0) {j i : ℤ} (hi : i = D.g) :
    D.pieceF.val j i = D.f * (D.r * j) + D.adjF j i := by
  subst hi; simp only [pieceF]
  rw [agr_std_row (hA.2.2.2.2 hg) hg 1 j D.g (by ring)]; ring

theorem agr_rB_bot {j i : ℤ} (hi : i = 0) : D.agrB.val j i = 0 := by
  subst hi; exact agr_B_bot hV hA j

theorem agr_rB_top {j i : ℤ} (hi : i = D.a) :
    D.agrB.val j i = D.b * (D.r * j) - 1 + D.adjP j i := by
  subst hi
  have ha := agr_a_pos hV
  simp only [agrB]
  rw [agr_std_row hA.2.2.1 ha.ne' 1 _ D.a (by ring), agr_r_sub hV (agr_dvd hV).2.1]
  linear_combination -hV.det

theorem agr_rB_left {j i : ℤ} (hj : (D.r : ℤ) * j = D.g) :
    D.agrB.val j i = D.f * i + D.adjP j i := by
  have ha := agr_a_pos hV
  simp only [agrB]
  rw [agr_std_col hA.2.2.1 ha.ne' 0 _ i (by rw [agr_r_sub hV (agr_dvd hV).2.1, hj]; ring)
    (by simp)]; ring

theorem agr_rB_right {j i : ℤ} (hj : (D.r : ℤ) * j = D.c + 2 * D.a) :
    D.agrB.val j i = (D.d + 2 * D.b) * i := agr_B_right hV hA hj

theorem agr_rS_bot {j i : ℤ} (hi : i = D.a) : D.pieceS.val j i = D.b * (D.r * j) - 1 := by
  subst hi; exact agr_S_bot hV hA j

theorem agr_rS_left {j i : ℤ} (hj : (D.r : ℤ) * j = 2 * D.a) :
    D.pieceS.val j i = 2 * D.b * i - 1 := agr_S_left hV hA i hj

theorem agr_rS_right {j i : ℤ} (hj : (D.r : ℤ) * j = 2 * D.a + D.c) :
    D.pieceS.val j i = D.d * (i - D.a) + D.b * (2 * D.a + D.c) + 2 * D.b * (i - D.a) - 1 :=
  agr_S_right hV hA i hj

theorem agr_rS_top {j i : ℤ} (hi : i = D.a + D.c) :
    D.pieceS.val j i = D.d * (D.r * j - 2 * D.a) + D.b * (D.r * j) + 2 * D.b * D.c - 1 := by
  subst hi; exact agr_S_top hV hA j

theorem agr_rJ_col0 {j i : ℤ} (hj : (D.r : ℤ) * j = 0) : D.agrJ.val j i = D.adjJ j i := by
  simp only [agrJ, stripVal]
  rw [agr_star_col0 hV hA j i hj]; ring

theorem agr_rJ_col2a {j i : ℤ} (hj : (D.r : ℤ) * j = 2 * D.a) :
    D.agrJ.val j i = 2 * D.b * i - 1 + D.adjJ j i := by
  simp only [agrJ, stripVal]
  rw [agr_star_col2a hV hA j i hj]

/-- In `H` the upper standard `S` is carried to itself by the opposite point moved by one
horizontal period, through the reversal of `R_{c,d}`. -/
theorem agr_rS_refl (he : D.eps = 1) (j i : ℤ) :
    D.pieceS.val (D.ix (2 * D.a) - (j + -D.perJ)) (D.h - i) =
      D.pieceS.val j i - 2 * D.b * (D.r * j) - 4 * D.b * (i - D.a) - D.d * (i - D.a) -
        D.d * (D.r * j - 2 * D.a) + D.d * D.c + D.b * (4 * D.a + D.c) + 2 * D.b * D.c := by
  have hh : D.h = 2 * D.a + D.c := by
    simp only [RectData.h, RectData.c, RectData.t, he]; push_cast; ring
  have hd := agr_dvd hV
  have hr := agr_r_pos hV
  have hix : D.perJ = D.ix (2 * D.a) + D.ix D.c := by
    have hdh : (D.r : ℤ) ∣ D.h := by rw [hh]; exact dvd_add hd.1 hd.2.2.2.1
    rw [perJ, if_neg (by omega)]
    apply mul_left_cancel₀ hr.ne'
    rw [mul_add, agr_mul_ix hd.1, agr_mul_ix hd.2.2.2.1, agr_mul_ix hdh, hh]
  have hm : D.ix (2 * D.a) - (j + -D.perJ) - D.ix (2 * D.a) = D.ix D.c - (j - D.ix (2 * D.a)) := by
    rw [hix]; ring
  have hn : D.h - i - D.a = D.c - (i - D.a) := by rw [hh]; ring
  have e1 : (D.r : ℤ) * (D.ix (2 * D.a) - (j + -D.perJ)) = 2 * D.a - D.r * j + (2 * D.a + D.c) := by
    rw [hix, mul_sub, mul_add, mul_neg, mul_add, agr_mul_ix hd.1, agr_mul_ix hd.2.2.2.1]; ring
  have e2 := agr_r_sub hV hd.1 j
  simp only [pieceS]
  rw [hm, hn, agr_std_reflect hV hA, e1, e2]; ring

end Read

section ReadRows

variable (hV : D.Valid) (hR : D.StripRows)
include hV hR

theorem agr_rJ_rowg (hq : 0 < D.q) {j i : ℤ} (h0 : 0 ≤ (D.r : ℤ) * j)
    (h1 : (D.r : ℤ) * j < 2 * D.a) (hi : i = D.g) : D.agrJ.val j i = D.f * (D.r * j) := by
  subst hi; rw [agr_J_rowg hV hR hq h0 h1.le, if_neg h1.ne]; ring

theorem agr_rJ_rowa (hq : 0 < D.q) {j i : ℤ} (h0 : 0 < (D.r : ℤ) * j)
    (h1 : (D.r : ℤ) * j ≤ 2 * D.a) (hi : i = D.a) : D.agrJ.val j i = D.b * (D.r * j) - 1 := by
  subst hi; rw [agr_J_rowa hV hR hq h0.le h1, if_pos h0]

theorem agr_rJ_colg (hq : 0 < D.q) {j i : ℤ} (hj : (D.r : ℤ) * j = D.g)
    (h0 : min D.g D.a ≤ i) (h1 : i ≤ max D.g D.a) : D.agrJ.val j i = D.f * i :=
  agr_J_colg hV hR hq hj h0 h1

end ReadRows

section ReadOverlap

variable (hV : D.Valid) (hA : D.ProfilesAdmissible) (hR : D.StripRows) (hO : D.OverlapAffine)
include hV hA hR hO

/-- Inside `F_*` and the overlap rectangle, the strip reads `F_*`. -/
theorem agr_rJ_OF (hq : 0 < D.q) (hg : D.g ≠ 0) {j i : ℤ} (h1 : D.q ≤ (D.r : ℤ) * j)
    (h2 : (D.r : ℤ) * j ≤ 2 * D.a - D.q) (h3 : min D.g D.a ≤ i) (h4 : i ≤ max D.g D.a)
    (h5 : (D.r : ℤ) * j ≤ D.g) (h6 : i ≤ D.g) : D.agrJ.val j i = D.pieceF.val j i := by
  obtain ⟨fa, fz, fq, fapos, -, -, -, fNa, -, fc, -, -⟩ := agr_facts hV
  have : 0 ≤ D.g := by rcases (agr_facts hV).2.2.2.2.1 with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  exact agr_OF hV hA hR hO hq hg ⟨h1, h2, h3, h4⟩
    ⟨by dsimp only; omega, h5, by dsimp only; omega, h6⟩

/-- Inside the bottom row and the overlap rectangle, the strip reads the bottom row. -/
theorem agr_rJ_OB (hq : 0 < D.q) {j i : ℤ} (h1 : D.q ≤ (D.r : ℤ) * j)
    (h2 : (D.r : ℤ) * j ≤ 2 * D.a - D.q) (h3 : min D.g D.a ≤ i) (h4 : i ≤ max D.g D.a)
    (h5 : D.g ≤ (D.r : ℤ) * j) (h6 : i ≤ D.a) : D.agrJ.val j i = D.agrB.val j i := by
  obtain ⟨fa, fz, fq, fapos, -, -, -, fNa, -, fc, -, -⟩ := agr_facts hV
  have : 0 ≤ D.g := by rcases (agr_facts hV).2.2.2.2.1 with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  exact agr_OB hV hA hR hO hq ⟨h1, h2, h3, h4⟩ ⟨h5, by dsimp only; omega, by dsimp only; omega, h6⟩

/-- Inside `F_*` and the overlap rectangle, `F_*` reads the strip. -/
theorem agr_rF_O (hq : 0 < D.q) (hg : D.g ≠ 0) {j i : ℤ} (h1 : D.q ≤ (D.r : ℤ) * j)
    (h2 : (D.r : ℤ) * j ≤ 2 * D.a - D.q) (h3 : min D.g D.a ≤ i) (h4 : i ≤ max D.g D.a)
    (h5 : (D.r : ℤ) * j ≤ D.g) (h6 : i ≤ D.g) : D.pieceF.val j i = D.agrJ.val j i :=
  (agr_rJ_OF hV hA hR hO hq hg h1 h2 h3 h4 h5 h6).symm

/-- Inside the bottom row and the overlap rectangle, the bottom row reads the strip. -/
theorem agr_rB_O (hq : 0 < D.q) {j i : ℤ} (h1 : D.q ≤ (D.r : ℤ) * j)
    (h2 : (D.r : ℤ) * j ≤ 2 * D.a - D.q) (h3 : min D.g D.a ≤ i) (h4 : i ≤ max D.g D.a)
    (h5 : D.g ≤ (D.r : ℤ) * j) (h6 : i ≤ D.a) : D.agrB.val j i = D.agrJ.val j i :=
  (agr_rJ_OB hV hA hR hO hq h1 h2 h3 h4 h5 h6).symm

end ReadOverlap


set_option hygiene false in
/-- Rewrite the shifted and opposite axis coordinates in terms of `r j`. -/
scoped macro "agr_pin0" : tactic => `(tactic| (
  (try simp only [fX, fro, fro', agr_r_perJ hV, agr_mul_ix (agr_dvd hV).1] at ⊢);
  (try rw [fm])))

set_option hygiene false in
/-- Rewrite the axis coordinate of a point pinned by the bounds. -/
scoped macro "agr_pinX" : tactic => `(tactic| (
  first
    | rw [show (D.r : ℤ) * j = 0 by omega]
    | rw [show (D.r : ℤ) * j = 2 * D.a by omega]
    | rw [show (D.r : ℤ) * j = D.g by omega]
    | rw [show (D.r : ℤ) * j = D.c + 2 * D.a by omega]
    | skip))

set_option hygiene false in
/-- Rewrite the row of a point pinned by the bounds. -/
scoped macro "agr_pinI" : tactic => `(tactic| (
  first
    | rw [show i = 0 by omega]
    | rw [show i = D.a by omega]
    | rw [show i = D.g by omega]
    | rw [show i = D.h by omega]
    | rw [show i = D.a + D.c by omega]
    | rw [show i = D.h - D.a by omega]
    | rw [show i = D.h - D.g by omega]
    | skip))

set_option hygiene false in
/-- Rewrite the axis coordinate and the row of a point pinned by the bounds. -/
scoped macro "agr_pin" : tactic => `(tactic| (agr_pin0; agr_pinX; agr_pinI))

set_option hygiene false in
/-- Close an identity of the numbers of the rectangle when `q = 0`. -/
scoped macro "agr_close0" : tactic => `(tactic| (
  first | ring1 | (
  obtain ⟨ha1, hz1, hr2⟩ := fq0 hqq;
  have hdet := hV.det;
  (try simp only [RectData.ell, RectData.d, RectData.c, RectData.h, RectData.t, fe] at hdet ⊢) <;>
  (try push_cast at hdet ⊢) <;>
  (try rw [agr_N0 hV (by omega)]) <;>
  rcases fg with ⟨-, hgv⟩ | ⟨-, hgv⟩ <;>
  (try simp only [hgv, ha1, hz1, hqq, hr2] at hdet ⊢) <;>
  first | ring1 | linear_combination hdet | linear_combination -hdet |
    linear_combination 2 * hdet | linear_combination -2 * hdet | (exfalso; omega) |
    fail "not an identity of the numbers")))

set_option hygiene false in
/-- Read both pieces on their sides and close the agreement (`q = 0`). -/
scoped macro "agr_run_z" : tactic => `(tactic| (
  all_goals first
    | ((try simp (disch := omega) only [
    agr_opp_val, if_pos, if_neg, true_and, and_true, mul_zero, mul_one, agr_adjP_eval hV,
    agr_adjJ_eval hV, agr_rB_bot hV hA, agr_rB_top hV hA, agr_rB_left hV hA,
    agr_rB_right hV hA, agr_rS_bot hV hA, agr_rS_left hV hA, agr_rS_right hV hA,
    agr_rS_top hV hA, agr_rJ_col0 hV hA, agr_rJ_col2a hV hA,
    agr_rS_refl hV hA]) <;>
      (try split_ifs) <;> agr_pin0 <;> first | agr_close0 | (agr_pinX <;> agr_close0) |
      (agr_pinX <;> agr_pinI <;> (try simp (disch := omega) only [
    agr_opp_val, if_pos, if_neg, true_and, and_true, mul_zero, mul_one, agr_adjP_eval hV,
    agr_adjJ_eval hV, agr_rB_bot hV hA, agr_rB_top hV hA, agr_rB_left hV hA,
    agr_rB_right hV hA, agr_rS_bot hV hA, agr_rS_left hV hA, agr_rS_right hV hA,
    agr_rS_top hV hA, agr_rJ_col0 hV hA, agr_rJ_col2a hV hA,
    agr_rS_refl hV hA]) <;>
      agr_close0))
    | (rcases fq0 hqq with ⟨ha1', hz1', hr2'⟩ <;>
      rcases (show j ≤ -1 ∨ j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with hj | rfl | rfl | hj <;>
      (try simp (disch := omega) only [
    agr_opp_val, if_pos, if_neg, true_and, and_true, mul_zero, mul_one, agr_adjP_eval hV,
    agr_adjJ_eval hV, agr_rB_bot hV hA, agr_rB_top hV hA, agr_rB_left hV hA,
    agr_rB_right hV hA, agr_rS_bot hV hA, agr_rS_left hV hA, agr_rS_right hV hA,
    agr_rS_top hV hA, agr_rJ_col0 hV hA, agr_rJ_col2a hV hA,
    agr_rS_refl hV hA]) <;>
      (try split_ifs) <;> agr_pin0 <;> first | agr_close0 | (agr_pinX <;> agr_close0) |
      (agr_pinX <;> agr_pinI <;> (try simp (disch := omega) only [
    agr_opp_val, if_pos, if_neg, true_and, and_true, mul_zero, mul_one, agr_adjP_eval hV,
    agr_adjJ_eval hV, agr_rB_bot hV hA, agr_rB_top hV hA, agr_rB_left hV hA,
    agr_rB_right hV hA, agr_rS_bot hV hA, agr_rS_left hV hA, agr_rS_right hV hA,
    agr_rS_top hV hA, agr_rJ_col0 hV hA, agr_rJ_col2a hV hA,
    agr_rS_refl hV hA]) <;>
      agr_close0))
    | fail "the two pieces are not compared"))

set_option hygiene false in
/-- Read both pieces on their sides and close the agreement (`q = 0`, with `F_*`). -/
scoped macro "agr_run_zF" : tactic => `(tactic| (
  all_goals first
    | ((try simp (disch := omega) only [
    agr_opp_val, if_pos, if_neg, true_and, and_true, mul_zero, mul_one, agr_adjP_eval hV,
    agr_adjJ_eval hV, agr_rB_bot hV hA, agr_rB_top hV hA, agr_rB_left hV hA,
    agr_rB_right hV hA, agr_rS_bot hV hA, agr_rS_left hV hA, agr_rS_right hV hA,
    agr_rS_top hV hA, agr_rJ_col0 hV hA, agr_rJ_col2a hV hA, agr_adjF_eval hV hg,
    agr_rF_left hV hA hg, agr_rF_bot hV hA hg, agr_rF_right hV hA hg, agr_rF_top hV hA hg,
    agr_rS_refl hV hA]) <;>
      (try split_ifs) <;> agr_pin0 <;> first | agr_close0 | (agr_pinX <;> agr_close0) |
      (agr_pinX <;> agr_pinI <;> (try simp (disch := omega) only [
    agr_opp_val, if_pos, if_neg, true_and, and_true, mul_zero, mul_one, agr_adjP_eval hV,
    agr_adjJ_eval hV, agr_rB_bot hV hA, agr_rB_top hV hA, agr_rB_left hV hA,
    agr_rB_right hV hA, agr_rS_bot hV hA, agr_rS_left hV hA, agr_rS_right hV hA,
    agr_rS_top hV hA, agr_rJ_col0 hV hA, agr_rJ_col2a hV hA, agr_adjF_eval hV hg,
    agr_rF_left hV hA hg, agr_rF_bot hV hA hg, agr_rF_right hV hA hg, agr_rF_top hV hA hg,
    agr_rS_refl hV hA]) <;>
      agr_close0))
    | (rcases fq0 hqq with ⟨ha1', hz1', hr2'⟩ <;>
      rcases (show j ≤ -1 ∨ j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with hj | rfl | rfl | hj <;>
      (try simp (disch := omega) only [
    agr_opp_val, if_pos, if_neg, true_and, and_true, mul_zero, mul_one, agr_adjP_eval hV,
    agr_adjJ_eval hV, agr_rB_bot hV hA, agr_rB_top hV hA, agr_rB_left hV hA,
    agr_rB_right hV hA, agr_rS_bot hV hA, agr_rS_left hV hA, agr_rS_right hV hA,
    agr_rS_top hV hA, agr_rJ_col0 hV hA, agr_rJ_col2a hV hA, agr_adjF_eval hV hg,
    agr_rF_left hV hA hg, agr_rF_bot hV hA hg, agr_rF_right hV hA hg, agr_rF_top hV hA hg,
    agr_rS_refl hV hA]) <;>
      (try split_ifs) <;> agr_pin0 <;> first | agr_close0 | (agr_pinX <;> agr_close0) |
      (agr_pinX <;> agr_pinI <;> (try simp (disch := omega) only [
    agr_opp_val, if_pos, if_neg, true_and, and_true, mul_zero, mul_one, agr_adjP_eval hV,
    agr_adjJ_eval hV, agr_rB_bot hV hA, agr_rB_top hV hA, agr_rB_left hV hA,
    agr_rB_right hV hA, agr_rS_bot hV hA, agr_rS_left hV hA, agr_rS_right hV hA,
    agr_rS_top hV hA, agr_rJ_col0 hV hA, agr_rJ_col2a hV hA, agr_adjF_eval hV hg,
    agr_rF_left hV hA hg, agr_rF_bot hV hA hg, agr_rF_right hV hA hg, agr_rF_top hV hA hg,
    agr_rS_refl hV hA]) <;>
      agr_close0))
    | fail "the two pieces are not compared"))

set_option hygiene false in
/-- Read both pieces on their sides and close the agreement (`q > 0`). -/
scoped macro "agr_run_p" : tactic => `(tactic| (
  all_goals first
    | ((try simp (disch := omega) only [
    agr_opp_val, if_pos, if_neg, true_and, and_true, mul_zero, mul_one, agr_adjP_eval hV,
    agr_adjJ_eval hV, agr_rB_bot hV hA, agr_rB_top hV hA, agr_rB_left hV hA,
    agr_rB_right hV hA, agr_rS_bot hV hA, agr_rS_left hV hA, agr_rS_right hV hA,
    agr_rS_top hV hA, agr_rJ_col0 hV hA, agr_rJ_col2a hV hA, agr_rJ_rowg hV hR hqq,
    agr_rJ_rowa hV hR hqq, agr_rJ_colg hV hR hqq, agr_rJ_OB hV hA hR hO hqq,
    agr_rS_refl hV hA]) <;>
      (try split_ifs) <;>
      (try simp (disch := omega) only [agr_rB_O hV hA hR hO hqq, agr_J_opp hV hS]) <;>
      agr_pin0 <;> first | agr_close | (agr_pinX <;> agr_close) |
        (agr_pinX <;> agr_pinI <;> agr_close))
    | fail "the two pieces are not compared"))

set_option hygiene false in
/-- Read both pieces on their sides and close the agreement (`q > 0`, with `F_*`). -/
scoped macro "agr_run_pF" : tactic => `(tactic| (
  all_goals first
    | ((try simp (disch := omega) only [
    agr_opp_val, if_pos, if_neg, true_and, and_true, mul_zero, mul_one, agr_adjP_eval hV,
    agr_adjJ_eval hV, agr_rB_bot hV hA, agr_rB_top hV hA, agr_rB_left hV hA,
    agr_rB_right hV hA, agr_rS_bot hV hA, agr_rS_left hV hA, agr_rS_right hV hA,
    agr_rS_top hV hA, agr_rJ_col0 hV hA, agr_rJ_col2a hV hA, agr_adjF_eval hV hg,
    agr_rF_left hV hA hg, agr_rF_bot hV hA hg, agr_rF_right hV hA hg, agr_rF_top hV hA hg,
    agr_rJ_rowg hV hR hqq, agr_rJ_rowa hV hR hqq, agr_rJ_colg hV hR hqq,
    agr_rJ_OB hV hA hR hO hqq, agr_rJ_OF hV hA hR hO hqq hg,
    agr_rS_refl hV hA]) <;>
      (try split_ifs) <;>
      (try simp (disch := omega) only [agr_rF_O hV hA hR hO hqq hg, agr_rB_O hV hA hR hO hqq,
        agr_J_opp hV hS]) <;>
      agr_pin0 <;> first | agr_close | (agr_pinX <;> agr_close) |
        (agr_pinX <;> agr_pinI <;> agr_close))
    | fail "the two pieces are not compared"))

end RectData

end

end FLatticePaper.Section9.SlopeGrid
