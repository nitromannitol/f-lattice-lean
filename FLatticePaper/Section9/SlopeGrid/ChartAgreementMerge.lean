import FLatticePaper.Section9.SlopeGrid.ChartAgreementBase

/-! # Agreement of the pieces of the rectangle rule: the merged pieces and the comparison

The pieces `P_k` inside the bottom row and the pieces `J_k` inside the strip, the strip in three
parts, the readings used across the joins (the reversal of `R_{c,d}`, the opposite relation of
the strip, the overlap rectangle), and the tactics that reduce the agreement of two merged
pieces to finitely many period shifts. -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper

noncomputable section

namespace RectData

variable {D : RectData}

/-! ### Original pieces inside the merged pieces -/

theorem agr_std_iter (hP : D.StdPeriodic) (n : ℕ) (j i : ℤ) :
    stdGrid D.r D.a D.b (j + n * D.ix (2 * D.a)) i = stdGrid D.r D.a D.b j i + 2 * n * D.b * i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := hP (j + n * D.ix (2 * D.a)) i
    rw [show j + ((n + 1 : ℕ) : ℤ) * D.ix (2 * D.a) = j + n * D.ix (2 * D.a) + D.ix (2 * D.a) by
      push_cast; ring, this, ih]; push_cast; ring

theorem agr_r_pos (hV : D.Valid) : (0 : ℤ) < D.r := by rcases agr_r12 hV with h | h <;> omega

theorem agr_ix_uP (hV : D.Valid) (k : ℕ) : D.ix (D.uP k) = D.ix D.g + k * D.ix (2 * D.a) := by
  have hd := agr_dvd hV
  have h1 : (D.r : ℤ) ∣ D.uP k := by
    unfold uP; exact dvd_add hd.2.1 (by
      rw [show 2 * (k : ℤ) * D.a = k * (2 * D.a) by ring]; exact dvd_mul_of_dvd_right hd.1 _)
  have hr := agr_r_pos hV
  apply mul_left_cancel₀ hr.ne'
  rw [agr_mul_ix h1, mul_add, agr_mul_ix hd.2.1, mul_left_comm, agr_mul_ix hd.1]
  unfold uP; ring

theorem agr_sub_P (hV : D.Valid) (hP : D.StdPeriodic) {k : ℕ} (hk : k ≤ D.N) :
    agrSub (D.pieceP k) D.agrB := by
  have ha := agr_a_pos hV
  have hka : (0 : ℤ) ≤ k * D.a := by positivity
  have hkN : (k : ℤ) * D.a ≤ D.N * D.a :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) ha.le
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hp
    refine ⟨?_, ?_, h3, h4⟩ <;> simp only [uP, RectData.c] at h1 h2 ⊢ <;> nlinarith
  · obtain ⟨h1, h2, h3, h4⟩ := hp
    simp only [pieceP, agrB]
    have e : p.1 - D.ix D.g = p.1 - D.ix (D.uP k) + k * D.ix (2 * D.a) := by
      rw [agr_ix_uP hV]; ring
    rw [e, agr_std_iter hP]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have : D.adjP p.1 p.2 = 0 := by
        unfold adjP bump
        split_ifs with h5 h6
        · exfalso
          rw [Prod.ext_iff] at h6
          have : (D.r : ℤ) * p.1 = D.g := by rw [h6.1, agr_mul_ix (agr_dvd hV).2.1]
          have hk1 : (1 : ℤ) * D.a ≤ k * D.a :=
            mul_le_mul_of_nonneg_right
              (by have := Nat.one_le_iff_ne_zero.mpr hk0; exact_mod_cast this) ha.le
          simp only [uP] at h1; linarith
        · rfl
        · rfl
      rw [this, if_neg hk0]; ring

theorem agr_sub_J (hV : D.Valid) {k : ℕ} (hk : k < D.t) : agrSub (D.pieceJ k) D.agrJ := by
  have ha := agr_a_pos hV
  have hka : (0 : ℤ) ≤ k * D.a := by positivity
  have hkt : ((k : ℤ) + 1) * D.a ≤ D.t * D.a :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) ha.le
  have hh : D.h = (D.t + 1) * D.a + D.g := rfl
  refine ⟨fun p hp => ?_, fun p _ => rfl⟩
  left
  refine ⟨by nlinarith, ?_⟩
  rcases hp with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · left; exact ⟨h1, h2, by nlinarith, by nlinarith⟩
  · right; exact ⟨h1, h2, by nlinarith, by nlinarith⟩

/-! ### The strip in three parts -/

/-- The left column of parts `[0, 2a - q] × [g, h - a]`. -/
def agrJ1 : Piece where
  region := {p | 2 * D.a + D.g ≤ D.h ∧ 0 ≤ (D.r : ℤ) * p.1 ∧ (D.r : ℤ) * p.1 ≤ 2 * D.a - D.q ∧
    D.g ≤ p.2 ∧ p.2 ≤ D.h - D.a}
  val := D.stripVal

/-- The right column of parts `[q, 2a] × [a, h - g]`. -/
def agrJ2 : Piece where
  region := {p | 2 * D.a + D.g ≤ D.h ∧ D.q ≤ (D.r : ℤ) * p.1 ∧ (D.r : ℤ) * p.1 ≤ 2 * D.a ∧
    D.a ≤ p.2 ∧ p.2 ≤ D.h - D.g}
  val := D.stripVal

/-- The overlap rectangle, as a part of the strip when `q > 0`. -/
def agrJO : Piece where
  region := {p | 0 < D.q ∧ D.q ≤ (D.r : ℤ) * p.1 ∧ (D.r : ℤ) * p.1 ≤ 2 * D.a - D.q ∧
    min D.g D.a ≤ p.2 ∧ p.2 ≤ max D.g D.a}
  val := D.stripVal

theorem agr_mem_J1 (j i : ℤ) : (j, i) ∈ D.agrJ1.region ↔ 2 * D.a + D.g ≤ D.h ∧
    0 ≤ (D.r : ℤ) * j ∧ (D.r : ℤ) * j ≤ 2 * D.a - D.q ∧ D.g ≤ i ∧ i ≤ D.h - D.a := Iff.rfl

theorem agr_mem_J2 (j i : ℤ) : (j, i) ∈ D.agrJ2.region ↔ 2 * D.a + D.g ≤ D.h ∧
    D.q ≤ (D.r : ℤ) * j ∧ (D.r : ℤ) * j ≤ 2 * D.a ∧ D.a ≤ i ∧ i ≤ D.h - D.g := Iff.rfl

theorem agr_mem_JO (j i : ℤ) : (j, i) ∈ D.agrJO.region ↔ 0 < D.q ∧
    D.q ≤ (D.r : ℤ) * j ∧ (D.r : ℤ) * j ≤ 2 * D.a - D.q ∧ min D.g D.a ≤ i ∧
      i ≤ max D.g D.a := Iff.rfl

theorem agr_J1_val : D.agrJ1.val = D.agrJ.val := rfl
theorem agr_J2_val : D.agrJ2.val = D.agrJ.val := rfl
theorem agr_JO_val : D.agrJO.val = D.agrJ.val := rfl

theorem agr_J_cases {p : ℤ × ℤ} (h : p ∈ D.agrJ.region) :
    p ∈ D.agrJ1.region ∨ p ∈ D.agrJ2.region ∨ p ∈ D.agrJO.region := by
  rcases h with ⟨h1, h2 | h2⟩ | h2
  · left; exact ⟨h1, h2⟩
  · right; left; exact ⟨h1, h2⟩
  · right; right; exact h2

theorem agr_union2 {P : Piece} (h1 : D.agrAgree P D.agrJ1) (h2 : D.agrAgree P D.agrJ2)
    (h3 : D.agrAgree P D.agrJO) : D.agrAgree P D.agrJ := by
  intro j i hp k l hq
  rcases agr_J_cases hq with h | h | h
  · exact h1 j i hp k l h
  · exact h2 j i hp k l h
  · exact h3 j i hp k l h

theorem agr_union1 {Q : Piece} (h1 : D.agrAgree D.agrJ1 Q) (h2 : D.agrAgree D.agrJ2 Q)
    (h3 : D.agrAgree D.agrJO Q) : D.agrAgree D.agrJ Q := by
  intro j i hp k l hq
  rcases agr_J_cases hp with h | h | h
  · exact h1 j i h k l hq
  · exact h2 j i h k l hq
  · exact h3 j i h k l hq


/-! ### Further readings used by the joins -/

theorem agr_Na (hV : D.Valid) : (D.N : ℤ) * D.a = 0 ∨ D.a ≤ (D.N : ℤ) * D.a := by
  have ha := agr_a_pos hV
  rcases Nat.eq_zero_or_pos D.N with h | h
  · left; simp [h]
  · right; have : (1 : ℤ) ≤ D.N := by exact_mod_cast h
    nlinarith

theorem agr_N0 (hV : D.Valid) (h : (D.N : ℤ) * D.a = 0) : (D.N : ℤ) = 0 := by
  rcases mul_eq_zero.mp h with h | h
  · exact h
  · exact absurd h (agr_a_pos hV).ne'

/-- The reversal of `R_{c,d}` through the corner `(c, c)`. -/
theorem agr_std_reflect (hV : D.Valid) (hA : D.ProfilesAdmissible) (m n : ℤ) :
    stdGrid D.r D.c D.d (D.ix D.c - m) (D.c - n) =
      stdGrid D.r D.c D.d m n - D.d * n - D.d * (D.r * m) + D.d * D.c := by
  have hc : (D.c : ℚ) ≠ 0 := by have := agr_c_pos hV; positivity
  have hmc : (D.r : ℚ) * ((D.ix D.c : ℤ) : ℚ) = D.c := by
    exact_mod_cast agr_mul_ix (D := D) (agr_dvd hV).2.2.2.1
  have h : stdGrid D.r D.c D.d (D.ix D.c - m) (D.c - n) =
      stdGrid D.r D.c D.d m n + (-D.d) * n + (-D.d * D.r) * m - (-D.d * D.c) := by
    refine gridFun_reflect hA.2.2.2.1 (agr_vdvd hV _ (by
      intro h; obtain ⟨m, hm⟩ := agr_d_even hV h; exact ⟨-m, by rw [hm]; ring⟩))
      ⟨-D.d, by ring⟩ (fun j i => ?_) m n
    simp only [stdProfile, xyProfile_eval]; push_cast
    rw [show (D.r : ℚ) * ((D.ix D.c : ℚ) - j) = D.c - D.r * j by rw [mul_sub, hmc]]
    field_simp; ring
  rw [h]; ring

theorem agr_J_opp (hV : D.Valid) (hS : D.StarOpp) (j i : ℤ) :
    D.agrJ.val (D.ix (2 * D.a) - j) (D.h - i) =
      D.agrJ.val j i - D.ell * ((D.r : ℤ) * j) - 2 * D.b * i + 2 * D.a * D.ell + 1 := by
  simp only [agrJ, stripVal]
  rw [hS j i]
  have : D.adjJ (D.ix (2 * D.a) - j) (D.h - i) = D.adjJ j i := by
    unfold adjJ
    split_ifs with hc
    · obtain ⟨-, -, -, -, -, hq0, -⟩ := agr_facts hV
      obtain ⟨ha, -, hr⟩ := hq0 hc.1
      have h1 : D.ix (2 * D.a) = 1 := by
        rw [agr_ix_eq hV (agr_dvd hV).1, ha, hr]
      have h2 : D.ix 2 = 1 := by
        rw [agr_ix_eq hV (agr_dvd hV).2.2.2.2.2, hr]; norm_num
      simp only [bump, Prod.mk.injEq, h1, h2]
      split_ifs <;> omega
    · rfl
  rw [this]; ring

section OverlapPieces

variable (hV : D.Valid) (hA : D.ProfilesAdmissible) (hR : D.StripRows)
  (hO : D.OverlapAffine) (hq : 0 < D.q)
include hV hA hR hO hq

/-- On the overlap rectangle the strip reads `F_*` wherever `F_*` is defined. -/
theorem agr_OF (hg : D.g ≠ 0) {j i : ℤ} (hp : (j, i) ∈ D.overlapRect)
    (hF : (j, i) ∈ D.pieceF.region) : D.agrJ.val j i = D.pieceF.val j i := by
  cases ho : D.one
  · obtain ⟨h1, h2, h3, ha, hgc, -⟩ := agr_facts hV
    have hgq : D.g = D.q := by rcases hgc with ⟨h, -⟩ | ⟨-, h⟩ <;> simp_all
    have hp' := (agr_mem_O j i).mp hp
    have hF' := (agr_mem_F j i).mp hF
    have hi : i = D.g := by omega
    rw [hi, agr_F_top hV hA hg (Or.inl hq), agr_J_rowg hV hR hq (by omega) (by omega),
      if_neg (by omega)]; ring
  · exact (agr_overlap hV hA hR hO hq hp).1 ho

/-- On the overlap rectangle the strip reads the bottom row wherever it is defined. -/
theorem agr_OB {j i : ℤ} (hp : (j, i) ∈ D.overlapRect)
    (hB : (j, i) ∈ D.agrB.region) : D.agrJ.val j i = D.agrB.val j i := by
  cases ho : D.one
  · exact (agr_overlap hV hA hR hO hq hp).2 ho
  · obtain ⟨h1, h2, h3, ha, hgc, -⟩ := agr_facts hV
    have hgq : D.g = D.a + D.z := by rcases hgc with ⟨-, h⟩ | ⟨h, -⟩ <;> simp_all
    have hp' := (agr_mem_O j i).mp hp
    have hB' := (agr_mem_B j i).mp hB
    have hi : i = D.a := by omega
    rw [hi, agr_B_top hV hA (Or.inl hq), agr_J_rowa hV hR hq (by omega) (by omega),
      if_pos (by omega)]

end OverlapPieces

/-! ### Preparation of the pair classes -/

theorem agr_rj (hV : D.Valid) (j : ℤ) :
    ((D.r : ℤ) = 1 ∧ (D.r : ℤ) * j = j) ∨ ((D.r : ℤ) = 2 ∧ (D.r : ℤ) * j = 2 * j) := by
  rcases agr_r12 hV with h | h <;> simp [h]

theorem agr_mper (hV : D.Valid) :
    (D.eps = 0 ∧ D.agrMper = 2 ∧ D.h = 2 * ((D.N : ℤ) * D.a) + D.a + D.g) ∨
      (D.eps = 1 ∧ D.agrMper = 1 ∧ D.h = 2 * ((D.N : ℤ) * D.a) + 2 * D.a + D.g) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, he, -⟩ := agr_facts hV
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨h1, by simp [agrMper, h1], h2⟩
  · right; exact ⟨h1, by simp [agrMper, h1], h2⟩

theorem agr_bound_k (hV : D.Valid) {k : ℤ} (h1 : -(2 * D.a + 2 * D.c) ≤ k * (D.agrMper * D.h))
    (h2 : k * (D.agrMper * D.h) ≤ 2 * D.a + 2 * D.c) : k = -1 ∨ k = 0 ∨ k = 1 := by
  obtain ⟨-, -, -, ha, -, -, -, -, -, hc, -, -⟩ := agr_facts hV
  have hcp := agr_c_pos hV
  have hM : 2 * D.a + 2 * D.c < 2 * (D.agrMper * D.h) := by
    rcases agr_mper hV with ⟨-, hm, hh⟩ | ⟨-, hm, hh⟩ <;> rw [hm] <;> omega
  have hM0 : 0 < D.agrMper * D.h := by omega
  rcases lt_trichotomy k 0 with h | h | h
  · left; by_contra hk
    have : k ≤ -2 := by omega
    nlinarith
  · right; left; exact h
  · right; right; by_contra hk
    have : 2 ≤ k := by omega
    nlinarith

theorem agr_bound_l (hV : D.Valid) {l : ℤ} (h1 : -D.h ≤ l * D.h) (h2 : l * D.h ≤ D.h) :
    l = -1 ∨ l = 0 ∨ l = 1 := by
  have hh := agr_h_pos hV
  rcases lt_trichotomy l 0 with h | h | h
  · left; by_contra hk
    have : l ≤ -2 := by omega
    nlinarith
  · right; left; exact h
  · right; right; by_contra hk
    have : 2 ≤ l := by omega
    nlinarith

theorem agr_rX (hV : D.Valid) (j k : ℤ) :
    (D.r : ℤ) * (j + k * D.perJ) = D.r * j + k * (D.agrMper * D.h) := by
  rw [mul_add, mul_left_comm, agr_r_perJ hV]

theorem agr_opp_val (P : Piece) (j i : ℤ) : (D.oppPiece P).val j i =
    P.val (D.ix (2 * D.a) - j) (D.h - i) - D.ell * (2 * D.a - D.r * j) - 2 * D.b * (D.h - i) +
      2 * D.a * D.ell + 1 := rfl

theorem agr_mem_oF (hV : D.Valid) (j i : ℤ) : (j, i) ∈ (D.oppPiece D.pieceF).region ↔
    0 ≤ 2 * D.a - D.r * j ∧ 2 * D.a - D.r * j ≤ D.g ∧ 0 ≤ D.h - i ∧ D.h - i ≤ D.g := by
  rw [agr_mem_opp hV, agr_mem_F, agr_r_opp hV]

theorem agr_mem_oB (hV : D.Valid) (j i : ℤ) : (j, i) ∈ (D.oppPiece D.agrB).region ↔
    D.g ≤ 2 * D.a - D.r * j ∧ 2 * D.a - D.r * j ≤ D.c + 2 * D.a ∧ 0 ≤ D.h - i ∧
      D.h - i ≤ D.a := by
  rw [agr_mem_opp hV, agr_mem_B, agr_r_opp hV]

theorem agr_mem_oS (hV : D.Valid) (j i : ℤ) : (j, i) ∈ (D.oppPiece D.pieceS).region ↔
    2 * D.a ≤ 2 * D.a - D.r * j ∧ 2 * D.a - D.r * j ≤ 2 * D.a + D.c ∧ D.a ≤ D.h - i ∧
      D.h - i ≤ D.a + D.c := by
  rw [agr_mem_opp hV, agr_mem_S, agr_r_opp hV]

set_option hygiene false in
/-- The common start of a pair class: integer form, facts, bounds on the shifts. -/
scoped macro "agr_pre_body" : tactic => `(tactic| (
  rw [agr_gv_iff hV]
  simp only [perI] at hq ⊢
  have hp0 := hp
  have hq0 := hq
  obtain ⟨fa, fz, fq, fapos, fg, fq0, fz0, fNa, fg0, fc, -, fr⟩ := agr_facts hV
  have fX := agr_rX hV j k
  have frj := agr_rj hV j
  have frj' := agr_rj hV (j + k * D.perJ)
  have fcp := agr_c_pos hV
  have fhp := agr_h_pos hV
  have fNa2 := agr_Na hV
  have fro := agr_r_opp hV (j + k * D.perJ)
  have fro' := agr_r_opp hV j
  simp only [agr_mem_F, agr_mem_B, agr_mem_S, agr_mem_J1, agr_mem_J2, agr_mem_JO,
    agr_mem_oF hV, agr_mem_oB hV, agr_mem_oS hV, fX] at hp hq
  try simp only [agr_J1_val, agr_J2_val, agr_JO_val]
  unfold agrIncr
  rcases agr_mper hV with ⟨fe, fm, fh⟩ | ⟨fe, fm, fh⟩ <;>
  rw [fm] at fX hq ⊢ <;>
  have fk := agr_bound_k hV (k := k) (by rw [fm]; omega) (by rw [fm]; omega) <;>
  have fl := agr_bound_l hV (l := l) (by omega) (by omega) <;>
  rcases fk with rfl | rfl | rfl <;> rcases fl with rfl | rfl | rfl <;>
  (try (exfalso; omega)) <;>
  (try simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul]
    at fX hq hq0 frj' fro ⊢) <;>
  (try ring1)))

set_option hygiene false in
/-- Introduce a pair of points of two pieces and reduce their agreement to the finitely many
period shifts allowed by the bounds of the pieces. -/
scoped macro "agr_pre" : tactic => `(tactic| (
  intro j i hp k l hq
  agr_pre_body))

set_option hygiene false in
/-- `agr_pre` for an agreement restricted by a condition on the horizontal shift. -/
scoped macro "agr_preC" : tactic => `(tactic| (
  intro j i hp k l hk hq
  try dsimp only at hk
  agr_pre_body))

set_option hygiene false in
/-- Close an identity of the numbers of the rectangle. -/
scoped macro "agr_close" : tactic => `(tactic| (
  first | ring1 | (
  (try simp only [RectData.ell, RectData.d, RectData.c, RectData.h, RectData.t, fe]) <;>
  (try push_cast) <;>
  (try rw [agr_N0 hV (by omega)]) <;>
  first | ring1 | linear_combination hV.det | linear_combination -hV.det |
    linear_combination 2 * hV.det | linear_combination -2 * hV.det |
    fail "not an identity of the numbers")))

end RectData
end
end FLatticePaper.Section9.SlopeGrid
