import FLatticePaper.Section9.SlopeGrid.ChartReadings
import FLatticePaper.Section9.SlopeGrid.ChartSlopeBase
import FLatticePaper.Section9.SlopeGrid.ChartNormalize

/-! # Support of the rectangle rule: local tools (the proof of Lemma 9.4)

Support at one point and its transfer along allowed affine changes, translations and
reversals; the periodic deficit of a candidate; the opposite of a candidate; membership in the
pieces. Helper names carry the suffix `_spt`. -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper

noncomputable section


/-- Support of `U` at the point `(j, i)`. -/
def SuppAt_spt (a b : ℕ) (U : ℤ → ℤ → ℤ) (j i : ℤ) : Prop :=
  (∃ k : ℤ, U j i - U (j - 1) i ≤ (a : ℤ) * k ∧ (a : ℤ) * k ≤ U (j + 1) i - U j i) ∨
    (∃ k : ℤ, U j i - U j (i - 1) ≤ (b : ℤ) * k ∧ (b : ℤ) * k ≤ U j (i + 1) - U j i)

theorem suppAt_of_five_spt {a b : ℕ} {U W : ℤ → ℤ → ℤ} {j i j0 i0 A B K : ℤ}
    (hA : (a : ℤ) ∣ A) (hB : (b : ℤ) ∣ B)
    (h1 : U (j - 1) i = W (j0 - 1) i0 + K - A) (h0 : U j i = W j0 i0 + K)
    (h2 : U (j + 1) i = W (j0 + 1) i0 + K + A)
    (h3 : U j (i - 1) = W j0 (i0 - 1) + K - B) (h4 : U j (i + 1) = W j0 (i0 + 1) + K + B)
    (hW : SuppAt_spt a b W j0 i0) : SuppAt_spt a b U j i := by
  obtain ⟨A', rfl⟩ := hA
  obtain ⟨B', rfl⟩ := hB
  rcases hW with ⟨k, hk1, hk2⟩ | ⟨k, hk1, hk2⟩
  · left; refine ⟨k + A', ?_, ?_⟩ <;> rw [mul_add] <;> linarith
  · right; refine ⟨k + B', ?_, ?_⟩ <;> rw [mul_add] <;> linarith

theorem suppAt_of_five_rev_spt {a b : ℕ} {U W : ℤ → ℤ → ℤ} {j i j0 i0 A B K : ℤ}
    (hA : (a : ℤ) ∣ A) (hB : (b : ℤ) ∣ B)
    (h1 : U (j - 1) i = W (j0 + 1) i0 + K - A) (h0 : U j i = W j0 i0 + K)
    (h2 : U (j + 1) i = W (j0 - 1) i0 + K + A)
    (h3 : U j (i - 1) = W j0 (i0 + 1) + K - B) (h4 : U j (i + 1) = W j0 (i0 - 1) + K + B)
    (hW : SuppAt_spt a b W j0 i0) : SuppAt_spt a b U j i := by
  obtain ⟨A', rfl⟩ := hA
  obtain ⟨B', rfl⟩ := hB
  rcases hW with ⟨k, hk1, hk2⟩ | ⟨k, hk1, hk2⟩
  · left; refine ⟨A' - k, ?_, ?_⟩ <;> rw [mul_sub] <;> linarith
  · right; refine ⟨B' - k, ?_, ?_⟩ <;> rw [mul_sub] <;> linarith

/-- A translated grid with an allowed affine addition keeps support. -/
theorem suppAt_shift_spt {a b : ℕ} {U W : ℤ → ℤ → ℤ} {m n A B K : ℤ}
    (hA : (a : ℤ) ∣ A) (hB : (b : ℤ) ∣ B) (hU : ∀ j i, U j i = W (j - m)
        (i - n) + A * j + B * i + K)
    (hW : ∀ j i, SuppAt_spt a b W j i) (j i : ℤ) : SuppAt_spt a b U j i := by
  refine suppAt_of_five_spt (j0 := j - m) (i0 := i - n)
      (K := A * j + B * i + K) hA hB ?_ ?_ ?_ ?_ ?_
    (hW _ _)
  · rw [hU]; ring_nf
  · rw [hU]; ring
  · rw [hU]; ring_nf
  · rw [hU]; ring_nf
  · rw [hU]; ring_nf

/-- Five agreeing values carry support. -/
theorem suppAt_of_agree_spt {a b : ℕ} {U W : ℤ → ℤ → ℤ} {j i : ℤ}
    (h1 : U (j - 1) i = W (j - 1) i) (h0 : U j i = W j i) (h2 : U (j + 1) i = W (j + 1) i)
    (h3 : U j (i - 1) = W j (i - 1)) (h4 : U j (i + 1) = W j (i + 1)) (hW : SuppAt_spt a b W j i) :
    SuppAt_spt a b U j i :=
  suppAt_of_five_spt (A := 0) (B := 0) (K := 0) (dvd_zero _) (dvd_zero _) (by rw [h1]; ring)
    (by rw [h0]; ring) (by rw [h2]; ring) (by rw [h3]; ring) (by rw [h4]; ring) hW

/-- A horizontal bracket. -/
theorem suppAt_h_spt {a b : ℕ} {U : ℤ → ℤ → ℤ} {j i k : ℤ}
    (h1 : U j i - U (j - 1) i ≤ (a : ℤ) * k) (h2 : (a : ℤ) * k ≤ U (j + 1) i - U j i) :
    SuppAt_spt a b U j i := Or.inl ⟨k, h1, h2⟩

/-- A vertical bracket. -/
theorem suppAt_v_spt {a b : ℕ} {U : ℤ → ℤ → ℤ} {j i k : ℤ}
    (h1 : U j i - U j (i - 1) ≤ (b : ℤ) * k) (h2 : (b : ℤ) * k ≤ U j (i + 1) - U j i) :
    SuppAt_spt a b U j i := Or.inr ⟨k, h1, h2⟩

/-- Grids of admissible profiles have support everywhere. -/
theorem suppAt_chartGrid_spt {r : ℕ} {L : Profile} (h : Admissible r (vUnit r) L) (j i : ℤ) :
    SuppAt_spt r (vUnit r) (chartGrid r L) j i :=
  (gridFun_spec h).1.2 j i

/-- The deficit is invariant under the periods. -/
theorem dfc_periodic_spt {L : Profile} {V : ℤ → ℤ → ℤ} {P Q : ℤ}
    (hP : ∀ j i, (V (j + P) i : ℚ) - L.eval (j + P) i = V j i - L.eval j i)
    (hQ : ∀ j i, (V j (i + Q) : ℚ) - L.eval j (i + Q) = V j i - L.eval j i) (k l j i : ℤ) :
    (V (j + k * P) (i + l * Q) : ℚ) - L.eval (j + k * P) (i + l * Q) = V j i - L.eval j i := by
  have h1 : ∀ k : ℤ, ∀ j i, (V (j + k * P) i : ℚ) - L.eval (j + k * P) i = V j i - L.eval j i := by
    intro k
    refine Int.induction_on k ?_ ?_ ?_
    · intro j i; simp
    · intro n ih j i
      rw [← ih j i, show j + ((n : ℤ) + 1) * P = j + n * P + P by ring, hP]
    · intro n ih j i
      rw [← ih j i, show j + -(n : ℤ) * P = j + (-(n : ℤ) - 1) * P + P by ring, hP]
  have h2 : ∀ l : ℤ, ∀ j i, (V j (i + l * Q) : ℚ) - L.eval j (i + l * Q) = V j i - L.eval j i := by
    intro l
    refine Int.induction_on l ?_ ?_ ?_
    · intro j i; simp
    · intro n ih j i
      rw [← ih j i, show i + ((n : ℤ) + 1) * Q = i + n * Q + Q by ring, hQ]
    · intro n ih j i
      rw [← ih j i, show i + -(n : ℤ) * Q = i + (-(n : ℤ) - 1) * Q + Q by ring, hQ]
  rw [h2, h1]

/-- Support at a point follows from support at a translate by periods, when the slopes of the
profile change by allowed amounts along the periods. -/
theorem suppAt_of_periodL_spt {a b : ℕ} {L : Profile} {V : ℤ → ℤ → ℤ} {P Q A B : ℤ}
    (hA : (a : ℤ) ∣ A) (hB : (b : ℤ) ∣ B) (hAq : L.lam * Q = A) (hBq : L.lam * P = B)
    (hP : ∀ j i, (V (j + P) i : ℚ) - L.eval (j + P) i = V j i - L.eval j i)
    (hQ : ∀ j i, (V j (i + Q) : ℚ) - L.eval j (i + Q) = V j i - L.eval j i) (k l j i : ℤ)
    (hs : SuppAt_spt a b V (j + k * P) (i + l * Q)) : SuppAt_spt a b V j i := by
  have key : ∀ dj di : ℤ, V (j + dj) (i + di) = V (j + k * P + dj) (i + l * Q + di) +
      (V j i - V (j + k * P) (i + l * Q)) - A * l * dj - B * k * di := by
    intro dj di
    have e1 := dfc_periodic_spt hP hQ k l (j + dj) (i + di)
    have e0 := dfc_periodic_spt hP hQ k l j i
    rw [show j + dj + k * P = j + k * P + dj by ring,
      show i + di + l * Q = i + l * Q + di by ring] at e1
    have : ((V (j + dj) (i + di) : ℤ) : ℚ) = V (j + k * P + dj) (i + l * Q + di) +
        (V j i - V (j + k * P) (i + l * Q)) - A * l * dj - B * k * di := by
      simp only [Profile.eval] at e1 e0
      rw [← hAq, ← hBq]
      push_cast at e1 e0 ⊢
      linear_combination e0 - e1
    exact_mod_cast this
  refine suppAt_of_five_spt (j0 := j + k * P) (i0 := i + l * Q) (A := -(A * l)) (B := -(B * k))
    (K := V j i - V (j + k * P) (i + l * Q)) (dvd_neg.2 (Dvd.dvd.mul_right hA _))
    (dvd_neg.2 (Dvd.dvd.mul_right hB _)) ?_ ?_ ?_ ?_ ?_ hs
  · have := key (-1) 0; simp only [add_zero] at this; rw [sub_eq_add_neg j 1, this]; ring_nf
  · have := key 0 0; simp only [add_zero] at this; rw [this]; ring
  · have := key 1 0; simp only [add_zero] at this; rw [this]; ring_nf
  · have := key 0 (-1); simp only [add_zero] at this; rw [sub_eq_add_neg i 1, this]; ring_nf
  · have := key 0 1; simp only [add_zero] at this; rw [this]; ring_nf

namespace RectData

variable {D : RectData}

/-! ### Periods -/

theorem Valid.r_dvd_h_of_eps_spt (hD : D.Valid) (he : D.eps = 1) : (D.r : ℤ) ∣ D.h := by
  rcases hD.r_cases with hr | hr
  · rw [hr]; simp
  · obtain ⟨g', hg'⟩ := hD.r_dvd_g
    rw [hr] at hg' ⊢
    refine ⟨((D.N : ℤ) + 1) * D.a + g', ?_⟩
    unfold h t; rw [he]; push_cast; rw [hg']; ring

theorem Valid.r_mul_perJ_spt (hD : D.Valid) :
    (D.r : ℤ) * D.perJ = (if D.eps = 0 then 2 else 1) * D.h := by
  unfold perJ
  by_cases he : D.eps = 0
  · simp only [he, if_true]
    exact hD.r_mul_ix (by rcases hD.r_cases with hr | hr <;> rw [hr] <;> simp)
  · have he1 : D.eps = 1 := by have := hD.eps_le; omega
    simp only [he, if_false, one_mul]
    exact hD.r_mul_ix (hD.r_dvd_h_of_eps_spt he1)

theorem Valid.s_dvd_perB_spt (hD : D.Valid) :
    ((vUnit D.r : ℕ) : ℤ) ∣ (if D.eps = 0 then 2 else 1) * D.ell := by
  by_cases he : D.eps = 0
  · simp only [he, if_true]; exact Dvd.dvd.mul_right (vUnit_dvd_two hD.r_cases) _
  · have he1 : D.eps = 1 := by have := hD.eps_le; omega
    simp only [he, if_false, one_mul]
    rcases hD.r_cases with hr | hr
    · obtain ⟨f', hf'⟩ := (hD.chart_one hr).2.1
      rw [hr]
      refine ⟨((D.N : ℤ) + 1) * D.b + f', ?_⟩
      simp only [vUnit]; unfold ell t; rw [he1]; push_cast; rw [hf']; ring
    · rw [hr]; simp [vUnit]

theorem lam_child_spt : D.childProfile.lam = (D.r : ℚ) * ((D.ell : ℚ) / D.h) := rfl

/-- The deficit of a candidate is periodic. -/
theorem hasInc_h_spt {V : ℤ → ℤ → ℤ} (hV : D.HasIncrements V) (j i : ℤ) :
    (V (j + D.perJ) i : ℚ) - D.childProfile.eval (j + D.perJ) i =
      V j i - D.childProfile.eval j i := by
  have := (hV j i).1; linarith

theorem hasInc_v_spt {V : ℤ → ℤ → ℤ} (hV : D.HasIncrements V) (j i : ℤ) :
    (V j (i + D.perI) : ℚ) - D.childProfile.eval j (i + D.perI) =
      V j i - D.childProfile.eval j i := by
  have := (hV j i).2; linarith

/-- Support of a candidate at a point follows from support at a translate by periods. -/
theorem Valid.suppAt_of_period_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.HasIncrements V)
    (k l j i : ℤ) (hs : SuppAt_spt D.r D.s V (j + k * D.perJ) (i + l * D.perI)) :
    SuppAt_spt D.r D.s V j i := by
  have hh : (D.h : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hD.h_pos)
  have hP := hD.r_mul_perJ_spt
  have hPq : (D.r : ℚ) * D.perJ = (if D.eps = 0 then 2 else 1) * D.h := by
    have : ((D.r : ℤ) * D.perJ : ℤ) = (if D.eps = 0 then 2 else 1) * D.h := hP
    have h2 : (((if D.eps = 0 then 2 else 1 : ℤ)) : ℚ) = if D.eps = 0 then 2 else 1 := by
      split <;> simp
    rw [← h2]; exact_mod_cast this
  refine suppAt_of_periodL_spt (A := D.r * D.ell) (B := (if D.eps = 0 then 2 else 1) * D.ell)
    (dvd_mul_right _ _) hD.s_dvd_perB_spt ?_ ?_ (hasInc_h_spt hV) (hasInc_v_spt hV) k l j i hs
  · rw [lam_child_spt]; unfold perI; push_cast; field_simp
  · rw [lam_child_spt]
    have h2 : (((if D.eps = 0 then 2 else 1 : ℤ)) : ℚ) = if D.eps = 0 then 2 else 1 := by
      split <;> simp
    push_cast
    calc (D.r : ℚ) * (D.ell / D.h) * D.perJ = D.ell / D.h * ((D.r : ℚ) * D.perJ) := by ring
      _ = _ := by rw [hPq]; field_simp

/-! ### Opposites of candidates -/

variable (D) in
/-- The opposite of a function by `U(2a - x, h - y) - ℓ x - 2 b y + 2 a ℓ + 1` read backwards:
the value at `(x, y)` is `U(2a - x, h - y) - ℓ (2a - x) - 2 b (h - y) + 2 a ℓ + 1`. -/
def oppFun_spt (V : ℤ → ℤ → ℤ) (j i : ℤ) : ℤ :=
  V (D.ix (2 * D.a) - j) (D.h - i) - D.ell * (2 * D.a - (D.r : ℤ) * j) - 2 * D.b * (D.h - i) +
    2 * D.a * D.ell + 1

theorem Valid.oppFun_oppFun_spt (hD : D.Valid) (V : ℤ → ℤ → ℤ) (j i : ℤ) :
    D.oppFun_spt (D.oppFun_spt V) j i = V j i := by
  have hrm := hD.r_mul_ix_two_a
  have hdet := hD.det_h
  simp only [oppFun_spt, sub_sub_cancel]
  linear_combination D.ell * hrm - 2 * hdet

theorem Valid.suppAt_oppFun_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} {j i : ℤ}
    (hs : SuppAt_spt D.r D.s V j i) : SuppAt_spt D.r D.s (D.oppFun_spt V) (D.ix (2 * D.a) - j)
        (D.h - i) := by
  refine suppAt_of_five_rev_spt (A := D.ell * D.r) (B := 2 * D.b)
    (K := - D.ell * (2 * D.a - (D.r : ℤ) * (D.ix
        (2 * D.a) - j)) - 2 * D.b * i + 2 * D.a * D.ell + 1)
    (dvd_mul_left _ _) hD.s_dvd_two_b ?_ ?_ ?_ ?_ ?_ hs <;> simp only [oppFun_spt]
  · rw [show D.ix (2 * D.a) - (D.ix (2 * D.a) - j - 1) = j + 1 by ring, sub_sub_cancel]; ring
  · rw [sub_sub_cancel, sub_sub_cancel]; ring
  · rw [show D.ix (2 * D.a) - (D.ix (2 * D.a) - j + 1) = j - 1 by ring, sub_sub_cancel]; ring
  · rw [sub_sub_cancel, show D.h - (D.h - i - 1) = i + 1 by ring]; ring
  · rw [sub_sub_cancel, show D.h - (D.h - i + 1) = i - 1 by ring]; ring

/-- Support of `V` at a point follows from support of its opposite at the opposite point. -/
theorem Valid.suppAt_of_opp_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} {j i : ℤ}
    (hs : SuppAt_spt D.r D.s (D.oppFun_spt V) (D.ix (2 * D.a) - j)
        (D.h - i)) : SuppAt_spt D.r D.s V j i := by
  have := hD.suppAt_oppFun_spt hs
  rw [sub_sub_cancel, sub_sub_cancel] at this
  have he : D.oppFun_spt
      (D.oppFun_spt V) = V := funext fun j => funext fun i => hD.oppFun_oppFun_spt V j i
  rwa [he] at this

theorem Valid.child_opp_eval_spt (hD : D.Valid) (j i : ℤ) :
    D.childProfile.eval (D.ix (2 * D.a) - j) (D.h - i) = D.childProfile.eval j i -
      D.ell * ((D.r : ℚ) * j) - 2 * D.b * i + 2 * D.a * D.ell + 1 := by
  have hh : (D.h : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hD.h_pos)
  have hrm : (D.r : ℚ) * D.ix (2 * D.a) = 2 * D.a := by exact_mod_cast hD.r_mul_ix_two_a
  have hdet : (D.b : ℚ) * D.h - D.a * D.ell = 1 := by exact_mod_cast hD.det_h
  simp only [childProfile, xyProfile_eval]
  push_cast
  have hx : (D.r : ℚ) * ((D.ix (2 * D.a) : ℚ) - j) = 2 * D.a - D.r * j := by rw [mul_sub, hrm]
  rw [hx]
  field_simp
  linear_combination (2 * (i : ℚ)) * hdet

/-! ### Membership in the pieces -/

theorem mem_pieces_lower_spt {P : Piece} (h : P ∈ D.lowerPieces) : P ∈ D.pieces :=
  List.mem_append_left _ (List.mem_append_left _ h)

theorem mem_pieces_opp_spt {P : Piece} (h : P ∈ D.lowerPieces) : D.oppPiece P ∈ D.pieces :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h))

theorem mem_pieces_J_spt {k : ℕ} (hk : k < D.t) : D.pieceJ k ∈ D.pieces :=
  List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 hk))

theorem mem_pieces_cases_spt {P : Piece} (h : P ∈ D.pieces) :
    P ∈ D.lowerPieces ∨ (∃ L ∈ D.lowerPieces, P = D.oppPiece L) ∨ ∃ k < D.t, P = D.pieceJ k := by
  simp only [pieces, stripPieces, List.mem_append, List.mem_map, List.mem_range] at h
  rcases h with (h | ⟨L, hL, rfl⟩) | ⟨k, hk, rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨L, hL, rfl⟩)
  · exact Or.inr (Or.inr ⟨k, hk, rfl⟩)

theorem pieceF_mem_spt (hg : D.g ≠ 0) : D.pieceF ∈ D.lowerPieces := by
  simp [lowerPieces, hg]

theorem pieceP_mem_spt {k : ℕ} (hk : k ≤ D.N) : D.pieceP k ∈ D.lowerPieces := by
  simp only [lowerPieces, List.mem_append, List.mem_map, List.mem_range]
  left; right; exact ⟨k, by omega, rfl⟩

theorem pieceS_mem_spt : D.pieceS ∈ D.lowerPieces := by simp [lowerPieces]

/-- The opposite of the part `J_k` is `J_{t-1-k}`. -/
theorem Valid.oppPt_mem_regionJ_spt (hD : D.Valid) {k : ℕ} (hk : k < D.t) {p : ℤ × ℤ}
    (hp : p ∈ D.regionJ k) : D.oppPt p ∈ D.regionJ (D.t - 1 - k) := by
  have hrm := hD.r_mul_ix_two_a
  have hK : ((D.t - 1 - k : ℕ) : ℤ) * D.a = (D.t : ℤ) * D.a - D.a - (k : ℤ) * D.a := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hh : D.h = (D.t : ℤ) * D.a + D.a + D.g := by unfold h; ring
  have hx : (D.r : ℤ) * (D.oppPt p).1 = 2 * D.a - D.r * p.1 := by
    simp only [oppPt]; rw [mul_sub, hrm]
  simp only [regionJ, xyBox, Set.mem_union, Set.mem_setOf_eq] at hp ⊢
  rw [hx]
  simp only [oppPt]
  rw [hK, hh]
  rcases hp with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · right; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · left; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem Valid.a_eq_one_of_q_spt (hD : D.Valid) (hq : D.q = 0) : D.a = 1 ∧ D.r = 2 := by
  have := hD.q_zero hq
  unfold a; omega

theorem Valid.adjJ_opp_spt (hD : D.Valid) (j i : ℤ) :
    D.adjJ (D.ix (2 * D.a) - j) (D.h - i) = D.adjJ j i := by
  unfold adjJ
  split_ifs with hc
  · obtain ⟨ha, hr⟩ := hD.a_eq_one_of_q_spt hc.1
    have h1 : D.ix (2 * D.a) = 1 := by unfold ix; rw [ha, hr]; rfl
    have h2 : D.ix 2 = 1 := by unfold ix; rw [hr]; rfl
    rw [h1, h2]
    unfold bump
    simp only [Prod.mk.injEq]
    have hh := hD.h_pos
    split_ifs <;> omega
  · rfl

theorem Valid.stripVal_opp_spt (hD : D.Valid) (j i : ℤ) :
    D.stripVal (D.ix (2 * D.a) - j) (D.h - i) - D.ell * (2 * D.a - (D.r : ℤ) * j) -
      2 * D.b * (D.h - i) + 2 * D.a * D.ell + 1 = D.stripVal j i := by
  have hdet := hD.det_h
  simp only [stripVal]
  rw [hD.adjJ_opp_spt, hD.starOpp j i]
  linear_combination (-2) * hdet

/-- The opposite of a candidate is a candidate. -/
theorem Valid.candidate_oppFun_spt (hD : D.Valid) {V : ℤ → ℤ → ℤ} (hV : D.Candidate V) :
    D.Candidate (D.oppFun_spt V) := by
  have hrm := hD.r_mul_ix_two_a
  have hdet := hD.det_h
  refine ⟨?_, ?_⟩
  · intro P hP p hp
    rcases mem_pieces_cases_spt hP with hL | ⟨L, hL, rfl⟩ | ⟨k, hk, rfl⟩
    · have hm : D.oppPt p ∈ (D.oppPiece P).region := by
        show D.oppPt (D.oppPt p) ∈ P.region
        simpa [oppPt] using hp
      have := hV.1 _ (mem_pieces_opp_spt hL) _ hm
      simp only [oppFun_spt]
      simp only [oppPt] at this
      rw [this]
      simp only [oppPiece, sub_sub_cancel]
      linear_combination D.ell * hrm - 2 * hdet
    · have := hV.1 _ (mem_pieces_lower_spt hL) _ hp
      simp only [oppFun_spt, oppPiece]
      simp only [oppPt] at this
      rw [this]
    · have := hV.1 _ (mem_pieces_J_spt (k := D.t - 1 - k) (by omega)) _
        (hD.oppPt_mem_regionJ_spt hk hp)
      simp only [oppFun_spt]
      simp only [oppPt, pieceJ] at this
      rw [this]
      exact hD.stripVal_opp_spt p.1 p.2
  · have hd : ∀ j i, ((D.oppFun_spt V j i : ℤ) : ℚ) - D.childProfile.eval j i =
        V (D.ix (2 * D.a) - j) (D.h - i) - D.childProfile.eval (D.ix (2 * D.a) - j) (D.h - i) := by
      intro j i
      rw [hD.child_opp_eval_spt]
      have hdq : (D.b : ℚ) * D.h - D.a * D.ell = 1 := by exact_mod_cast hdet
      simp only [oppFun_spt]; push_cast
      linear_combination (-2) * hdq
    intro j i
    refine ⟨?_, ?_⟩
    · have e1 := hd (j + D.perJ) i
      have e2 := hd j i
      have e3 := hasInc_h_spt hV.2 (D.ix (2 * D.a) - (j + D.perJ)) (D.h - i)
      rw [show D.ix (2 * D.a) - (j + D.perJ) + D.perJ = D.ix (2 * D.a) - j by ring] at e3
      linarith
    · have e1 := hd j (i + D.perI)
      have e2 := hd j i
      have e3 := hasInc_v_spt hV.2 (D.ix (2 * D.a) - j) (D.h - (i + D.perI))
      rw [show D.h - (i + D.perI) + D.perI = D.h - i by ring] at e3
      linarith

end RectData

end

end FLatticePaper.Section9.SlopeGrid
