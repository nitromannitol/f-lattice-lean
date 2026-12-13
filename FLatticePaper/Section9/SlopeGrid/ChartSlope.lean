import FLatticePaper.Section9.SlopeGrid.ChartSlopeBase

/-! # Slope bounds of the rectangle rule (the proof of Lemma 9.4)

Each piece reads a grid of its own profile (`R_{g,f}`, `R_{a,b}`, `R_{c,d}`, `J_*`) plus an
affine addition, so its differences lie between the allowed floor and ceiling of its own slopes.
The slope bounds of the child follow by containment of the pieces' allowed slope intervals in
those of `L` (`ChartSlopeBase`), with the changes of slope of the paper's table:
`F_*`: `(t+1) y / g`, `1 + (t+1) x / g`; `P_k`: `-y / a`, `t + 2 - 2k - x / a`; `S_*`:
`(1+ε) y / c - 1`, `(1+ε) x / c - 1`; `J_*`: `h / (2a) - y / a`, `1 - x / a` (all times `1/h`).

The opposites follow from (opp), which `L` obeys; for `q = 0` the strip and the two pieces with
raised corners read `twoCol` on the two columns and are checked directly. -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper

noncomputable section

namespace RectData

variable {D : RectData}

/-! ### The slopes of the child and of the strip -/

theorem child_h (i : ℤ) :
    D.childProfile.hslope i = (D.r : ℚ) * (((D.ell * i : ℤ) : ℚ) / (D.h : ℚ)) := by
  simp only [childProfile, xyProfile, Profile.hslope]; push_cast; ring

theorem child_v (j : ℤ) :
    D.childProfile.vslope j = (((D.ell * (D.r * j) + 1 : ℤ) : ℚ) / (D.h : ℚ)) := by
  simp only [childProfile, xyProfile, Profile.vslope]; push_cast; ring

theorem Valid.star_diff (hD : D.Valid) (j i : ℤ) :
    (aFloor D.r ((D.r : ℚ) * (((2 * D.b * i - 1 : ℤ) : ℚ) / ((2 * D.a : ℤ) : ℚ))) ≤
        D.starGrid (j + 1) i - D.starGrid j i ∧
      D.starGrid (j + 1) i - D.starGrid j i ≤
        aCeil D.r ((D.r : ℚ) * (((2 * D.b * i - 1 : ℤ) : ℚ) / ((2 * D.a : ℤ) : ℚ)))) ∧
    (aFloor D.s (((D.b * (D.r * j) : ℤ) : ℚ) / (D.a : ℚ)) ≤
        D.starGrid j (i + 1) - D.starGrid j i ∧
      D.starGrid j (i + 1) - D.starGrid j i ≤
        aCeil D.s (((D.b * (D.r * j) : ℤ) : ℚ) / (D.a : ℚ))) := by
  have hG : DiffBounds D.r D.s D.starProfile D.starGrid := (gridFun_spec hD.admissible_star).1.1
  have ha : (D.a : ℚ) ≠ 0 := by exact_mod_cast hD.a_pos.ne'
  have e1 : D.starProfile.hslope i =
      (D.r : ℚ) * (((2 * D.b * i - 1 : ℤ) : ℚ) / ((2 * D.a : ℤ) : ℚ)) := by
    simp only [starProfile, xyProfile, Profile.hslope]; push_cast; field_simp; ring
  have e2 : D.starProfile.vslope j = (((D.b * (D.r * j) : ℤ) : ℚ) / (D.a : ℚ)) := by
    simp only [starProfile, xyProfile, Profile.vslope]; push_cast; ring
  rw [← e1, ← e2]
  exact ⟨hG.1 j i, hG.2 j i⟩

theorem pieceBounds_congr {P Q : Piece} (hQ : D.PieceBounds Q) (hr : P.region = Q.region)
    (hv : ∀ j i, P.val j i = Q.val j i) : D.PieceBounds P := by
  unfold PieceBounds at hQ ⊢
  simp only [hr, hv]
  exact hQ

/-! ### The lower standards -/

/-- `F_*` without its `q = 0` corner: the changes `(t+1) y / g` and `1 + (t+1) x / g` (times
`1/h`) reach an allowed value only at `x = a`, where it is `b`. -/
theorem Valid.boundsF (hD : D.Valid) (hg : D.g ≠ 0) :
    D.PieceBounds ⟨xyBox D.r 0 D.g 0 D.g, stdGrid D.r D.g D.f⟩ := by
  have ha := hD.a_pos; have hh := hD.h_pos; have hg0 := hD.g_nonneg
  have hgp : 0 < D.g := lt_of_le_of_ne hg0 (Ne.symm hg)
  have hgl := hD.g_le; have hgr := hD.g_rel; have hdet := hD.det
  have ht : (0 : ℤ) ≤ D.t := by positivity
  have hhd : D.h = (D.t + 1) * D.a + D.g := rfl
  constructor
  · rintro j i ⟨-, -, hi0, hi1⟩ -
    dsimp only at hi0 hi1 ⊢
    rw [child_h]
    refine hbound_one hD.r_pos (E := (D.t + 1) * i) hgp hh (by linear_combination i * hgr)
      (by positivity) (by nlinarith) (fun N hN hE => ?_) ((std_diff hD.r_cases _ _ j i).1)
    have hia : D.a < i := by nlinarith
    have hdvd : D.g ∣ (i - D.a) * D.f := ⟨N - D.b, by linear_combination -hN + hdet⟩
    obtain ⟨m, hm⟩ := hD.coprime_gf.dvd_of_dvd_mul_right hdvd
    rcases le_or_gt m 0 with h | h <;> nlinarith
  · rintro j i ⟨hx0, hx1, -, -⟩ -
    dsimp only at hx0 hx1 ⊢
    rw [child_v]
    refine vbound_one hD.s_pos (E := (D.t + 1) * (D.r * j) + D.g) hgp hh
      (by linear_combination (D.r * j) * hgr) (by positivity) (by nlinarith)
      (fun n hn hE => ?_) ((std_diff hD.r_cases _ _ j i).2)
    have hxa : D.a ≤ D.r * j := by nlinarith
    have hdvd : D.g ∣ (D.r * j - D.a) * D.f := ⟨D.s * n - D.b, by linear_combination -hn + hdet⟩
    obtain ⟨m, hm⟩ := hD.coprime_gf.dvd_of_dvd_mul_right hdvd
    have hm0 : m = 0 := by rcases lt_trichotomy m 0 with h | h | h <;> nlinarith
    rw [hm0, mul_zero, sub_eq_zero] at hm
    have : (D.s : ℤ) * n = D.b := by
      apply mul_right_cancel₀ hg
      linear_combination hn - hdet + D.f * hm
    exact hD.not_reach_b this hm

/-- `P_k` without its `q = 0` corner: horizontally the change `-y/a` is below `1/a`, vertically
the change `t + 2 - 2k - x/a` reaches an allowed value only at `g = k = x = 0`. -/
theorem Valid.boundsP (hD : D.Valid) (k : ℕ) (hk : k ≤ D.N) (hnz : ¬(D.g = 0 ∧ k = 0)) :
    D.PieceBounds ⟨xyBox D.r (D.uP k) (D.uP k + 2 * D.a) 0 D.a,
      fun j i => stdGrid D.r D.a D.b (j - D.ix (D.uP k)) i + (D.f + 2 * k * D.b) * i⟩ := by
  have ha := hD.a_pos; have hh := hD.h_pos; have hg0 := hD.g_nonneg
  have hel := hD.ell_rel; have hdet := hD.det; have hah := hD.a_lt_h
  have ht := t_cast (D := D)
  have hk' : (k : ℤ) ≤ D.N := by exact_mod_cast hk
  have hk0 : (0 : ℤ) ≤ k := by positivity
  have hix := hD.r_mul_ix (hD.r_dvd_uP k)
  have hu : D.uP k = D.g + 2 * k * D.a := rfl
  have hhd : D.h = (D.t + 1) * D.a + D.g := rfl
  constructor
  · rintro j i ⟨-, -, hi0, hi1⟩ -
    dsimp only at hi0 hi1 ⊢
    rw [child_h]
    have hb := (std_diff hD.r_cases D.a D.b (j - D.ix (D.uP k)) i).1
    rw [show j + 1 - D.ix (D.uP k) = j - D.ix (D.uP k) + 1 by ring]
    have := hbound_two hD.r_pos (p₁ := D.b * i) (p₂ := D.ell * i) (E := -i) ha hh
      (by linear_combination i * hel) (by omega)
      (by omega) hb
    constructor <;> linarith [this.1, this.2]
  · rintro j i ⟨hx0, hx1, -, -⟩ -
    dsimp only at hx0 hx1 ⊢
    rw [child_v]
    have hb := (std_diff hD.r_cases D.a D.b (j - D.ix (D.uP k)) i).2
    rw [show vUnit D.r = D.s from rfl] at hb
    have hs : (D.s : ℤ) ∣ D.f + 2 * k * D.b :=
      dvd_add hD.s_dvd_f (by rw [mul_assoc]; exact hD.s_dvd_two_mul _)
    have e : (((D.b * (D.r * (j - D.ix (D.uP k))) + D.a * (D.f + 2 * k * D.b) : ℤ) : ℚ) /
        (D.a : ℚ)) = (((D.b * (D.r * (j - D.ix (D.uP k))) : ℤ) : ℚ) / (D.a : ℚ)) +
          ((D.f + 2 * k * D.b : ℤ) : ℚ) := by
      have : (D.a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
      push_cast; field_simp
    have hb' : aFloor D.s (((D.b * (D.r * (j - D.ix (D.uP k))) + D.a * (D.f + 2 * k * D.b) :
        ℤ) : ℚ) / (D.a : ℚ)) ≤ stdGrid D.r D.a D.b (j - D.ix (D.uP k)) (i + 1) -
          stdGrid D.r D.a D.b (j - D.ix (D.uP k)) i + (D.f + 2 * k * D.b) ∧
        stdGrid D.r D.a D.b (j - D.ix (D.uP k)) (i + 1) -
          stdGrid D.r D.a D.b (j - D.ix (D.uP k)) i + (D.f + 2 * k * D.b) ≤
        aCeil D.s (((D.b * (D.r * (j - D.ix (D.uP k))) + D.a * (D.f + 2 * k * D.b) : ℤ) : ℚ) /
          (D.a : ℚ)) := by
      rw [e, aFloor_add_int hs, aCeil_add_int hs]
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have hX : (D.r : ℤ) * (j - D.ix (D.uP k)) = D.r * j - D.uP k := by rw [mul_sub, hix]
    have := vbound_one hD.s_pos
      (p₁ := D.b * (D.r * (j - D.ix (D.uP k))) + D.a * (D.f + 2 * k * D.b))
      (p₂ := D.ell * (D.r * j) + 1) (E := D.h + D.a - D.r * j) ha hh
      (by rw [hX, hu]; linear_combination (D.r * j) * hel + D.h * hdet)
      (by nlinarith) (by nlinarith) (fun n hn hE => ?_) hb'
    · constructor <;> linarith [this.1, this.2]
    · rw [hX, hu] at hn
      have hdvd : D.a ∣ D.r * j * D.b := ⟨D.s * n, by linear_combination -hn + hdet⟩
      obtain ⟨m, hm⟩ := hD.coprime_ab.dvd_of_dvd_mul_right hdvd
      have hm0 : 0 ≤ m := by nlinarith
      have hm1 : m ≤ 1 := by nlinarith
      rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
      · apply hnz
        have : D.g + 2 * k * D.a ≤ 0 := by nlinarith
        have : (0 : ℤ) ≤ 2 * k * D.a := by positivity
        constructor
        · omega
        · have : (k : ℤ) * D.a = 0 := by linarith
          rcases mul_eq_zero.1 this with h | h
          · exact_mod_cast h
          · omega
      · have : (D.s : ℤ) * n = D.b := by
          apply mul_right_cancel₀ ha.ne'
          linear_combination hn - hdet + D.b * hm
        exact hD.not_reach_b this (by rw [hm]; ring)

/-- `S_*`: the changes `((1+ε) y/c - 1)/h` and `((1+ε) x/c - 1)/h` are below `1/c`. -/
theorem Valid.boundsS (hD : D.Valid) :
    D.PieceBounds ⟨xyBox D.r (2 * D.a) (2 * D.a + D.c) D.a (D.a + D.c),
      fun j i => stdGrid D.r D.c D.d (j - D.ix (2 * D.a)) (i - D.a) + D.b * ((D.r : ℤ) * j) +
        2 * D.b * (i - D.a) - 1⟩ := by
  have ha := hD.a_pos; have hh := hD.h_pos; have hc := hD.c_pos; have hch := hD.c_lt_h
  have hel := hD.ell_rel; have hcr := hD.c_rel
  have he1 : (D.eps : ℤ) ≤ 1 := by exact_mod_cast hD.eps_le
  have he0 : (0 : ℤ) ≤ D.eps := by positivity
  have hix := hD.r_mul_ix (hD.r_dvd_two_mul D.a)
  have hcq : (D.c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  constructor
  · rintro j i ⟨-, -, hi0, hi1⟩ -
    dsimp only at hi0 hi1 ⊢
    rw [child_h]
    have hb := (std_diff hD.r_cases D.c D.d (j - D.ix (2 * D.a)) (i - D.a)).1
    have hs : (D.r : ℤ) ∣ D.r * D.b := dvd_mul_right _ _
    have e : (D.r : ℚ) * (((D.d * (i - D.a) + D.b * D.c : ℤ) : ℚ) / (D.c : ℚ)) =
        (D.r : ℚ) * (((D.d * (i - D.a) : ℤ) : ℚ) / (D.c : ℚ)) + ((D.r * D.b : ℤ) : ℚ) := by
      push_cast; field_simp
    have hb' : aFloor D.r ((D.r : ℚ) * (((D.d * (i - D.a) + D.b * D.c : ℤ) : ℚ) / (D.c : ℚ))) ≤
        stdGrid D.r D.c D.d (j - D.ix (2 * D.a) + 1) (i - D.a) -
          stdGrid D.r D.c D.d (j - D.ix (2 * D.a)) (i - D.a) + D.r * D.b ∧
        stdGrid D.r D.c D.d (j - D.ix (2 * D.a) + 1) (i - D.a) -
          stdGrid D.r D.c D.d (j - D.ix (2 * D.a)) (i - D.a) + D.r * D.b ≤
        aCeil D.r ((D.r : ℚ) * (((D.d * (i - D.a) + D.b * D.c : ℤ) : ℚ) / (D.c : ℚ))) := by
      rw [e, aFloor_add_int hs, aCeil_add_int hs]
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have := hbound_two hD.r_pos (p₁ := D.d * (i - D.a) + D.b * D.c) (p₂ := D.ell * i)
      (E := (1 + D.eps) * (i - D.a) - D.c) hc hh
      (by linear_combination (i - D.a) * hcr + D.c * hel) (by nlinarith) (by nlinarith) hb'
    rw [show j + 1 - D.ix (2 * D.a) = j - D.ix (2 * D.a) + 1 by ring]
    constructor <;> linarith [this.1, this.2]
  · rintro j i ⟨hx0, hx1, -, -⟩ -
    dsimp only at hx0 hx1 ⊢
    rw [child_v]
    have hb := (std_diff hD.r_cases D.c D.d (j - D.ix (2 * D.a)) (i - D.a)).2
    rw [show vUnit D.r = D.s from rfl] at hb
    have hs : (D.s : ℤ) ∣ 2 * D.b := hD.s_dvd_two_mul _
    have e : (((D.d * (D.r * (j - D.ix (2 * D.a))) + 2 * D.b * D.c : ℤ) : ℚ) / (D.c : ℚ)) =
        (((D.d * (D.r * (j - D.ix (2 * D.a))) : ℤ) : ℚ) / (D.c : ℚ)) + ((2 * D.b : ℤ) : ℚ) := by
      push_cast; field_simp
    have hb' : aFloor D.s (((D.d * (D.r * (j - D.ix (2 * D.a))) + 2 * D.b * D.c : ℤ) : ℚ) /
        (D.c : ℚ)) ≤ stdGrid D.r D.c D.d (j - D.ix (2 * D.a)) (i - D.a + 1) -
          stdGrid D.r D.c D.d (j - D.ix (2 * D.a)) (i - D.a) + 2 * D.b ∧
        stdGrid D.r D.c D.d (j - D.ix (2 * D.a)) (i - D.a + 1) -
          stdGrid D.r D.c D.d (j - D.ix (2 * D.a)) (i - D.a) + 2 * D.b ≤
        aCeil D.s (((D.d * (D.r * (j - D.ix (2 * D.a))) + 2 * D.b * D.c : ℤ) : ℚ) /
          (D.c : ℚ)) := by
      rw [e, aFloor_add_int hs, aCeil_add_int hs]
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have hX : (D.r : ℤ) * (j - D.ix (2 * D.a)) = D.r * j - 2 * D.a := by rw [mul_sub, hix]
    have := vbound_two hD.s_pos (p₁ := D.d * (D.r * (j - D.ix (2 * D.a))) + 2 * D.b * D.c)
      (p₂ := D.ell * (D.r * j) + 1) (E := (1 + D.eps) * (D.r * j - 2 * D.a) - D.c) hc hh
      (by rw [hX]; linear_combination (D.r * j - 2 * D.a) * hcr + 2 * D.c * hel)
      (by nlinarith) (by nlinarith) hb'
    rw [show i + 1 - D.a = i - D.a + 1 by ring]
    constructor <;> linarith [this.1, this.2]

/-- The strip `J_*` for `q > 0`: horizontally both slopes lie strictly between `(by - 1)/a` and
`by/a` at `0 < y < h`, vertically the change `(1 - x/a)/h` is below `1/a`. -/
theorem Valid.boundsJ (hD : D.Valid) (R : Set (ℤ × ℤ))
    (hR : ∀ p ∈ R, 0 ≤ (D.r : ℤ) * p.1 ∧ (D.r : ℤ) * p.1 ≤ 2 * D.a ∧ 0 < p.2 ∧ p.2 < D.h) :
    D.PieceBounds ⟨R, D.starGrid⟩ := by
  have ha := hD.a_pos; have hh := hD.h_pos; have hah := hD.a_lt_h; have hel := hD.ell_rel
  constructor
  · rintro j i hp -
    obtain ⟨-, -, hi0, hi1⟩ := hR _ hp
    dsimp only at hi0 hi1
    rw [child_h]
    exact hbound_two hD.r_pos (p₁ := 2 * D.b * i - 1) (p₂ := D.ell * i) (E := D.h - 2 * i)
      (by omega) hh
      (by linear_combination (2 * i) * hel) (by omega) (by omega) (hD.star_diff j i).1
  · rintro j i hp -
    obtain ⟨hx0, hx1, -, -⟩ := hR _ hp
    dsimp only at hx0 hx1
    rw [child_v]
    exact vbound_two hD.s_pos (p₁ := D.b * (D.r * j)) (p₂ := D.ell * (D.r * j) + 1)
      (E := D.a - D.r * j) ha hh
      (by linear_combination (D.r * j) * hel) (by omega) (by omega) (hD.star_diff j i).2


/-! ### Opposites -/

/-- (opp) carries the slope bounds of a piece to its opposite: `L` obeys (opp), whose additions
`ℓ x + 2 b y` have allowed slopes. -/
theorem Valid.boundsOpp (hD : D.Valid) {P : Piece} (hP : D.PieceBounds P) :
    D.PieceBounds (D.oppPiece P) := by
  have hh := hD.h_pos; have hel := hD.ell_rel
  have hhq : (D.h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
  have hix := hD.r_mul_ix (hD.r_dvd_two_mul D.a)
  have hixq : ((D.r : ℤ) : ℚ) * D.ix (2 * D.a) = 2 * D.a := by exact_mod_cast hix
  have helq : (D.a : ℚ) * D.ell - D.b * D.h = -1 := by exact_mod_cast hel
  constructor
  · intro j i h1 h2
    simp only [oppPiece, oppPt, Set.mem_setOf_eq] at h1 h2 ⊢
    have h1' : (D.ix (2 * D.a) - (j + 1) + 1, D.h - i) ∈ P.region := by
      convert h1 using 2; ring
    have hb := hP.1 _ _ h2 h1'
    rw [show D.ix (2 * D.a) - (j + 1) + 1 = D.ix (2 * D.a) - j by ring] at hb
    have hs : (D.r : ℤ) ∣ D.r * D.ell := dvd_mul_right _ _
    have e : D.childProfile.hslope i =
        -(D.childProfile.hslope (D.h - i)) + ((D.r * D.ell : ℤ) : ℚ) := by
      simp only [childProfile, xyProfile, Profile.hslope]; push_cast; field_simp; ring
    rw [e, aFloor_add_int hs, aCeil_add_int hs, aFloor_neg, aCeil_neg]
    constructor
    · linear_combination hb.2
    · linear_combination hb.1
  · intro j i h1 h2
    simp only [oppPiece, oppPt, Set.mem_setOf_eq] at h1 h2 ⊢
    have h1' : (D.ix (2 * D.a) - j, D.h - (i + 1) + 1) ∈ P.region := by
      convert h1 using 2; ring
    have hb := hP.2 _ _ h2 h1'
    rw [show D.h - (i + 1) + 1 = D.h - i by ring] at hb
    have hs : (D.s : ℤ) ∣ 2 * D.b := hD.s_dvd_two_mul _
    have e : D.childProfile.vslope j =
        -(D.childProfile.vslope (D.ix (2 * D.a) - j)) + ((2 * D.b : ℤ) : ℚ) := by
      simp only [childProfile, xyProfile, Profile.vslope]; push_cast at hixq ⊢
      field_simp
      linear_combination (D.ell : ℚ) * hixq + 2 * helq
    rw [e, aFloor_add_int hs, aCeil_add_int hs, aFloor_neg, aCeil_neg]
    constructor
    · linear_combination hb.2
    · linear_combination hb.1

/-! ### The two columns for `q = 0` -/

/-- For `q = 0` a piece inside the two columns `x = 0, 2` and the rows `0 ≤ y ≤ h` reads
`twoCol` there: the interior horizontal slope `2 b y - 1` lies between the allowed bounds of
`2 b y - 2 y / h`, the vertical steps are `0, 1` on the left and `2b - 1, 2b` on the right. -/
theorem Valid.boundsTwoCol (hD : D.Valid) (hT : D.StripTwoCol) (hq : D.q = 0) {P : Piece}
    (hP : P ∈ D.pieces)
    (hreg : ∀ j i, (j, i) ∈ P.region → 0 ≤ j ∧ j ≤ 1 ∧ 0 ≤ i ∧ i ≤ D.h) :
    D.PieceBounds P := by
  obtain ⟨hr, hz⟩ := hD.q_zero hq
  have ha : D.a = 1 := by unfold a; omega
  have hel := hD.ell_rel
  rw [ha, one_mul] at hel
  have hh2 : 2 ≤ D.h := by
    have := hD.ta_g_pos; rw [ha, mul_one] at this
    unfold h; rw [ha, mul_one]; omega
  have hhq : (0 : ℚ) < D.h := by exact_mod_cast (show 0 < D.h by omega)
  have hhq2 : (2 : ℚ) ≤ D.h := by exact_mod_cast hh2
  have hrq : (D.r : ℚ) = 2 := by rw [hr]; norm_num
  have hs : D.s = 1 := by unfold s vUnit; rw [hr]
  have hsq : (D.s : ℚ) = 1 := by rw [hs]; norm_num
  have hrz : (D.r : ℤ) = 2 := by rw [hr]; norm_num
  have hsz : (D.s : ℤ) = 1 := by rw [hs]; norm_num
  have hrp := hD.r_pos; have hsp := hD.s_pos
  have hval : ∀ j i, (j, i) ∈ P.region → P.val j i = D.twoCol j i := fun j i hp =>
    hT hq P hP (j, i) hp (hreg j i hp).1 (hreg j i hp).2.1
  have hell : (D.ell : ℚ) = D.b * D.h - 1 := by
    have : D.ell = D.b * D.h - 1 := by omega
    exact_mod_cast this
  constructor
  · intro j i h1 h2
    obtain ⟨hj0, -, hi0, hi1⟩ := hreg _ _ h1
    obtain ⟨-, hj1, -, -⟩ := hreg _ _ h2
    have hj : j = 0 := by omega
    subst hj
    rw [hval _ _ h1, hval _ _ h2, child_h]
    have hx : (D.r : ℚ) * (((D.ell * i : ℤ) : ℚ) / (D.h : ℚ)) =
        2 * D.b * i - 2 * ((i : ℚ) / D.h) := by
      rw [hrq]; push_cast; rw [hell]; field_simp
    simp only [twoCol, show (0 : ℤ) + 1 ≠ 0 by norm_num, if_true, if_false]
    rcases hi0.lt_or_eq with hi0 | hi0
    · rcases hi1.lt_or_eq with hi1 | hi1
      · have hih : (0 : ℚ) < i / D.h := div_pos (by exact_mod_cast hi0) hhq
        have hih1 : (i : ℚ) / D.h < 1 := (div_lt_one hhq).2 (by exact_mod_cast hi1)
        rw [if_neg hi0.ne', if_neg hi1.ne]
        refine ⟨le_trans (aFloor_le_mul_of_lt hrp (k := D.b * i - 1) ?_) ?_,
          le_trans ?_ (mul_le_aCeil_of_lt hrp (k := D.b * i) ?_)⟩
        · rw [hx, hrq]; push_cast; linarith
        · rw [hrz]; linarith
        · rw [hrz]; linarith
        · rw [hx, hrq]; push_cast; linarith
      · subst hi1
        rw [if_neg (by omega), if_pos rfl]
        have hx' : (D.r : ℚ) * (((D.ell * D.h : ℤ) : ℚ) / (D.h : ℚ)) = 2 * D.b * D.h - 2 := by
          rw [hx]; field_simp
        refine ⟨le_trans (aFloor_le_mul_of_lt hrp (k := D.b * D.h - 1) ?_) ?_,
          le_trans ?_ (mul_le_aCeil_of_lt hrp (k := D.b * D.h - 1) ?_)⟩
        · rw [hx', hrq]; push_cast; linarith
        · rw [hrz]; linarith
        · rw [hrz]; linarith
        · rw [hx', hrq]; push_cast; linarith
    · subst hi0
      rw [if_pos rfl, if_neg (by omega)]
      simp only [mul_zero, Int.cast_zero, zero_div]
      refine ⟨le_trans (aFloor_le_mul_of_lt hrp (k := 0) ?_) ?_,
        le_trans ?_ (mul_le_aCeil_of_lt hrp (k := 0) ?_)⟩
      · rw [hrq]; norm_num
      · omega
      · omega
      · rw [hrq]; norm_num
  · intro j i h1 h2
    obtain ⟨hj0, hj1, hi0, -⟩ := hreg _ _ h1
    obtain ⟨-, -, -, hi1⟩ := hreg _ _ h2
    rw [hval _ _ h1, hval _ _ h2, child_v]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · have hd : D.twoCol 0 (i + 1) - D.twoCol 0 i = if i + 1 = D.h then 1 else 0 := by
        simp only [twoCol, if_true, if_neg (show i ≠ D.h by omega), sub_zero]
      rw [hd]
      simp only [mul_zero, zero_add]
      have hx : (((1 : ℤ)) : ℚ) / D.h < 1 := by
        push_cast; exact (div_lt_one hhq).2 (by linarith)
      have hx0 : (0 : ℚ) < ((1 : ℤ) : ℚ) / D.h := by push_cast; positivity
      refine ⟨le_trans (aFloor_le_mul_of_lt hsp (k := 0) ?_) ?_,
        le_trans ?_ (mul_le_aCeil_of_lt hsp (k := 1) ?_)⟩
      · rw [hsq]; linarith
      · split_ifs <;> omega
      · rw [hsz]; split_ifs <;> omega
      · rw [hsq]; linarith
    · have hd : D.twoCol 1 (i + 1) - D.twoCol 1 i = if i = 0 then 2 * D.b - 1 else 2 * D.b := by
        simp only [twoCol, if_neg (show (1 : ℤ) ≠ 0 by norm_num),
          if_neg (show i + 1 ≠ 0 by omega)]
        split_ifs with hi
        · subst hi; ring
        · ring
      rw [hd]
      have hx : (((D.ell * (D.r * 1) + 1 : ℤ)) : ℚ) / D.h = 2 * D.b - 1 / D.h := by
        push_cast; rw [hrq, hell]; field_simp; ring
      have h1h : (1 : ℚ) / D.h < 1 := (div_lt_one hhq).2 (by linarith)
      have h1h' : (0 : ℚ) < 1 / D.h := by positivity
      refine ⟨le_trans (aFloor_le_mul_of_lt hsp (k := 2 * D.b - 1) ?_) ?_,
        le_trans ?_ (mul_le_aCeil_of_lt hsp (k := 2 * D.b) ?_)⟩
      · rw [hx, hsq]; push_cast; linarith
      · rw [hsz]; split_ifs <;> linarith
      · rw [hsz]; split_ifs <;> linarith
      · rw [hx, hsq]; push_cast; linarith

/-! ### All pieces -/

theorem Valid.memJ (hD : D.Valid) {k : ℕ} (hk : k < D.t) {j i : ℤ} (hp : (j, i) ∈ D.regionJ k) :
    0 ≤ (D.r : ℤ) * j ∧ (D.r : ℤ) * j ≤ 2 * D.a ∧ min D.g D.a ≤ i ∧ i + min D.g D.a ≤ D.h := by
  have ha := hD.a_pos; have hg := hD.g_nonneg; have hq := hD.q_nonneg
  have hk' : (k : ℤ) + 1 ≤ D.t := by exact_mod_cast hk
  have hka : (k : ℤ) * D.a + D.a ≤ D.t * D.a := by nlinarith
  have hk0 : (0 : ℤ) ≤ k * D.a := by positivity
  have hm1 := min_le_left D.g D.a; have hm2 := min_le_right D.g D.a
  have hhd : D.h = (D.t + 1) * D.a + D.g := rfl
  simp only [regionJ, xyBox, Set.mem_union, Set.mem_setOf_eq] at hp
  rcases hp with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · refine ⟨h1, by omega, by omega, ?_⟩
    nlinarith
  · refine ⟨by omega, h2, by omega, ?_⟩
    nlinarith

theorem Valid.boundsLower (hD : D.Valid) (hT : D.StripTwoCol) {P : Piece}
    (hP : P ∈ D.lowerPieces) : D.PieceBounds P := by
  have hPp : P ∈ D.pieces := by
    unfold pieces; exact List.mem_append_left _ (List.mem_append_left _ hP)
  have ha := hD.a_pos; have hg0 := hD.g_nonneg; have hz := hD.z_nonneg; have hq0 := hD.q_nonneg
  have hhg : D.g ≤ D.h := by
    have : (0 : ℤ) ≤ (D.t + 1) * D.a := by positivity
    unfold h; omega
  unfold lowerPieces at hP
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hP
  rcases hP with (hF | ⟨k, hk, rfl⟩) | rfl
  · split_ifs at hF with hg
    · simp at hF
    · rw [List.mem_singleton] at hF
      subst hF
      by_cases hq : D.q = 0
      · obtain ⟨hr, -⟩ := hD.q_zero hq
        have hone : D.one = true := by
          by_contra hn
          apply hg; unfold g; rw [if_neg hn, hq]
        have hg2 : D.g = 2 * D.a := by unfold g a; rw [if_pos hone, hq]; ring
        refine hD.boundsTwoCol hT hq hPp (fun j i hp => ?_)
        simp only [pieceF, xyBox, Set.mem_setOf_eq, hr] at hp
        have : D.a = 1 := by have := hD.q_zero hq; unfold a; omega
        have hhg' := hhg
        push_cast at hp
        omega
      · refine pieceBounds_congr (hD.boundsF hg) rfl (fun j i => ?_)
        simp [pieceF, adjF, hq]
  · by_cases hc : D.q = 0 ∧ ¬ D.one ∧ k = 0
    · obtain ⟨hq, hone, rfl⟩ := hc
      obtain ⟨hr, -⟩ := hD.q_zero hq
      have ha1 : D.a = 1 := by have := hD.q_zero hq; unfold a; omega
      have hg' : D.g = 0 := by unfold g; rw [if_neg hone, hq]
      refine hD.boundsTwoCol hT hq hPp (fun j i hp => ?_)
      simp only [pieceP, xyBox, Set.mem_setOf_eq, hr, uP, hg'] at hp
      push_cast at hp
      have := hD.h_pos
      omega
    · have hnz : ¬(D.g = 0 ∧ k = 0) := by
        rintro ⟨hg, rfl⟩
        apply hc
        by_cases hone : D.one = true
        · exfalso; unfold g at hg; rw [if_pos hone] at hg; unfold a at hg ha; omega
        · unfold g at hg; rw [if_neg hone] at hg
          exact ⟨hg, hone, rfl⟩
      refine pieceBounds_congr (hD.boundsP k (by omega) hnz) rfl (fun j i => ?_)
      simp only [pieceP]
      have : (if k = 0 then D.adjP j i else 0) = 0 := by
        split_ifs with hk0
        · subst hk0
          unfold adjP
          rw [if_neg (fun h => hc ⟨h.1, h.2, rfl⟩)]
        · rfl
      rw [this, add_zero]
  · exact pieceBounds_congr hD.boundsS rfl (fun j i => rfl)

theorem Valid.boundsStrip (hD : D.Valid) (hT : D.StripTwoCol) {P : Piece}
    (hP : P ∈ D.stripPieces) : D.PieceBounds P := by
  have hPp : P ∈ D.pieces := by unfold pieces; exact List.mem_append_right _ hP
  unfold stripPieces at hP
  simp only [List.mem_map, List.mem_range] at hP
  obtain ⟨k, hk, rfl⟩ := hP
  by_cases hq : D.q = 0
  · obtain ⟨hr, -⟩ := hD.q_zero hq
    have ha1 : D.a = 1 := by have := hD.q_zero hq; unfold a; omega
    refine hD.boundsTwoCol hT hq hPp (fun j i hp => ?_)
    obtain ⟨h1, h2, h3, h4⟩ := hD.memJ hk hp
    have hr' : (D.r : ℤ) = 2 := by rw [hr]; norm_num
    have hm0 : 0 ≤ min D.g D.a := le_min hD.g_nonneg hD.a_pos.le
    rw [hr'] at h1 h2
    omega
  · have hgp : 0 < D.g := by
      have := hD.q_nonneg; have := hD.z_nonneg
      unfold g a; split_ifs <;> omega
    have hm0 : 0 < min D.g D.a := lt_min hgp hD.a_pos
    refine pieceBounds_congr (hD.boundsJ (D.regionJ k) (fun p hp => ?_)) rfl (fun j i => ?_)
    · obtain ⟨h1, h2, h3, h4⟩ := hD.memJ hk hp
      exact ⟨h1, h2, by omega, by omega⟩
    · simp [pieceJ, stripVal, adjJ, hq]

end RectData

open RectData in
/-- **Slope bounds** (the proof of Lemma 9.4): every piece of the rectangle rule (the lower standards,
their opposites and the strip parts) has the difference bounds of the child's profile `L` along
every unit step inside its region. -/
theorem slopeStatement : SlopeStatement := by
  intro D hD hT P hP
  unfold RectData.pieces at hP
  simp only [List.mem_append, List.mem_map] at hP
  rcases hP with (hP | ⟨Q, hQ, rfl⟩) | hP
  · exact hD.boundsLower hT hP
  · exact hD.boundsOpp (hD.boundsLower hT hQ)
  · exact hD.boundsStrip hT hP

end

end FLatticePaper.Section9.SlopeGrid
