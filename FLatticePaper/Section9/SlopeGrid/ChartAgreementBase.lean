import FLatticePaper.Section9.SlopeGrid.ChartRect

/-! # Agreement of the pieces of the rectangle rule: the tools (fl-a 541–620)

Readings of the pieces on their sides (all sides are axes of the standards), the strip on its
axis columns and rows, the overlap rectangle, the merged pieces (the bottom row `P_0 … P_N` as one
reading by the period of `R_{a,b}`, the strip `J_0 … J_{t-1}` as one region), and the normalized
difference `agrGv` with its symmetries (exchange and opposites). -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper

noncomputable section

namespace RectData

variable {D : RectData}

theorem agr_r12 (hV : D.Valid) : (D.r : ℤ) = 1 ∨ (D.r : ℤ) = 2 := by
  rcases hV.r_cases with h | h <;> simp [h]

theorem agr_a_pos (hV : D.Valid) : 0 < D.a := by
  have := hV.z_nonneg; have := hV.q_nonneg
  unfold RectData.a
  by_cases hz : D.z = 0
  · have := (hV.z_zero hz).2; omega
  · omega

theorem agr_facts (hV : D.Valid) :
    D.a = D.z + D.q ∧ 0 ≤ D.z ∧ 0 ≤ D.q ∧ 0 < D.a ∧
    ((D.one = true ∧ D.g = D.a + D.z) ∨ (D.one = false ∧ D.g = D.q)) ∧
    (D.q = 0 → D.a = 1 ∧ D.z = 1 ∧ (D.r : ℤ) = 2) ∧ (D.z = 0 → D.q = 1 ∧ (D.r : ℤ) = 1) ∧
    0 ≤ (D.N : ℤ) * D.a ∧ (D.g = 0 → D.a ≤ (D.N : ℤ) * D.a) ∧
    D.c = D.g + 2 * ((D.N : ℤ) * D.a) ∧
    ((D.eps = 0 ∧ D.h = 2 * ((D.N : ℤ) * D.a) + D.a + D.g) ∨
      (D.eps = 1 ∧ D.h = 2 * ((D.N : ℤ) * D.a) + 2 * D.a + D.g)) ∧
    ((D.r : ℤ) = 1 ∨ (D.r : ℤ) = 2) := by
  have ha := agr_a_pos hV
  refine ⟨rfl, hV.z_nonneg, hV.q_nonneg, ha, ?_, ?_, ?_, ?_, ?_, ?_, ?_, agr_r12 hV⟩
  · cases h : D.one <;> simp [RectData.g, h]
  · intro h; have := hV.q_zero h
    refine ⟨?_, this.2, by simp [this.1]⟩; simp [RectData.a, h, this.2]
  · intro h; have := hV.z_zero h; exact ⟨this.2, by simp [this.1]⟩
  · positivity
  · intro h; have := hV.g_zero h
    have : (1 : ℤ) ≤ D.N := by exact_mod_cast this
    nlinarith
  · simp [RectData.c]; ring
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hV.eps_le with h | h
    · left; refine ⟨h, ?_⟩; simp [RectData.h, RectData.t, h]; ring
    · right; refine ⟨h, ?_⟩; simp [RectData.h, RectData.t, h]; ring

theorem agr_h_pos (hV : D.Valid) : 0 < D.h := by
  obtain ⟨h1, h2, h3, ha, hg, -, -, hNa, -, -, he, -⟩ := agr_facts hV
  rcases hg with ⟨-, hg⟩ | ⟨-, hg⟩ <;> omega

theorem agr_ell_a (hV : D.Valid) : D.ell * D.a - D.b * D.h = -1 := by
  have := hV.det
  simp only [RectData.ell, RectData.h]; linear_combination -this

theorem agr_dvd (hV : D.Valid) :
    (D.r : ℤ) ∣ 2 * D.a ∧ (D.r : ℤ) ∣ D.g ∧ (D.r : ℤ) ∣ D.q ∧ (D.r : ℤ) ∣ D.c ∧
      (D.r : ℤ) ∣ (if D.eps = 0 then 2 * D.h else D.h) ∧ (D.r : ℤ) ∣ 2 := by
  rcases hV.r_cases with hr | hr
  · simp [hr]
  · obtain ⟨hao, hqe, hz⟩ := hV.chart_two hr
    have hr' : (D.r : ℤ) = 2 := by simp [hr]
    rw [hr']
    have hge : Even D.g := by
      cases h : D.one
      · simp [RectData.g, h, hqe]
      · simp only [RectData.g, h, if_true, RectData.a]
        rcases hqe with ⟨m, hm⟩; exact ⟨D.z + m, by rw [hm]; ring⟩
    have hce : Even D.c := by
      rcases hge with ⟨m, hm⟩; exact ⟨m + D.N * D.a, by simp only [RectData.c, hm]; ring⟩
    refine ⟨⟨D.a, by ring⟩, even_iff_two_dvd.mp hge, even_iff_two_dvd.mp hqe,
      even_iff_two_dvd.mp hce, ?_, dvd_refl _⟩
    split_ifs with he
    · exact ⟨D.h, by ring⟩
    · have he1 : D.eps = 1 := by have := hV.eps_le; omega
      rcases hge with ⟨m, hm⟩
      refine ⟨(D.N + 1) * D.a + m, ?_⟩
      simp only [RectData.h, RectData.t, he1, hm]; push_cast; ring

theorem agr_mul_ix {x : ℤ} (h : (D.r : ℤ) ∣ x) : (D.r : ℤ) * D.ix x = x :=
  Int.mul_ediv_cancel' h

/-- The horizontal period in `x`-units: `2h` for `P`, `h` for `H`. -/
def agrMper : ℤ := if D.eps = 0 then 2 else 1

theorem agr_r_perJ (hV : D.Valid) : (D.r : ℤ) * D.perJ = D.agrMper * D.h := by
  unfold perJ agrMper
  rw [agr_mul_ix (agr_dvd hV).2.2.2.2.1]
  split_ifs <;> ring

/-- The normalized difference of a reading from the child's profile. -/
def agrGv (P : Piece) (j i : ℤ) : ℚ := (P.val j i : ℚ) - D.childProfile.eval j i

/-- Two readings agree modulo the periods. -/
def agrAgree (P Q : Piece) : Prop :=
  ∀ j i, (j, i) ∈ P.region → ∀ k l : ℤ, (j + k * D.perJ, i + l * D.perI) ∈ Q.region →
    D.agrGv Q (j + k * D.perJ) (i + l * D.perI) = D.agrGv P j i

/-- The increment of `L` from `(x, y)` along `k` horizontal and `l` vertical periods. -/
def agrIncr (X y k l : ℤ) : ℤ := D.ell * (k * D.agrMper * y + l * X + k * D.agrMper * l * D.h) + l

theorem agr_eval (j i : ℤ) :
    D.childProfile.eval j i = (D.ell : ℚ) / D.h * ((D.r : ℚ) * j) * i + 1 / (D.h : ℚ) * i := by
  simp only [childProfile, xyProfile_eval]; ring

theorem agr_gv_iff (hV : D.Valid) (P Q : Piece) (j i k l : ℤ) :
    D.agrGv Q (j + k * D.perJ) (i + l * D.perI) = D.agrGv P j i ↔
      Q.val (j + k * D.perJ) (i + l * D.perI) - P.val j i = D.agrIncr (D.r * j) i k l := by
  have hh : (D.h : ℚ) ≠ 0 := by have := agr_h_pos hV; positivity
  have hX : ((D.r : ℚ) * ((j + k * D.perJ : ℤ) : ℚ)) = (D.r : ℚ) * j + k * D.agrMper * D.h := by
    have := agr_r_perJ hV
    have h2 : ((D.r : ℤ) * (j + k * D.perJ) : ℤ) = D.r * j + k * (D.agrMper * D.h) := by
      rw [mul_add, ← this]; ring
    exact_mod_cast (by push_cast at h2 ⊢; linarith [h2] : _)
  have key : D.childProfile.eval (j + k * D.perJ) (i + l * D.perI) - D.childProfile.eval j i =
      (D.agrIncr (D.r * j) i k l : ℚ) := by
    rw [agr_eval, agr_eval]
    have e1 : ((j + k * D.perJ : ℤ) : ℚ) = (j : ℚ) + k * D.perJ := by push_cast; ring
    rw [show ((D.r : ℚ) * ((j + k * D.perJ : ℤ) : ℚ)) = (D.r : ℚ) * j + k * D.agrMper * D.h from hX]
    simp only [agrIncr, perI]; push_cast
    field_simp
    ring
  unfold agrGv
  constructor
  · intro h
    have : ((Q.val (j + k * D.perJ) (i + l * D.perI) - P.val j i : ℤ) : ℚ) =
        (D.agrIncr (D.r * j) i k l : ℚ) := by push_cast; linarith
    exact_mod_cast this
  · intro h
    have : ((Q.val (j + k * D.perJ) (i + l * D.perI) - P.val j i : ℤ) : ℚ) =
        (D.agrIncr (D.r * j) i k l : ℚ) := by rw [h]
    push_cast at this; linarith

theorem agr_gv_opp (hV : D.Valid) (P : Piece) (j i : ℤ) :
    D.agrGv (D.oppPiece P) j i = D.agrGv P (D.ix (2 * D.a) - j) (D.h - i) := by
  have hh : (D.h : ℚ) ≠ 0 := by have := agr_h_pos hV; positivity
  have E : (D.ell : ℚ) * D.a - D.b * D.h = -1 := by exact_mod_cast agr_ell_a hV
  have hx : (D.r : ℚ) * ((D.ix (2 * D.a) - j : ℤ) : ℚ) = 2 * D.a - D.r * j := by
    have := agr_mul_ix (D := D) (agr_dvd hV).1
    have h2 : ((D.r : ℤ) * (D.ix (2 * D.a) - j) : ℤ) = 2 * D.a - D.r * j := by
      rw [mul_sub, this]
    exact_mod_cast h2
  unfold agrGv oppPiece
  simp only [agr_eval]
  rw [hx]; push_cast
  have : ((2 : ℚ) - 2 * i / D.h) * (D.ell * D.a - D.b * D.h + 1) = 0 := by rw [E]; ring
  field_simp at this ⊢
  linear_combination this

/-- Agreement restricted to the horizontal shifts satisfying `C`. -/
def agrAgreeIf (P Q : Piece) (C : ℤ → Prop) : Prop :=
  ∀ j i, (j, i) ∈ P.region → ∀ k l : ℤ, C k → (j + k * D.perJ, i + l * D.perI) ∈ Q.region →
    D.agrGv Q (j + k * D.perJ) (i + l * D.perI) = D.agrGv P j i

theorem agr_of_if {P Q : Piece} (h1 : D.agrAgreeIf P Q (fun k => k ≤ -1))
    (h2 : D.agrAgreeIf P Q (fun k => k = 0)) (h3 : D.agrAgreeIf P Q (fun k => 1 ≤ k)) :
    D.agrAgree P Q := by
  intro j i hp k l hq
  rcases (show k ≤ -1 ∨ k = 0 ∨ 1 ≤ k by omega) with hk | hk | hk
  · exact h1 j i hp k l hk hq
  · exact h2 j i hp k l hk hq
  · exact h3 j i hp k l hk hq

theorem agr_swap {P Q : Piece} (h : D.agrAgree P Q) : D.agrAgree Q P := by
  intro j i hj k l hk
  have := h _ _ hk (-k) (-l) (by
    have e1 : j + k * D.perJ + -k * D.perJ = j := by ring
    have e2 : i + l * D.perI + -l * D.perI = i := by ring
    rw [e1, e2]; exact hj)
  have e1 : j + k * D.perJ + -k * D.perJ = j := by ring
  have e2 : i + l * D.perI + -l * D.perI = i := by ring
  rw [e1, e2] at this; exact this.symm

theorem agr_opp (hV : D.Valid) {P Q : Piece} (h : D.agrAgree P Q) :
    D.agrAgree (D.oppPiece P) (D.oppPiece Q) := by
  intro j i hj k l hk
  rw [agr_gv_opp hV, agr_gv_opp hV]
  have e1 : D.ix (2 * D.a) - (j + k * D.perJ) = D.ix (2 * D.a) - j + -k * D.perJ := by ring
  have e2 : D.h - (i + l * D.perI) = D.h - i + -l * D.perI := by ring
  have hk' : (D.ix (2 * D.a) - j + -k * D.perJ, D.h - i + -l * D.perI) ∈ Q.region := by
    rw [← e1, ← e2]; exact hk
  have := h _ _ hj (-k) (-l) hk'
  rw [e1, e2]; exact this

/-- `P` is contained in `M` with the same reading. -/
def agrSub (P M : Piece) : Prop :=
  P.region ⊆ M.region ∧ ∀ p ∈ P.region, P.val p.1 p.2 = M.val p.1 p.2

theorem agr_sub {P Q M N : Piece} (h : D.agrAgree M N) (hP : agrSub P M) (hQ : agrSub Q N) :
    D.agrAgree P Q := by
  intro j i hj k l hk
  have := h j i (hP.1 hj) k l (hQ.1 hk)
  unfold agrGv at this ⊢
  rw [hP.2 _ hj, hQ.2 _ hk]; exact this

theorem agr_psub_opp {P M : Piece} (h : agrSub P M) : agrSub (D.oppPiece P) (D.oppPiece M) := by
  refine ⟨fun p hp => h.1 hp, fun p hp => ?_⟩
  have := h.2 _ hp
  simp only [oppPt] at this
  simp only [oppPiece]; rw [this]

theorem agr_psub_refl (P : Piece) : agrSub P P := ⟨fun _ h => h, fun _ _ => rfl⟩

theorem agr_opp_opp_sub (hV : D.Valid) (P : Piece) : agrSub P (D.oppPiece (D.oppPiece P)) := by
  have hx := agr_mul_ix (D := D) (agr_dvd hV).1
  have hpt : ∀ p : ℤ × ℤ, D.oppPt (D.oppPt p) = p := by
    intro p; simp [oppPt]
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · show D.oppPt (D.oppPt p) ∈ P.region
    rw [hpt]; exact hp
  · simp only [oppPiece]
    have e1 : D.ix (2 * D.a) - (D.ix (2 * D.a) - p.1) = p.1 := by ring
    have e2 : D.h - (D.h - p.2) = p.2 := by ring
    rw [e1, e2]
    have h1 : (D.r : ℤ) * (D.ix (2 * D.a) - p.1) = 2 * D.a - D.r * p.1 := by rw [mul_sub, hx]
    rw [h1]
    have := agr_ell_a hV
    linear_combination -2 * this

theorem agr_axis {r : ℕ} {L : Profile} (hA : Admissible r (vUnit r) L) {j i : ℤ}
    (h : OnAxis r (vUnit r) L j i) : (chartGrid r L j i : ℚ) = L.eval j i :=
  (gridFun_spec hA).2.1 j i h

theorem agr_std_row {r : ℕ} {u w : ℤ} (hA : Admissible r (vUnit r) (stdProfile r u w))
    (hu : u ≠ 0) (n j i : ℤ) (hi : i = n * u) : stdGrid r u w j i = w * n * (r * j) := by
  have hu' : (u : ℚ) ≠ 0 := by exact_mod_cast hu
  have := agr_axis hA (j := j) (i := i) (Or.inl ⟨w * n, by
    simp only [stdProfile, xyProfile, Profile.hslope, hi]; push_cast; field_simp; ring⟩)
  rw [show stdGrid r u w j i = chartGrid r (stdProfile r u w) j i from rfl]
  have h2 : (chartGrid r (stdProfile r u w) j i : ℚ) = ((w * n * (r * j) : ℤ) : ℚ) := by
    rw [this, stdProfile, xyProfile_eval, hi]; push_cast; field_simp; ring
  exact_mod_cast h2

theorem agr_std_col {r : ℕ} {u w : ℤ} (hA : Admissible r (vUnit r) (stdProfile r u w))
    (hu : u ≠ 0) (n j i : ℤ) (hj : (r : ℤ) * j = n * u) (hs : ((vUnit r : ℕ) : ℤ) ∣ w * n) :
    stdGrid r u w j i = w * n * i := by
  have hu' : (u : ℚ) ≠ 0 := by exact_mod_cast hu
  have hj' : (r : ℚ) * j = n * u := by exact_mod_cast hj
  obtain ⟨m, hm⟩ := hs
  have := agr_axis hA (j := j) (i := i) (Or.inr ⟨m, by
    simp only [stdProfile, xyProfile, Profile.vslope]
    have hm' : (w : ℚ) * n = ((vUnit r : ℕ) : ℚ) * m := by exact_mod_cast hm
    rw [← hm', show (r : ℚ) * (w / u) * j + 0 = w / u * (r * j) by ring, hj']
    field_simp⟩)
  rw [show stdGrid r u w j i = chartGrid r (stdProfile r u w) j i from rfl]
  have h2 : (chartGrid r (stdProfile r u w) j i : ℚ) = ((w * n * i : ℤ) : ℚ) := by
    rw [this, stdProfile, xyProfile_eval, hj']; push_cast; field_simp; ring
  exact_mod_cast h2

theorem agr_star_col0 (hV : D.Valid) (hA : D.ProfilesAdmissible) (j i : ℤ)
    (hj : (D.r : ℤ) * j = 0) :
    D.starGrid j i = 0 := by
  have ha : (D.a : ℚ) ≠ 0 := by have := agr_a_pos hV; positivity
  have hj' : (D.r : ℚ) * j = 0 := by exact_mod_cast hj
  have := agr_axis hA.2.1 (j := j) (i := i) (Or.inr ⟨0, by
    simp only [starProfile, xyProfile, Profile.vslope]
    rw [show (D.r : ℚ) * (D.b / D.a) * j + 0 = D.b / D.a * (D.r * j) by ring, hj']; simp⟩)
  have h2 : (D.starGrid j i : ℚ) = 0 := by
    rw [starGrid, this, starProfile, xyProfile_eval, hj']; ring
  exact_mod_cast h2

theorem agr_star_col2a (hV : D.Valid) (hA : D.ProfilesAdmissible) (j i : ℤ)
    (hj : (D.r : ℤ) * j = 2 * D.a) : D.starGrid j i = 2 * D.b * i - 1 := by
  have ha : (D.a : ℚ) ≠ 0 := by have := agr_a_pos hV; positivity
  have hj' : (D.r : ℚ) * j = 2 * D.a := by exact_mod_cast hj
  have hsd : ((vUnit D.r : ℕ) : ℤ) ∣ 2 * D.b := by
    rcases hV.r_cases with h | h <;> simp [h, vUnit]
  obtain ⟨m, hm⟩ := hsd
  have := agr_axis hA.2.1 (j := j) (i := i) (Or.inr ⟨m, by
    simp only [starProfile, xyProfile, Profile.vslope]
    have hm' : (2 * D.b : ℚ) = ((vUnit D.r : ℕ) : ℚ) * m := by exact_mod_cast hm
    rw [← hm', show (D.r : ℚ) * (D.b / D.a) * j + 0 = D.b / D.a * (D.r * j) by ring, hj']
    field_simp⟩)
  have h2 : (D.starGrid j i : ℚ) = ((2 * D.b * i - 1 : ℤ) : ℚ) := by
    rw [starGrid, this, starProfile, xyProfile_eval, hj']; push_cast; field_simp; ring
  exact_mod_cast h2

/-! ### The merged pieces -/

/-- The bottom row `[g, c + 2a] × [0, a]`: all `P_k` read as one. -/
def agrB : Piece where
  region := xyBox D.r D.g (D.c + 2 * D.a) 0 D.a
  val j i := stdGrid D.r D.a D.b (j - D.ix D.g) i + D.f * i + D.adjP j i

/-- The strip: the union of the `J_k`, and the overlap rectangle when `q > 0`. -/
def agrJ : Piece where
  region := {p | (2 * D.a + D.g ≤ D.h ∧ (p ∈ xyBox D.r 0 (2 * D.a - D.q) D.g (D.h - D.a) ∨
      p ∈ xyBox D.r D.q (2 * D.a) D.a (D.h - D.g))) ∨ (0 < D.q ∧ p ∈ D.overlapRect)}
  val := D.stripVal

theorem agr_mem_F (j i : ℤ) : (j, i) ∈ D.pieceF.region ↔
    0 ≤ (D.r : ℤ) * j ∧ (D.r : ℤ) * j ≤ D.g ∧ 0 ≤ i ∧ i ≤ D.g := Iff.rfl

theorem agr_mem_B (j i : ℤ) : (j, i) ∈ D.agrB.region ↔
    D.g ≤ (D.r : ℤ) * j ∧ (D.r : ℤ) * j ≤ D.c + 2 * D.a ∧ 0 ≤ i ∧ i ≤ D.a := Iff.rfl

theorem agr_mem_S (j i : ℤ) : (j, i) ∈ D.pieceS.region ↔
    2 * D.a ≤ (D.r : ℤ) * j ∧ (D.r : ℤ) * j ≤ 2 * D.a + D.c ∧ D.a ≤ i ∧ i ≤ D.a + D.c := Iff.rfl

theorem agr_mem_J (j i : ℤ) : (j, i) ∈ D.agrJ.region ↔
    (2 * D.a + D.g ≤ D.h ∧ ((0 ≤ (D.r : ℤ) * j ∧ (D.r : ℤ) * j ≤ 2 * D.a - D.q ∧ D.g ≤ i ∧
      i ≤ D.h - D.a) ∨ (D.q ≤ (D.r : ℤ) * j ∧ (D.r : ℤ) * j ≤ 2 * D.a ∧ D.a ≤ i ∧
      i ≤ D.h - D.g))) ∨
    (0 < D.q ∧ D.q ≤ (D.r : ℤ) * j ∧ (D.r : ℤ) * j ≤ 2 * D.a - D.q ∧ min D.g D.a ≤ i ∧
      i ≤ max D.g D.a) := Iff.rfl

theorem agr_mem_opp (hV : D.Valid) (P : Piece) (j i : ℤ) :
    (j, i) ∈ (D.oppPiece P).region ↔ (D.ix (2 * D.a) - j, D.h - i) ∈ P.region := Iff.rfl

theorem agr_r_opp (hV : D.Valid) (j : ℤ) :
    (D.r : ℤ) * (D.ix (2 * D.a) - j) = 2 * D.a - D.r * j := by
  rw [mul_sub, agr_mul_ix (agr_dvd hV).1]

theorem agr_ix_eq (hV : D.Valid) {x : ℤ} (hx : (D.r : ℤ) ∣ x) (j : ℤ) :
    (D.ix x = j ↔ x = (D.r : ℤ) * j) := by
  have hr : (0 : ℤ) < D.r := by rcases agr_r12 hV with h | h <;> omega
  constructor
  · intro h; rw [← h, agr_mul_ix hx]
  · intro h; rw [h]; unfold ix; exact Int.mul_ediv_cancel_left _ hr.ne'

/-! ### The adjustments vanish away from the two columns -/

/-- The clean points: `q > 0`, or outside the two columns `x = 0, 2`. -/
def agrClean (j : ℤ) : Prop := 0 < D.q ∨ (D.r : ℤ) * j < 0 ∨ 2 < (D.r : ℤ) * j

theorem agr_adj_zero (hV : D.Valid) {j i : ℤ} (hc : D.agrClean j) :
    D.adjF j i = 0 ∧ D.adjP j i = 0 ∧ D.adjJ j i = 0 := by
  obtain ⟨h1, h2, h3, ha, hg, hq0, -⟩ := agr_facts hV
  have hb : ∀ x y : ℤ, (D.r : ℤ) ∣ x → (D.q = 0 → x = 0 ∨ x = 2) → D.q = 0 →
      bump (D.ix x, y) j i = 0 := by
    intro x y hx hx2 hq
    unfold bump; rw [if_neg]; intro h
    rw [Prod.mk.injEq] at h
    have : (D.r : ℤ) * j = x := by rw [h.1, agr_mul_ix hx]
    have := hx2 hq
    unfold agrClean at hc; omega
  have hb0 : D.q = 0 → bump (0, D.h) j i = 0 := by
    intro hq; unfold bump; rw [if_neg]; intro h
    rw [Prod.mk.injEq] at h
    rw [h.1] at hc; unfold agrClean at hc; simp at hc; omega
  have hd := agr_dvd hV
  unfold adjF adjP adjJ
  by_cases hq : D.q = 0
  · have hg' : D.g = 0 ∨ D.g = 2 := by have := hq0 hq; rcases hg with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
    refine ⟨?_, ?_, ?_⟩
    · split_ifs
      · exact hb _ _ hd.2.1 (fun _ => hg') hq
      · rfl
    · split_ifs
      · exact hb _ _ hd.2.1 (fun _ => hg') hq
      · rfl
    · split_ifs
      · rw [hb _ _ hd.2.2.2.2.2 (fun _ => Or.inr rfl) hq, hb0 hq]; rfl
      · rfl
  · simp [hq]

theorem agr_adjF0 (hV : D.Valid) {j i : ℤ} (h : 0 < D.q ∨ (D.r : ℤ) * j ≠ D.g ∨ i ≠ D.g) :
    D.adjF j i = 0 := by
  unfold adjF bump
  split_ifs with h1 h2
  · exfalso; rw [Prod.mk.injEq] at h2
    have : (D.r : ℤ) * j = D.g := by rw [h2.1, agr_mul_ix (agr_dvd hV).2.1]
    omega
  · rfl
  · rfl

theorem agr_adjP0 (hV : D.Valid) {j i : ℤ}
    (h : 0 < D.q ∨ D.g ≠ 0 ∨ (D.r : ℤ) * j ≠ D.g ∨ i ≠ D.a) : D.adjP j i = 0 := by
  obtain ⟨h1, h2, h3, ha, hg, -⟩ := agr_facts hV
  unfold adjP bump
  split_ifs with h4 h5
  · exfalso; rw [Prod.mk.injEq] at h5
    have : (D.r : ℤ) * j = D.g := by rw [h5.1, agr_mul_ix (agr_dvd hV).2.1]
    have hg0 : D.g = D.q := by
      rcases hg with ⟨h6, -⟩ | ⟨-, h6⟩
      · exact absurd h6 h4.2
      · exact h6
    omega
  · rfl
  · rfl

/-! ### The readings on the sides of the pieces -/

theorem agr_vdvd (hV : D.Valid) (w : ℤ) (hw : D.r = 1 → Even w) : ((vUnit D.r : ℕ) : ℤ) ∣ w := by
  rcases hV.r_cases with h | h
  · simp only [h, vUnit]; exact even_iff_two_dvd.mp (hw h)
  · simp [h, vUnit]

theorem agr_f_even (hV : D.Valid) : D.r = 1 → Even D.f := fun h => (hV.chart_one h).2.1

theorem agr_d_even (hV : D.Valid) : D.r = 1 → Even D.d := by
  intro h; obtain ⟨m, hm⟩ := (hV.chart_one h).2.1
  exact ⟨m + D.N * D.b, by simp only [RectData.d, hm]; ring⟩

theorem agr_r_sub (hV : D.Valid) {x : ℤ} (hx : (D.r : ℤ) ∣ x) (j : ℤ) :
    (D.r : ℤ) * (j - D.ix x) = D.r * j - x := by rw [mul_sub, agr_mul_ix hx]

theorem agr_c_pos (hV : D.Valid) : 0 < D.c := by
  obtain ⟨h1, h2, h3, ha, hg, -, -, hNa, hg0, hc, -⟩ := agr_facts hV
  rcases hg with ⟨-, hg⟩ | ⟨-, hg⟩ <;> by_cases h : D.g = 0 <;> have := hg0 <;> omega

section Sides

variable (hV : D.Valid) (hA : D.ProfilesAdmissible)
include hV hA

theorem agr_F_bot (hg : D.g ≠ 0) (j : ℤ) : D.pieceF.val j 0 = 0 := by
  simp only [pieceF, agr_adjF0 hV (Or.inr (Or.inr (Ne.symm hg))), add_zero]
  rw [agr_std_row (hA.2.2.2.2 hg) hg 0 j 0 (by ring)]; ring

theorem agr_F_left (hg : D.g ≠ 0) {j i : ℤ} (hj : (D.r : ℤ) * j = 0) :
    D.pieceF.val j i = 0 := by
  simp only [pieceF, agr_adjF0 hV (Or.inr (Or.inl (by rw [hj]; exact Ne.symm hg))), add_zero]
  rw [agr_std_col (hA.2.2.2.2 hg) hg 0 j i (by rw [hj]; ring) (by simp)]; ring

theorem agr_F_right (hg : D.g ≠ 0) {j i : ℤ} (hc : 0 < D.q ∨ i ≠ D.g)
    (hj : (D.r : ℤ) * j = D.g) : D.pieceF.val j i = D.f * i := by
  simp only [pieceF, agr_adjF0 hV (j := j) (i := i) (by tauto), add_zero]
  rw [agr_std_col (hA.2.2.2.2 hg) hg 1 j i (by rw [hj]; ring)
    (agr_vdvd hV _ (by intro h; simpa using agr_f_even hV h))]; ring

theorem agr_F_top (hg : D.g ≠ 0) {j : ℤ} (hc : 0 < D.q ∨ (D.r : ℤ) * j ≠ D.g) :
    D.pieceF.val j D.g = D.f * (D.r * j) := by
  simp only [pieceF, agr_adjF0 hV (j := j) (i := D.g) (by tauto), add_zero]
  rw [agr_std_row (hA.2.2.2.2 hg) hg 1 j D.g (by ring)]; ring

theorem agr_B_bot (j : ℤ) : D.agrB.val j 0 = 0 := by
  have ha := agr_a_pos hV
  simp only [agrB, agr_adjP0 hV (Or.inr (Or.inr (Or.inr ha.ne))), add_zero]
  rw [agr_std_row hA.2.2.1 ha.ne' 0 _ 0 (by ring)]; ring

theorem agr_B_top {j : ℤ} (hc : 0 < D.q ∨ D.g ≠ 0 ∨ (D.r : ℤ) * j ≠ D.g) :
    D.agrB.val j D.a = D.b * (D.r * j) - 1 := by
  have ha := agr_a_pos hV
  simp only [agrB, agr_adjP0 hV (j := j) (i := D.a) (by tauto), add_zero]
  rw [agr_std_row hA.2.2.1 ha.ne' 1 _ D.a (by ring), agr_r_sub hV (agr_dvd hV).2.1]
  linear_combination -hV.det

theorem agr_B_left {j i : ℤ} (hc : 0 < D.q ∨ D.g ≠ 0 ∨ i ≠ D.a) (hj : (D.r : ℤ) * j = D.g) :
    D.agrB.val j i = D.f * i := by
  have ha := agr_a_pos hV
  simp only [agrB, agr_adjP0 hV (j := j) (i := i) (by tauto), add_zero]
  rw [agr_std_col hA.2.2.1 ha.ne' 0 _ i (by rw [agr_r_sub hV (agr_dvd hV).2.1, hj]; ring)
    (by simp)]; ring

theorem agr_B_right {j i : ℤ} (hj : (D.r : ℤ) * j = D.c + 2 * D.a) :
    D.agrB.val j i = (D.d + 2 * D.b) * i := by
  have ha := agr_a_pos hV
  have hc := agr_c_pos hV
  have hcg : D.g ≤ D.c := by
    obtain ⟨-, -, -, -, -, -, -, hNa, -, hc', -⟩ := agr_facts hV; omega
  simp only [agrB, agr_adjP0 hV (j := j) (i := i) (Or.inr (Or.inr (Or.inl (by rw [hj]; omega)))),
    add_zero]
  rw [agr_std_col hA.2.2.1 ha.ne' (2 * D.N + 2) _ i
    (by rw [agr_r_sub hV (agr_dvd hV).2.1, hj]; simp only [RectData.c]; ring)
    (agr_vdvd hV _ (fun _ => ⟨D.b * (D.N + 1), by ring⟩))]
  simp only [RectData.d]; ring

theorem agr_S_bot (j : ℤ) : D.pieceS.val j D.a = D.b * (D.r * j) - 1 := by
  have hc := agr_c_pos hV
  simp only [pieceS]
  rw [agr_std_row hA.2.2.2.1 hc.ne' 0 _ _ (by ring)]; ring

theorem agr_S_left {j : ℤ} (i : ℤ) (hj : (D.r : ℤ) * j = 2 * D.a) :
    D.pieceS.val j i = 2 * D.b * i - 1 := by
  have hc := agr_c_pos hV
  simp only [pieceS]
  rw [agr_std_col hA.2.2.2.1 hc.ne' 0 _ _ (by rw [agr_r_sub hV (agr_dvd hV).1, hj]; ring)
    (by simp), hj]; ring

theorem agr_S_right {j : ℤ} (i : ℤ) (hj : (D.r : ℤ) * j = 2 * D.a + D.c) :
    D.pieceS.val j i = D.d * (i - D.a) + D.b * (2 * D.a + D.c) + 2 * D.b * (i - D.a) - 1 := by
  have hc := agr_c_pos hV
  simp only [pieceS]
  rw [agr_std_col hA.2.2.2.1 hc.ne' 1 _ _ (by rw [agr_r_sub hV (agr_dvd hV).1, hj]; ring)
    (agr_vdvd hV _ (by intro h; simpa using agr_d_even hV h)), hj]; ring

theorem agr_S_top (j : ℤ) :
    D.pieceS.val j (D.a + D.c) =
      D.d * (D.r * j - 2 * D.a) + D.b * (D.r * j) + 2 * D.b * D.c - 1 := by
  have hc := agr_c_pos hV
  simp only [pieceS]
  rw [agr_std_row hA.2.2.2.1 hc.ne' 1 _ _ (by ring), agr_r_sub hV (agr_dvd hV).1]; ring

end Sides

/-! ### The strip rows and the overlap rectangle (`q > 0`) -/

section Rows

variable (hV : D.Valid) (hR : D.StripRows) (hq : 0 < D.q)
include hV hR hq

theorem agr_J_rowg {j : ℤ} (h0 : 0 ≤ (D.r : ℤ) * j) (h1 : (D.r : ℤ) * j ≤ 2 * D.a) :
    D.agrJ.val j D.g = D.f * (D.r * j) + (if (D.r : ℤ) * j = 2 * D.a then 1 else 0) := by
  simp only [agrJ, stripVal, (agr_adj_zero hV (j := j) (i := D.g) (Or.inl hq)).2.2, add_zero]
  exact ((hR hq).1 j h0 h1).1

theorem agr_J_rowa {j : ℤ} (h0 : 0 ≤ (D.r : ℤ) * j) (h1 : (D.r : ℤ) * j ≤ 2 * D.a) :
    D.agrJ.val j D.a = D.b * (D.r * j) - (if 0 < (D.r : ℤ) * j then 1 else 0) := by
  simp only [agrJ, stripVal, (agr_adj_zero hV (j := j) (i := D.a) (Or.inl hq)).2.2, add_zero]
  exact ((hR hq).1 j h0 h1).2

theorem agr_J_colg {j i : ℤ} (hj : (D.r : ℤ) * j = D.g) (h0 : min D.g D.a ≤ i)
    (h1 : i ≤ max D.g D.a) : D.agrJ.val j i = D.f * i := by
  simp only [agrJ, stripVal, (agr_adj_zero hV (j := j) (i := i) (Or.inl hq)).2.2, add_zero]
  have : j = D.ix D.g := ((agr_ix_eq hV (agr_dvd hV).2.1 j).mpr hj.symm).symm
  rw [this]; exact (hR hq).2 i h0 h1

end Rows

theorem agr_mem_O (j i : ℤ) : (j, i) ∈ D.overlapRect ↔
    D.q ≤ (D.r : ℤ) * j ∧ (D.r : ℤ) * j ≤ 2 * D.a - D.q ∧ min D.g D.a ≤ i ∧ i ≤ max D.g D.a :=
  Iff.rfl

theorem agr_P0_val (j i : ℤ) : (D.pieceP 0).val j i = D.agrB.val j i := by
  simp [pieceP, agrB, uP]

/-- On the overlap rectangle the strip reads the lower standard. -/
theorem agr_overlap (hV : D.Valid) (hA : D.ProfilesAdmissible) (hR : D.StripRows)
    (hO : D.OverlapAffine) (hq : 0 < D.q) {j i : ℤ} (hp : (j, i) ∈ D.overlapRect) :
    (D.one = true → D.agrJ.val j i = D.pieceF.val j i) ∧
      (D.one = false → D.agrJ.val j i = D.agrB.val j i) := by
  obtain ⟨h1, h2, h3, ha, hg, hq0, hz0, hNa, hg0, hc, he, hr⟩ := agr_facts hV
  have hd := agr_dvd hV
  have hJv : ∀ j i, D.agrJ.val j i = D.starGrid j i := by
    intro j i; simp only [agrJ, stripVal, (agr_adj_zero hV (j := j) (i := i) (Or.inl hq)).2.2,
      add_zero]
  have hmq := agr_mul_ix (D := D) hd.2.2.1
  have hmg := agr_mul_ix (D := D) hd.2.1
  have hd2 : (D.r : ℤ) ∣ 2 * D.a - D.q := dvd_sub hd.1 hd.2.2.1
  have hm2 := agr_mul_ix (D := D) hd2
  have hp' := (agr_mem_O j i).mp hp
  constructor
  · intro ho
    have hgz : D.g = D.a + D.z := by rcases hg with ⟨-, h⟩ | ⟨h, -⟩ <;> simp_all
    have hgne : D.g ≠ 0 := by omega
    by_cases hz : D.z = 0
    · have := hz0 hz
      have hi : i = D.g := by omega
      rw [hi, agr_F_top hV hA hgne (Or.inl hq), agr_J_rowg hV hR hq (by omega) (by omega),
        if_neg (by omega)]; ring
    · obtain ⟨α, β, κ, hαβ⟩ := hO (by omega) hq
      have hlow : D.lowerStd = D.pieceF := by simp [lowerStd, ho]
      rw [hlow] at hαβ
      have e1 := hαβ (D.ix D.q, D.g) ((agr_mem_O _ _).mpr (by rw [hmq]; omega))
      have e2 := hαβ (D.ix D.g, D.g) ((agr_mem_O _ _).mpr (by rw [hmg]; omega))
      have e3 := hαβ (D.ix D.g, D.a) ((agr_mem_O _ _).mpr (by rw [hmg]; omega))
      have e := hαβ (j, i) hp
      simp only [hmq, hmg] at e1 e2 e3
      rw [agr_F_top hV hA hgne (Or.inl hq), hmq, ← hJv, agr_J_rowg hV hR hq (by omega) (by omega),
        if_neg (by omega)] at e1
      rw [agr_F_top hV hA hgne (Or.inl hq), hmg, ← hJv, agr_J_rowg hV hR hq (by omega) (by omega),
        if_neg (by omega)] at e2
      rw [agr_F_right hV hA hgne (Or.inl hq) hmg, ← hJv,
        agr_J_colg hV hR hq hmg (by omega) (by omega)] at e3
      simp only [hmq, hmg] at e1 e2 e3
      have hα : α = 0 := by
        have : α * (D.g - D.q) = 0 := by linear_combination e1 - e2
        rcases mul_eq_zero.mp this with h | h
        · exact h
        · omega
      have hβ : β = 0 := by
        have : β * (D.g - D.a) = 0 := by linear_combination e3 - e2
        rcases mul_eq_zero.mp this with h | h
        · exact h
        · omega
      have hκ : κ = 0 := by subst hα hβ; linarith
      rw [hJv]; subst hα hβ hκ; linarith
  · intro ho
    have hgz : D.g = D.q := by rcases hg with ⟨h, -⟩ | ⟨-, h⟩ <;> simp_all
    by_cases hz : D.z = 0
    · have := hz0 hz
      have hX : (D.r : ℤ) * j = D.g := by omega
      have hi : i = D.g := by omega
      rw [hi, agr_B_left hV hA (Or.inl hq) hX, agr_J_rowg hV hR hq (by omega) (by omega),
        if_neg (by omega), hX]; ring
    · obtain ⟨α, β, κ, hαβ⟩ := hO (by omega) hq
      have hlow : D.lowerStd = D.pieceP 0 := by simp [lowerStd, ho]
      rw [hlow] at hαβ
      simp only [agr_P0_val] at hαβ
      have e1 := hαβ (D.ix D.q, D.a) ((agr_mem_O _ _).mpr (by rw [hmq]; omega))
      have e2 := hαβ (D.ix (2 * D.a - D.q), D.a) ((agr_mem_O _ _).mpr (by rw [hm2]; omega))
      have e3 := hαβ (D.ix D.g, D.g) ((agr_mem_O _ _).mpr (by rw [hmg]; omega))
      have e := hαβ (j, i) hp
      simp only [hmq, hm2, hmg] at e1 e2 e3
      rw [agr_B_top hV hA (Or.inl hq), hmq, ← hJv, agr_J_rowa hV hR hq (by omega) (by omega),
        if_pos (by omega)] at e1
      rw [agr_B_top hV hA (Or.inl hq), hm2, ← hJv, agr_J_rowa hV hR hq (by omega) (by omega),
        if_pos (by omega)] at e2
      rw [agr_B_left hV hA (Or.inl hq) hmg, ← hJv,
        agr_J_rowg hV hR hq (by omega) (by omega), if_neg (by omega)] at e3
      simp only [hmq, hm2, hmg] at e1 e2 e3
      have hα : α = 0 := by
        have : α * (2 * D.a - 2 * D.q) = 0 := by linear_combination e1 - e2
        rcases mul_eq_zero.mp this with h | h
        · exact h
        · omega
      have hβ : β = 0 := by
        have : β * (D.a - D.q) = 0 := by subst hα; rw [hgz] at e3; linear_combination e3 - e1
        rcases mul_eq_zero.mp this with h | h
        · exact h
        · omega
      have hκ : κ = 0 := by subst hα hβ; linarith
      rw [hJv]; subst hα hβ hκ; linarith

end RectData

end

end FLatticePaper.Section9.SlopeGrid
