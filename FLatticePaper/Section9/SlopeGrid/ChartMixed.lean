import FLatticePaper.Section9.SlopeGrid.ChartNormalize
import FLatticePaper.Section9.SlopeGrid.ChartChange
import FLatticePaper.Section9.SlopeGrid.ChartReadings

/-! # `C ≥ 3` through the rectangle induction (the proof of Lemma 9.4)

Mixed differences `sqMixed` are unchanged by translations and by added affine functions, and are
negated by a horizontal reflection and by the change of chart. Hence:

* `mixedStatement`: the child's grid has `sign b · C ≥ 3`, since modulo the periods every square
  lies in a piece (coverage), where the child's grid is that piece (rectangle rule).
* `pieceMixedStatement`: every square inside a piece has `sign b · C ≥ 3`. The standards are
  earlier tiles (the parents of the chart word are children of shorter chart words), reflected
  for the negative sign; the strip is the normalized odd alternate of `v` read at the arguments
  of (args); opposites reverse both coordinates. For `q = 0` the two columns read
  `2b - 1, 2b, …, 2b, 2b - 1`.
* `chartMixedStatement`: the native grids of `P` and `H` are the child's grid up to
  normalization, those of `Q` and `J` come from the other chart by the change of chart. -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper FLatticePaper.Farey Tiles.StandardClause

/-! ### Mixed differences under the moves -/

private theorem sqMixed_congr {V W : ℤ → ℤ → ℤ} {j i : ℤ}
    (h : ∀ p ∈ square j i, V p.1 p.2 = W p.1 p.2) : sqMixed V j i = sqMixed W j i := by
  have h1 := h (j, i) (by simp [square])
  have h2 := h (j + 1, i) (by simp [square])
  have h3 := h (j, i + 1) (by simp [square])
  have h4 := h (j + 1, i + 1) (by simp [square])
  simp only [sqMixed] at *
  rw [h1, h2, h3, h4]

private theorem sqMixed_shift {U V : ℤ → ℤ → ℤ} {m n α β K : ℤ}
    (hV : ∀ j i, V j i = U (j - m) (i - n) + α * j + β * i + K) (j i : ℤ) :
    sqMixed V j i = sqMixed U (j - m) (i - n) := by
  simp only [sqMixed, hV]
  rw [show j + 1 - m = j - m + 1 by ring, show i + 1 - n = i - n + 1 by ring]
  ring

private theorem sqMixed_reflect {U V : ℤ → ℤ → ℤ} {m n α β K : ℤ}
    (hV : ∀ j i, V j i = U (m - j) (i - n) + α * j + β * i + K) (j i : ℤ) :
    sqMixed V j i = -sqMixed U (m - j - 1) (i - n) := by
  simp only [sqMixed, hV]
  rw [show m - (j + 1) = m - j - 1 by ring, show m - j - 1 + 1 = m - j by ring,
    show i + 1 - n = i - n + 1 by ring]
  ring

private theorem sqMixed_opp {U V : ℤ → ℤ → ℤ} {m n α β K : ℤ}
    (hV : ∀ j i, V j i = U (m - j) (n - i) + α * j + β * i + K) (j i : ℤ) :
    sqMixed V j i = sqMixed U (m - j - 1) (n - i - 1) := by
  simp only [sqMixed, hV]
  rw [show m - (j + 1) = m - j - 1 by ring, show m - j - 1 + 1 = m - j by ring,
    show n - (i + 1) = n - i - 1 by ring, show n - i - 1 + 1 = n - i by ring]
  ring

private theorem sqMixed_swap {U V : ℤ → ℤ → ℤ} {m n α β K : ℤ}
    (hV : ∀ j i, V j i = U (i - m) (n - j) + α * j + β * i + K) (j i : ℤ) :
    sqMixed V j i = -sqMixed U (i - m) (n - j - 1) := by
  simp only [sqMixed, hV]
  rw [show n - (j + 1) = n - j - 1 by ring, show n - j - 1 + 1 = n - j by ring,
    show i + 1 - m = i - m + 1 by ring]
  ring

private theorem MixedGood.shift {σ : ℤ} {U V : ℤ → ℤ → ℤ} (h : MixedGood σ U) {m n α β K : ℤ}
    (hV : ∀ j i, V j i = U (j - m) (i - n) + α * j + β * i + K) : MixedGood σ V := fun j i => by
  rw [sqMixed_shift hV]; exact h _ _

private theorem MixedGood.reflect {σ : ℤ} {U V : ℤ → ℤ → ℤ} (h : MixedGood σ U)
    {m n α β K : ℤ} (hV : ∀ j i, V j i = U (m - j) (i - n) + α * j + β * i + K) :
    MixedGood (-σ) V := fun j i => by
  rw [sqMixed_reflect hV, neg_mul_neg]; exact h _ _

private theorem MixedGood.unreflect {σ : ℤ} {U V : ℤ → ℤ → ℤ} (h : MixedGood σ V)
    {m n α β K : ℤ} (hV : ∀ j i, V j i = U (m - j) (i - n) + α * j + β * i + K) :
    MixedGood (-σ) U := fun j i => by
  have := h (m - j - 1) (i + n)
  rw [sqMixed_reflect hV, show m - (m - j - 1) - 1 = j by ring, show i + n - n = i by ring]
    at this
  linarith

private theorem MixedGood.swap {σ : ℤ} {U V : ℤ → ℤ → ℤ} (h : MixedGood σ U)
    {m n α β K : ℤ} (hV : ∀ j i, V j i = U (i - m) (n - j) + α * j + β * i + K) :
    MixedGood (-σ) V := fun j i => by
  rw [sqMixed_swap hV, neg_mul_neg]; exact h _ _

private theorem MixedGood.unswap {σ : ℤ} {U V : ℤ → ℤ → ℤ} (h : MixedGood σ V)
    {m n α β K : ℤ} (hV : ∀ j i, V j i = U (i - m) (n - j) + α * j + β * i + K) :
    MixedGood (-σ) U := fun j i => by
  have := h (n - i - 1) (j + m)
  rw [sqMixed_swap hV, show j + m - m = j by ring, show n - (n - i - 1) - 1 = i by ring]
    at this
  linarith

/-- A grid gaining an affine function under a translation has translated mixed differences. -/
private theorem sqMixed_period {V : ℤ → ℤ → ℤ} {n c α β K : ℤ}
    (hV : ∀ j i, V (j + n) (i + c) = V j i + α * i + β * j + K) (j i : ℤ) :
    sqMixed V (j + n) (i + c) = sqMixed V j i := by
  have h1 := hV (j + 1) (i + 1)
  have h2 := hV j (i + 1)
  have h3 := hV (j + 1) i
  have h4 := hV j i
  rw [show j + 1 + n = j + n + 1 by ring, show i + 1 + c = i + c + 1 by ring] at h1
  rw [show i + 1 + c = i + c + 1 by ring] at h2
  rw [show j + 1 + n = j + n + 1 by ring] at h3
  simp only [sqMixed]
  rw [h1, h2, h3, h4]
  ring

/-! ### The child from the pieces -/

namespace RectData

variable {D : RectData}

private theorem Valid.a_pos' (hD : D.Valid) : 0 < D.a := by
  have := hD.z_nonneg; have := hD.q_nonneg
  have hz := hD.z_zero
  unfold RectData.a
  by_cases h : D.z = 0
  · have := (hz h).2; omega
  · omega

private theorem Valid.g_nonneg' (hD : D.Valid) : 0 ≤ D.g := by
  have := hD.z_nonneg; have := hD.q_nonneg
  unfold RectData.g RectData.a; split_ifs <;> omega

private theorem Valid.h_pos' (hD : D.Valid) : 0 < D.h := by
  have := hD.a_pos'; have := hD.g_nonneg'
  unfold RectData.h; positivity

/-- The child's grid at a point moved by multiples of the periods gains an affine function. -/
private theorem Valid.child_period (hD : D.Valid) (k l : ℤ) :
    ∃ α β K : ℤ, ∀ j i, D.childGrid (j + k * D.perJ) (i + l * D.perI) =
      D.childGrid j i + α * i + β * j + K := by
  set mE : ℤ := if D.eps = 0 then 2 else 1 with hmE
  have hh := hD.h_pos'
  -- the horizontal period in `x`-units is `mE h`, exact in index units
  have hX : (D.r : ℤ) * D.perJ = mE * D.h := by
    have hdvd : (D.r : ℤ) ∣ mE * D.h := by
      rcases hD.r_cases with hr | hr
      · rw [hr]; exact one_dvd _
      · rw [hr]
        rcases Nat.lt_or_ge D.eps 1 with he | he
        · have : D.eps = 0 := by omega
          simp only [hmE, this, if_true]; exact dvd_mul_right 2 _
        · have he1 : D.eps = 1 := le_antisymm hD.eps_le he
          have hne : ¬ D.eps = 0 := by omega
          simp only [hmE, hne, if_false, one_mul]
          obtain ⟨hao, hqe, -⟩ := hD.chart_two hr
          have hg : Even D.g := by
            unfold RectData.g; split_ifs
            · unfold RectData.a; obtain ⟨x, hx⟩ := hao; obtain ⟨y, hy⟩ := hqe
              unfold RectData.a at hx; exact ⟨D.z + D.q - y, by omega⟩
            · exact hqe
          obtain ⟨y, hy⟩ := hg
          refine ⟨(D.N + 1) * D.a + y, ?_⟩
          simp only [RectData.h, RectData.t, he1]; push_cast; rw [hy]; ring
    unfold RectData.perJ RectData.ix
    have : (if D.eps = 0 then 2 * D.h else D.h) = mE * D.h := by
      simp only [hmE]; split_ifs <;> ring
    rw [this]; exact Int.mul_ediv_cancel' hdvd
  have hs : ((vUnit D.r : ℕ) : ℤ) ∣ mE * D.ell := by
    rcases hD.r_cases with hr | hr
    · rw [hr]
      rcases Nat.lt_or_ge D.eps 1 with he | he
      · have : D.eps = 0 := by omega
        simp only [hmE, this, if_true]; exact dvd_mul_right _ _
      · have he1 : D.eps = 1 := le_antisymm hD.eps_le he
        have hne : ¬ D.eps = 0 := by omega
        simp only [hmE, hne, if_false, one_mul]
        obtain ⟨-, ⟨y, hy⟩, -⟩ := hD.chart_one hr
        refine ⟨(D.N + 1) * D.b + y, ?_⟩
        simp only [RectData.ell, RectData.t, he1]; push_cast; rw [hy]; norm_num [vUnit]; ring
    · rw [hr]; norm_num [vUnit]
  refine ⟨k * mE * D.ell, D.ell * D.r * l, k * mE * D.ell * l * D.h + l, fun j i => ?_⟩
  have hhq : (D.h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
  have e1 : (D.h : ℚ) * (D.h : ℚ)⁻¹ = 1 := mul_inv_cancel₀ hhq
  have hXq : (D.r : ℚ) * D.perJ = mE * D.h := by exact_mod_cast hX
  have := gridFun_add_period (a := D.r) (b := vUnit D.r) (L := D.childProfile)
    (n := k * D.perJ) (c := l * D.perI) (α := k * mE * D.ell) (β := D.ell * D.r * l)
    (K := k * mE * D.ell * l * D.h + l) hD.admissible_child
    (by rw [show k * mE * D.ell = k * (mE * D.ell) by ring]; exact Dvd.dvd.mul_left hs _)
    (Dvd.dvd.mul_right (dvd_mul_left _ _) _) (fun j i => by
      simp only [RectData.childProfile, xyProfile_eval, RectData.perI]; push_cast
      linear_combination ((D.ell : ℚ) * (D.h : ℚ)⁻¹ * k * (i + l * D.h)) * hXq +
        ((D.ell : ℚ) * D.r * j * l + l + D.ell * k * mE * (i + l * D.h)) * e1) j i
  exact this

end RectData

/-- **`C ≥ 3` for the child** (the proof of Lemma 9.4): modulo the periods every square lies in a piece,
where the child's grid is the piece. -/
theorem mixedStatement : MixedStatement := by
  intro D hD hR hC hPM j i
  obtain ⟨k, l, P, hP, hsq⟩ := hC j i
  obtain ⟨α, β, K, hper⟩ := hD.child_period k l
  rw [← sqMixed_period hper j i, sqMixed_congr (fun p hp => hR P hP p (hsq hp))]
  exact hPM P hP _ _ hsq

/-! ### Signs -/

private theorem chartOrient_one : chartOrient 1 = 1 := rfl

private theorem chartOrient_two : chartOrient 2 = -1 := rfl

/-- `b` (and with it `ℓ`) has the sign `e` of the chart word times the orientation of the
chart. -/
private theorem sign_rect_b {r : ℕ} (hr : r = 1 ∨ r = 2) (v : Word) (one : Bool) (N eps : ℕ) :
    Int.sign (rectData r v one N eps).b = chartSign (donorWord v one N) * chartOrient r := by
  rw [rectData_b_eq]
  obtain ⟨hd, hn, -⟩ := (parentsAt_valid (donorWord v one N)).odd_bounds
  have hwz : (tileNums r (donorWord v one N)).wz =
      (chartOf r).second (parentsAt (donorWord v one N)).odd := chartPair_snd _ _
  rw [hwz, tileNums_e]
  rcases chartSign_eq_one_or (donorWord v one N) with he | he <;> rw [he] <;>
    rcases hr with rfl | rfl <;>
    simp only [chartOf_one, chartOf_two, Chart.second, chartOrient_one, chartOrient_two]
  · rw [one_mul, one_mul]; exact Int.sign_eq_one_of_pos (by omega)
  · rw [one_mul, one_mul]; exact Int.sign_eq_neg_one_of_neg (by omega)
  · rw [neg_one_mul, Int.sign_neg, Int.sign_eq_one_of_pos (by omega)]; rfl
  · rw [neg_one_mul, Int.sign_neg, Int.sign_eq_neg_one_of_neg (by omega)]; rfl

/-! ### The four tiles from the children -/

/-- The native `P` and `H` of a chart word `v δ 3^N` from `C ≥ 3` of its children: undo the
reading at `(x + c, y)` and the normalization. -/
private theorem native_of_child {r : ℕ} {v : Word} {one : Bool} {N : ℕ}
    (hw : IsChartWord r (donorWord v one N)) (hC : ChildMixedAt r (donorWord v one N)) :
    MixedGood (chartOrient r) (chartGrid r (nativeP r (tileNums r (donorWord v one N)))) ∧
      MixedGood (chartOrient r) (chartGrid r (nativeH r (tileNums r (donorWord v one N)))) := by
  have hr := hw.r_cases
  set w := donorWord v one N with hwdef
  set T := tileNums r w with hT
  have he : T.e = 1 ∨ T.e = -1 := chartSign_eq_one_or w
  have hσ : ∀ eps, Int.sign (rectData r v one N eps).b = T.e * chartOrient r :=
    fun eps => sign_rect_b hr v one N eps
  have hneg : T.e = -1 → -(T.e * chartOrient r) = chartOrient r := fun h => by rw [h]; ring
  constructor
  · have h0 : MixedGood (T.e * chartOrient r) (rectData r v one N 0).childGrid := by
      rw [← hσ 0]; exact hC v one N rfl 0 (Nat.zero_le _)
    have hlink : ∀ j i, (rectData r v one N 0).childGrid j i =
        chartGrid r (normP r T) (j + (rectData r v one N 0).ix (rectData r v one N 0).c) i -
          (rectData r v one N 0).d * i := childLinkP v one N hr
    have hnorm : MixedGood (T.e * chartOrient r) (chartGrid r (normP r T)) :=
      h0.shift (m := (rectData r v one N 0).ix (rectData r v one N 0).c) (n := 0) (α := 0)
        (β := (rectData r v one N 0).d) (K := 0) (fun j i => by
          rw [hlink, sub_add_cancel, sub_zero]; ring)
    have hN : chartGrid r (normP r T) = if T.e = 1 then chartGrid r (nativeP r T)
        else hReflectGrid (chartGrid r (nativeP r T)) (lZeroP T / r) (-reflP T) 0 0 :=
      normLinkP hr w
    rcases he with he | he
    · rw [if_pos he] at hN; rw [hN, he, one_mul] at hnorm; exact hnorm
    · rw [if_neg (by omega)] at hN; rw [hN] at hnorm
      have := hnorm.unreflect (m := lZeroP T / r) (n := 0) (α := 0) (β := -reflP T) (K := 0)
        (fun j i => by simp only [hReflectGrid, sub_zero]; ring)
      rwa [hneg he] at this
  · have h1 : MixedGood (T.e * chartOrient r) (rectData r v one N 1).childGrid := by
      rw [← hσ 1]; exact hC v one N rfl 1 le_rfl
    have hlink : (rectData r v one N 1).childGrid = chartGrid r (normH r T) := childLinkH v one N r
    rw [hlink] at h1
    have hN : chartGrid r (normH r T) = if T.e = 1 then chartGrid r (nativeH r T)
        else hReflectGrid (chartGrid r (nativeH r T)) (lZeroQ T / r) (-reflQ T) 0 0 :=
      normLinkH hr w
    rcases he with he | he
    · rw [if_pos he] at hN; rw [hN, he, one_mul] at h1; exact h1
    · rw [if_neg (by omega)] at hN; rw [hN] at h1
      have := h1.unreflect (m := lZeroQ T / r) (n := 0) (α := 0) (β := -reflQ T) (K := 0)
        (fun j i => by simp only [hReflectGrid, sub_zero]; ring)
      rwa [hneg he] at this

/-- A nonbase word is a word `v δ 3^N`. -/
private theorem donor_of_not_base {w : Word} (hb : ¬ Tiles.Standard.IsBase w) :
    ∃ v one N, w = donorWord v one N := by
  rcases Word.eq_threes_or_eq_donorWord w with ⟨k, rfl⟩ | h
  · exact absurd (Or.inr (Or.inl (fun d hd => List.eq_of_mem_replicate hd))) hb
  · exact h

/-- **`C ≥ 3` for the four tiles** (the proof of Lemma 9.4): at a nonbase physical word, `P` and `H`
in each chart from the children, `Q` and `J` from `P` and `H` of the other chart by the change
of chart, which reverses the orientation. -/
theorem chartMixedStatement : ChartMixedStatement := by
  intro w hw hb h1 h2
  have hw2 : IsChartWord 2 (Tiles.Standard.swapW w) := (isChartWord_two_swapW w).2 hw
  have hb2 : ¬ Tiles.Standard.IsBase (Tiles.Standard.swapW w) := fun h => hb ((isBase_swapW w).1 h)
  obtain ⟨v, one, N, hvw⟩ := donor_of_not_base hb
  obtain ⟨v', one', N', hvw'⟩ := donor_of_not_base hb2
  have hA := native_of_child (r := 1) (hvw ▸ hw) (hvw ▸ h1)
  rw [← hvw] at hA
  rw [hvw'] at hw2 h2
  have hB := native_of_child (r := 2) hw2 h2
  rw [← hvw'] at hB
  obtain ⟨P1, H1⟩ := hA
  obtain ⟨P2, H2⟩ := hB
  obtain ⟨KP, hKP⟩ := chartTwoLinkP w
  obtain ⟨KQ, hKQ⟩ := chartTwoLinkQ w
  obtain ⟨KH, hKH⟩ := chartTwoLinkH w
  obtain ⟨KJ, hKJ⟩ := chartTwoLinkJ w
  have P2' := P2
  have H2' := H2
  rw [hKP] at P2'
  rw [hKH] at H2'
  have Q1 := P2'.unswap (fun j i => rfl)
  have J1 := H2'.unswap (fun j i => rfl)
  have Q2 := P1.swap (V := chartTwoOf (chartGrid 1 (nativeP 1 (tileNums 1 w)))
    (chartTwoPartsQ (Tiles.Standard.swapW w)) KQ) (fun j i => rfl)
  have J2 := H1.swap (V := chartTwoOf (chartGrid 1 (nativeH 1 (tileNums 1 w)))
    (chartTwoPartsJ (Tiles.Standard.swapW w)) KJ) (fun j i => rfl)
  rw [← hKQ] at Q2
  rw [← hKJ] at J2
  rw [chartOrient_two, neg_neg, ← chartOrient_one] at Q1 J1
  rw [chartOrient_one, ← chartOrient_two] at Q2 J2
  exact ⟨⟨P1, Q1, J1, H1⟩, ⟨P2, Q2, J2, H2⟩⟩

/-! ### `C ≥ 3` on the pieces from the standards and the strip -/

namespace RectData

variable {D : RectData}

private theorem Valid.c_pos' (hD : D.Valid) : 0 < D.c := by
  have := hD.a_pos'; have := hD.g_nonneg'; have hg := hD.g_zero
  unfold RectData.c
  by_cases h : D.g = 0
  · have h1 := hg h
    have : (1 : ℤ) ≤ D.N := by exact_mod_cast h1
    nlinarith
  · have : 0 ≤ 2 * (D.N : ℤ) * D.a := by positivity
    omega

/-- The numbers for `q = 0`: chart two, `z = a = 1`. -/
private theorem Valid.q_zero_nums (hD : D.Valid) (hq : D.q = 0) :
    D.r = 2 ∧ D.z = 1 ∧ D.a = 1 ∧ D.ix (2 * D.a) = 1 := by
  obtain ⟨hr, hz⟩ := hD.q_zero hq
  have ha : D.a = 1 := by unfold RectData.a; omega
  refine ⟨hr, hz, ha, ?_⟩
  simp only [RectData.ix, hr, ha]; norm_num

/-- For `q = 0` two neighbouring points in boxes inside `0 ≤ x ≤ 2` lie on the columns
`0, 1`. -/
private theorem Valid.col_zero (hD : D.Valid) (hq : D.q = 0) {x0 x1 y0 y1 x0' x1' y0' y1' j i : ℤ}
    (h1 : (j, i) ∈ xyBox D.r x0 x1 y0 y1) (h2 : (j + 1, i) ∈ xyBox D.r x0' x1' y0' y1')
    (hx0 : 0 ≤ x0) (hx1 : x1' ≤ 2) : j = 0 := by
  obtain ⟨hr, -, -, -⟩ := hD.q_zero_nums hq
  simp only [xyBox, Set.mem_setOf_eq, hr] at h1 h2
  push_cast at h1 h2
  omega

private theorem corner₁ {R : Set (ℤ × ℤ)} {j i : ℤ} (h : square j i ⊆ R) : (j, i) ∈ R :=
  h (by simp [square])

private theorem corner₂ {R : Set (ℤ × ℤ)} {j i : ℤ} (h : square j i ⊆ R) : (j + 1, i) ∈ R :=
  h (by simp [square])

private theorem three_le_of_agree {σ : ℤ} {V W : ℤ → ℤ → ℤ} (hW : MixedGood σ W) {j i : ℤ}
    (h : ∀ p ∈ square j i, V p.1 p.2 = W p.1 p.2) : 3 ≤ σ * sqMixed V j i := by
  rw [sqMixed_congr h]; exact hW j i

/-- For `q = 0` the two columns `x = 0, 2` read `2b - 1, 2b, …, 2b, 2b - 1` (and `2b + 1`
outside `[0, h]`). -/
private theorem twoCol_mixed (hb : (Int.sign D.b = 1 ∧ 2 ≤ D.b) ∨ (Int.sign D.b = -1 ∧ D.b ≤ -2))
    (hh : 2 ≤ D.h) (i : ℤ) : 3 ≤ Int.sign D.b * sqMixed D.twoCol 0 i := by
  have key : ∀ k, D.twoCol 1 k - D.twoCol 0 k =
      2 * D.b * k - 1 + (if k = 0 then 1 else 0) - (if k = D.h then 1 else 0) := by
    intro k
    simp only [RectData.twoCol, one_ne_zero, if_false, if_true]
    split_ifs <;> first | omega | (subst_vars; ring)
  have hsq : sqMixed D.twoCol 0 i =
      (D.twoCol 1 (i + 1) - D.twoCol 0 (i + 1)) - (D.twoCol 1 i - D.twoCol 0 i) := by
    simp only [sqMixed, zero_add]; ring
  rw [hsq, key, key]
  rcases hb with ⟨hs, hb⟩ | ⟨hs, hb⟩ <;> rw [hs] <;> split_ifs <;> linarith

/-- `|b| ≥ 2` for `q = 0`, from `C ≥ 3` of `R_{a,b} = R_{1,b}`, whose rows are all axes. -/
private theorem Valid.b_two (hD : D.Valid) (hq : D.q = 0)
    (hab : MixedGood (Int.sign D.b) (stdGrid D.r D.a D.b)) :
    (Int.sign D.b = 1 ∧ 2 ≤ D.b) ∨ (Int.sign D.b = -1 ∧ D.b ≤ -2) := by
  obtain ⟨hr, -, ha, -⟩ := hD.q_zero_nums hq
  have hv : ∀ j i, stdGrid D.r D.a D.b j i = 2 * D.b * j * i := fun j i => by
    rw [hr, ha]
    have := stdGrid_col (r := 2) (Or.inr rfl) 1 D.b j (k := 2 * D.b * j)
      (by norm_num [vUnit]; ring) i
    have h2 : (stdGrid 2 1 D.b j i : ℚ) = ((2 * D.b * j * i : ℤ) : ℚ) := by
      rw [this]; push_cast; ring
    exact_mod_cast h2
  have h00 := hab 0 0
  simp only [sqMixed, hv] at h00
  rcases lt_trichotomy D.b 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h] at h00 ⊢; right; constructor <;> [rfl; linarith]
  · rw [h] at h00; simp at h00
  · rw [Int.sign_eq_one_of_pos h] at h00 ⊢; left; constructor <;> [rfl; linarith]

private theorem Valid.h_two (hD : D.Valid) (hq : D.q = 0) : 2 ≤ D.h := by
  obtain ⟨-, hz, ha, -⟩ := hD.q_zero_nums hq
  have hg := hD.g_zero
  have hg' : D.g = 2 ∨ D.g = 0 := by
    unfold RectData.g; split_ifs
    · left; omega
    · right; exact hq
  simp only [RectData.h, RectData.t, ha, mul_one]
  push_cast
  rcases hg' with h | h
  · rw [h]; omega
  · have := hg h; rw [h]; omega

/-- `C ≥ 3` on a lower piece, away from the two columns when `q = 0`. -/
private theorem Valid.lower_mixed (hD : D.Valid)
    (hab : MixedGood (Int.sign D.b) (stdGrid D.r D.a D.b))
    (hcd : MixedGood (Int.sign D.b) (stdGrid D.r D.c D.d))
    (hgf : D.g ≠ 0 → MixedGood (Int.sign D.b) (stdGrid D.r D.g D.f))
    {P : Piece} (hP : P ∈ D.lowerPieces) {j i : ℤ} (hsq : square j i ⊆ P.region)
    (hj : ¬ (D.q = 0 ∧ j = 0)) : 3 ≤ Int.sign D.b * sqMixed P.val j i := by
  unfold RectData.lowerPieces at hP
  rw [List.mem_append, List.mem_append] at hP
  rcases hP with (hF | hPk) | hS
  · split_ifs at hF with hg0
    · simp at hF
    rw [List.mem_singleton] at hF
    subst hF
    refine three_le_of_agree (hgf hg0) (fun p _ => ?_)
    simp only [RectData.pieceF, RectData.adjF]
    split_ifs with hc
    · exfalso
      obtain ⟨hq, hone⟩ := hc
      obtain ⟨-, hz, ha, -⟩ := hD.q_zero_nums hq
      have hg2 : D.g = 2 := by simp only [RectData.g, hone, if_true]; omega
      have := hD.col_zero hq (corner₁ hsq) (corner₂ hsq) le_rfl hg2.le
      exact hj ⟨hq, this⟩
    · ring
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hPk
    have hW : MixedGood (Int.sign D.b)
        (fun j i => stdGrid D.r D.a D.b (j - D.ix (D.uP k)) i + (D.f + 2 * k * D.b) * i) :=
      hab.shift (m := D.ix (D.uP k)) (n := 0) (α := 0) (β := D.f + 2 * k * D.b) (K := 0)
        (fun j i => by simp only [sub_zero]; ring)
    refine three_le_of_agree hW (fun p _ => ?_)
    simp only [RectData.pieceP, RectData.adjP]
    split_ifs with hk hc
    · exfalso
      obtain ⟨hq, hone⟩ := hc
      subst hk
      obtain ⟨-, -, ha, -⟩ := hD.q_zero_nums hq
      have hg0 : D.g = 0 := by simp only [RectData.g, hone, if_false, Bool.false_eq_true]; exact hq
      have h1 := corner₁ hsq
      have h2 := corner₂ hsq
      simp only [RectData.pieceP, RectData.uP, hg0, ha] at h1 h2
      have := hD.col_zero hq h1 h2 (by simp) (by simp)
      exact hj ⟨hq, this⟩
    · ring
    · ring
  · rw [List.mem_singleton] at hS
    subst hS
    exact hcd.shift (m := D.ix (2 * D.a)) (n := D.a) (α := D.b * D.r) (β := 2 * D.b)
      (K := -(2 * D.b * D.a) - 1) (fun j i => by simp only [RectData.pieceS]; ring) j i

/-- `C ≥ 3` on a strip part, away from the two columns when `q = 0`. -/
private theorem Valid.strip_mixed (hD : D.Valid) (hJ : MixedGood (Int.sign D.b) D.starGrid)
    {k : ℕ} {j i : ℤ} (hsq : square j i ⊆ (D.pieceJ k).region) (hj : ¬ (D.q = 0 ∧ j = 0)) :
    3 ≤ Int.sign D.b * sqMixed (D.pieceJ k).val j i := by
  refine three_le_of_agree hJ (fun p _ => ?_)
  simp only [RectData.pieceJ, RectData.stripVal, RectData.adjJ]
  split_ifs with hc
  · exfalso
    obtain ⟨hq, -⟩ := hc
    obtain ⟨-, -, ha, -⟩ := hD.q_zero_nums hq
    have h1 := corner₁ hsq
    have h2 := corner₂ hsq
    simp only [RectData.pieceJ, RectData.regionJ, Set.mem_union, hq, ha] at h1 h2
    have : j = 0 := by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        exact hD.col_zero hq h1 h2 (by norm_num) (by norm_num)
    exact hj ⟨hq, this⟩
  · ring

/-- `C ≥ 3` on every piece from `C ≥ 3` of the three standards and the strip grid. -/
private theorem Valid.pieceMixed_of (hD : D.Valid)
    (hab : MixedGood (Int.sign D.b) (stdGrid D.r D.a D.b))
    (hcd : MixedGood (Int.sign D.b) (stdGrid D.r D.c D.d))
    (hgf : D.g ≠ 0 → MixedGood (Int.sign D.b) (stdGrid D.r D.g D.f))
    (hJ : MixedGood (Int.sign D.b) D.starGrid) : D.PieceMixed := by
  intro P hP j i hsq
  by_cases hq0 : D.q = 0 ∧ j = 0
  · obtain ⟨hq, rfl⟩ := hq0
    have hcol := hD.stripTwoCol hq P hP
    have hagree : ∀ p ∈ square 0 i, P.val p.1 p.2 = D.twoCol p.1 p.2 := fun p hp => by
      have hp' := hp
      simp only [square, Set.mem_insert_iff, Set.mem_singleton_iff] at hp'
      exact hcol p (hsq hp) (by rcases hp' with rfl | rfl | rfl | rfl <;> simp)
        (by rcases hp' with rfl | rfl | rfl | rfl <;> simp)
    rw [sqMixed_congr hagree]
    exact twoCol_mixed (hD.b_two hq hab) (hD.h_two hq) i
  simp only [RectData.pieces, RectData.stripPieces, List.mem_append, List.mem_map] at hP
  rcases hP with (hP | ⟨Q, hQ, rfl⟩) | ⟨k, -, rfl⟩
  · exact hD.lower_mixed hab hcd hgf hP hsq hq0
  · have hsq' : square (D.ix (2 * D.a) - j - 1) (D.h - i - 1) ⊆ Q.region := by
      intro p hp
      simp only [square, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      have c1 := hsq (show (j + 1, i + 1) ∈ square j i by simp [square])
      have c2 := hsq (show (j, i + 1) ∈ square j i by simp [square])
      have c3 := hsq (show (j + 1, i) ∈ square j i by simp [square])
      have c4 := hsq (show (j, i) ∈ square j i by simp [square])
      simp only [RectData.oppPiece, RectData.oppPt, Set.mem_setOf_eq] at c1 c2 c3 c4
      rcases hp with rfl | rfl | rfl | rfl
      · rw [show D.ix (2 * D.a) - j - 1 = D.ix (2 * D.a) - (j + 1) by ring,
          show D.h - i - 1 = D.h - (i + 1) by ring]; exact c1
      · rw [show D.ix (2 * D.a) - j - 1 + 1 = D.ix (2 * D.a) - j by ring,
          show D.h - i - 1 = D.h - (i + 1) by ring]; exact c2
      · rw [show D.h - i - 1 + 1 = D.h - i by ring,
          show D.ix (2 * D.a) - j - 1 = D.ix (2 * D.a) - (j + 1) by ring]; exact c3
      · rw [show D.ix (2 * D.a) - j - 1 + 1 = D.ix (2 * D.a) - j by ring,
          show D.h - i - 1 + 1 = D.h - i by ring]; exact c4
    have hj' : ¬ (D.q = 0 ∧ D.ix (2 * D.a) - j - 1 = 0) := by
      rintro ⟨hq, h⟩
      obtain ⟨-, -, -, hm⟩ := hD.q_zero_nums hq
      exact hq0 ⟨hq, by omega⟩
    rw [sqMixed_opp (U := Q.val) (m := D.ix (2 * D.a)) (n := D.h) (α := D.ell * D.r)
      (β := 2 * D.b) (K := 1 - 2 * D.b * D.h) (fun j i => by simp only [RectData.oppPiece]; ring)]
    exact hD.lower_mixed hab hcd hgf hQ hsq' hj'
  · exact hD.strip_mixed hJ hsq hq0

end RectData

/-! ### The standards and the strip are earlier tiles -/

/-- Reflecting a standard negates its slope and the orientation. -/
private theorem mixedGood_signedStd {r : ℕ} (hr : r = 1 ∨ r = 2) {σ u W e : ℤ} (hu : u ≠ 0)
    (he : e = 1 ∨ e = -1) (h : MixedGood σ (stdGrid r u W)) :
    MixedGood (e * σ) (stdGrid r u (e * W)) := by
  rcases he with rfl | rfl
  · simpa using h
  · have hR := stdReflect hr (μ := 2) (w := W) hu
      (by rcases hr with rfl | rfl <;> norm_num)
      (by rcases hr with rfl | rfl <;> norm_num [vUnit])
    have := h.reflect (m := 2 * u / r) (n := 0) (α := 0) (β := -(2 * W)) (K := 0)
      (V := stdGrid r u (-W)) (fun j i => by rw [hR j i, sub_zero]; ring)
    simpa using this

/-- An odd parent of positive size at a nonempty chart word is the odd standard of a shorter
chart word. -/
private theorem mixedGood_oddParent {r : ℕ} {w : Word} (hw : IsChartWord r w) (hne : w ≠ [])
    (hpos : 0 < (tileNums r w).z) (hCB : ClaimBelow w.length) :
    MixedGood (chartOrient r) (stdGrid r (tileNums r w).z (tileNums r w).wz) := by
  obtain ⟨u, hu, hl, ho⟩ := odd_parent_child hw hne hpos
  have hP := (hCB r u hu hl).2.1
  have ha : (tileNums r u).a = (tileNums r w).z := by
    rw [tileNums_a, ← ho, ← chartPair_fst]; rfl
  have hwa : (tileNums r u).wa = (tileNums r w).wz := by
    rw [tileNums_wa, ← ho, ← chartPair_snd]; rfl
  simp only [nativeP, ha, hwa] at hP
  exact hP

/-- An even parent of positive size at a nonempty chart word is the even standard of a shorter
chart word. -/
private theorem mixedGood_evenParent {r : ℕ} {w : Word} (hw : IsChartWord r w) (hne : w ≠ [])
    (hpos : 0 < (tileNums r w).q) (hCB : ClaimBelow w.length) :
    MixedGood (chartOrient r) (stdGrid r (tileNums r w).q (tileNums r w).wq) := by
  obtain ⟨u, hu, hl, he⟩ := even_parent_child hw hne hpos
  have hQ := (hCB r u hu hl).2.2.1
  have hh : (tileNums r u).h = (tileNums r w).q := by
    rw [tileNums_h, ← he, ← chartPair_fst]; rfl
  have hwh : (tileNums r u).wh = (tileNums r w).wq := by
    rw [tileNums_wh, ← he, ← chartPair_snd]; rfl
  simp only [nativeQ, hh, hwh] at hQ
  exact hQ

private theorem claimBelow_mono {m n : ℕ} (h : ClaimBelow n) (hmn : m ≤ n) : ClaimBelow m :=
  fun r u hu hl => h r u hu (lt_of_lt_of_le hl hmn)

/-- The strip grid `J_*` is the normalized odd alternate of `v` at the arguments of (args), with
the reflection for `δ = 1`; it has the orientation `sign b`. -/
private theorem mixedGood_star {r : ℕ} (hr : r = 1 ∨ r = 2) (v : Word) (one : Bool) (N eps : ℕ)
    (hJ : MixedGood (chartOrient r) (chartGrid r (nativeJ r (tileNums r v)))) :
    MixedGood (Int.sign (rectData r v one N eps).b) (rectData r v one N eps).starGrid := by
  set Tv := tileNums r v
  have hN : chartGrid r (normJ r Tv) = if Tv.e = 1 then chartGrid r (nativeJ r Tv)
      else hReflectGrid (chartGrid r (nativeJ r Tv)) (lZeroJ Tv / r) (-reflJ Tv) 0 0 :=
    normLinkJ hr v
  have hnorm : MixedGood (Tv.e * chartOrient r) (chartGrid r (normJ r Tv)) := by
    rcases chartSign_eq_one_or v with he | he
    · have he' : Tv.e = 1 := he
      rw [hN, if_pos he', he', one_mul]; exact hJ
    · have he' : Tv.e = -1 := he
      rw [hN, if_neg (by omega), he', neg_one_mul]
      exact hJ.reflect (m := lZeroJ Tv / r) (n := 0) (α := 0) (β := -reflJ Tv) (K := 0)
        (fun j i => by simp only [hReflectGrid, sub_zero]; ring)
  have hargs : ArgsLink r v one N eps := argsLink v one N hr eps
  have hσ := sign_rect_b hr v one N eps
  rw [chartSign_donorWord] at hσ
  rw [hσ]
  cases one
  · simp only [Bool.false_eq_true, if_false, one_mul]
    refine hnorm.shift (m := 0) (n := (rectData r v false N eps).q)
      (α := (rectData r v false N eps).f * r) (β := 0) (K := 0) (fun j i => ?_)
    rw [hargs j i, if_neg (by simp), sub_zero]; ring
  · simp only [if_true]
    have := hnorm.reflect (m := (rectData r v true N eps).ix (2 * (rectData r v true N eps).a))
      (n := (rectData r v true N eps).a) (α := (rectData r v true N eps).b * r)
      (β := 2 * (rectData r v true N eps).b)
      (K := -(2 * (rectData r v true N eps).b * (rectData r v true N eps).a) - 1)
      (V := (rectData r v true N eps).starGrid) (fun j i => by rw [hargs j i, if_pos rfl]; ring)
    rw [show -1 * chartSign v * chartOrient r = -(Tv.e * chartOrient r) by
      rw [show Tv.e = chartSign v from rfl]; ring]
    exact this

/-- **`C ≥ 3` on the pieces** (the proof of Lemma 9.4): from the induction hypothesis below the length of
the chart word, every square inside a piece has mixed difference at least three in the
orientation `sign b`. -/
theorem pieceMixedStatement : PieceMixedStatement := by
  intro r v one N hw hb hCB eps heps
  have hD := valid_of_not_isBase r v one N eps hw hb heps
  have hr := hw.r_cases
  have hne := donorWord_ne_nil v one N
  have hσ := sign_rect_b hr v one N eps
  have he : (tileNums r (donorWord v one N)).e = 1 ∨ (tileNums r (donorWord v one N)).e = -1 :=
    chartSign_eq_one_or _
  refine hD.pieceMixed_of ?_ ?_ ?_ ?_
  · -- `R_{a,b}`: the odd parent of the chart word
    have hz := tileNums_donorWord_z r v one N eps
    have h := mixedGood_oddParent hw hne (by rw [hz]; exact hD.a_pos') hCB
    have := mixedGood_signedStd hr (by rw [hz]; exact hD.a_pos'.ne') he h
    rw [hz, ← rectData_b_eq] at this
    rw [hσ]; exact this
  · -- `R_{c,d}`: the even parent of the chart word
    have hq := tileNums_donorWord_q r v one N eps
    have h := mixedGood_evenParent hw hne (by rw [hq]; exact hD.c_pos') hCB
    have := mixedGood_signedStd hr (by rw [hq]; exact hD.c_pos'.ne') he h
    rw [hq, ← rectData_d_eq] at this
    rw [hσ]; exact this
  · -- `R_{g,f}`: the even parent at `v δ`
    intro hg
    have hpre : donorWord v one 0 <+: donorWord v one N := by
      simp only [donorWord, List.replicate_zero, List.append_nil]; exact List.prefix_append _ _
    have hw0 := hw.of_prefix hpre
    have hlen := hpre.length_le
    have hq := tileNums_donorWord_q r v one 0 eps
    have hc0 : (rectData r v one 0 eps).c = (rectData r v one N eps).g := by
      simp only [RectData.c, rectData_N, Nat.cast_zero, mul_zero, zero_mul, add_zero]; rfl
    have hd0 : (rectData r v one 0 eps).d = (rectData r v one N eps).f := by
      simp only [RectData.d, RectData.f, rectData_γ, rectData_φ, chartSign_donorWord,
        rectData_N, rectData_one, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    have he0 : (tileNums r (donorWord v one 0)).e = (tileNums r (donorWord v one N)).e := by
      rw [tileNums_donorWord_e, tileNums_donorWord_e]
    have hgpos : 0 < (rectData r v one N eps).g := lt_of_le_of_ne hD.g_nonneg' (Ne.symm hg)
    have h := mixedGood_evenParent hw0 (donorWord_ne_nil v one 0)
      (by rw [hq, hc0]; exact hgpos) (claimBelow_mono hCB hlen)
    have := mixedGood_signedStd hr (by rw [hq, hc0]; exact hg) (he0 ▸ he) h
    rw [hq, hc0, ← rectData_d_eq, hd0, he0] at this
    rw [hσ]; exact this
  · -- the strip: the odd alternate of `v`
    obtain ⟨hv, hlv⟩ := hw.origin
    exact mixedGood_star hr v one N eps (hCB r v hv hlv).2.2.2.1

end FLatticePaper.Section9.SlopeGrid
