import FLatticePaper.Section9.SlopeGrid.ChartWordNums

/-! # The change of chart (the proof of Lemma 9.3)

The turn `swapW` exchanges the two charts: the chart-one numbers `(z, q, wz, wq, e)` of a word and
the chart-two numbers `(z', q', wz', wq', e')` of its turn satisfy `z' = q`, `q' = 2 z`,
`wq = -2 wz'`, `wq' = -wz`, `e' = e` (`SwapNums`). Hence `a' = h`, `h' = 2 a`, `2 wa' = -wh`,
`wh' = -wa`.

With these relations every native and normalized profile of one chart is the exchanged profile
`Profile.swapChart` of a profile of the other chart, with allowed coefficients and an integral
constant; `gridFun_swapChart` (G2) carries this to the grid functions. This proves the change of
charts for the four tiles (`ChartTwoLinkP/Q/H/J`, the proof of Lemma 9.3) at every word and the passage to the
other chart for the normalized grids (`OtherChartQ/J`, Section 9.4) at every chart word.

The admissibility of the normalized profiles needed on the way comes from the physical profiles
(`admissible_physProfile_of`), the horizontal reflection (normalization for `e = -1`) and the
exchange of charts. -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper FLatticePaper.Farey Tiles.StandardClause
open FLatticePaper.Tiles.Standard (swapW parentsAt_swapW)

/-! ### The tile numbers of a word and of its turn -/

/-- The chart-one numbers `T₁` of a word and the chart-two numbers `T₂` of its turn. -/
structure SwapNums (T₁ T₂ : TileNums) : Prop where
  z_eq : T₂.z = T₁.q
  q_eq : T₂.q = 2 * T₁.z
  wq_eq : T₁.wq = -2 * T₂.wz
  wq_eq' : T₂.wq = -T₁.wz
  e_eq : T₂.e = T₁.e
  e_cases : T₁.e = 1 ∨ T₁.e = -1
  det : T₁.wz * T₁.q - T₁.z * T₁.wq = T₁.e
  a_pos : 0 < T₁.a
  h_pos : 0 < T₁.h

/-- Chart two of the turn of an odd fraction: `(2 n, -(d + n))`. -/
theorem chartPair_two_rotate_odd {F : Fraction} (h : F.Odd) :
    chartPair 2 F.rotate = (2 * (chartPair 1 F).1, -(chartPair 1 F).2) := by
  rw [Fraction.rotate_of_odd h]
  simp only [chartPair, if_neg (show (2 : ℕ) ≠ 1 by decide), ↓reduceIte, Prod.mk.injEq]
  exact ⟨by ring, trivial⟩

/-- Chart two of the turn of an even fraction: `(n, -(d + n) / 2)`. -/
theorem chartPair_two_rotate_even {F : Fraction} (h : F.Even) :
    (chartPair 2 F.rotate).1 = (chartPair 1 F).1 ∧
      2 * (chartPair 2 F.rotate).2 = -(chartPair 1 F).2 := by
  have hp : (F.num + F.den) % 2 = 0 := h
  rw [Fraction.rotate_of_even h]
  simp only [chartPair, if_neg (show (2 : ℕ) ≠ 1 by decide), ↓reduceIte]
  omega

theorem chartSign_swapW (w : Word) : chartSign (swapW w) = chartSign w := by
  rw [chartSign_eq_wordSign, chartSign_eq_wordSign, wordSign_swapW]

/-- The size of the odd child is positive in both charts. -/
private theorem tileNums_a_pos {r : ℕ} (hr : r = 1 ∨ r = 2) (w : Word) : 0 < (tileNums r w).a := by
  rw [tileNums_a]
  have h := (parentsAt_valid w).current_interior .odd
  rcases hr with rfl | rfl <;> simp only [chartOf_one, chartOf_two, Chart.size] <;>
    unfold fracOdd <;> unfold Fraction.Interior at h <;> omega

/-- The size of the even child is positive in both charts. -/
private theorem tileNums_h_pos {r : ℕ} (hr : r = 1 ∨ r = 2) (w : Word) : 0 < (tileNums r w).h := by
  rw [tileNums_h]
  have h := (parentsAt_valid w).current_interior .even
  rcases hr with rfl | rfl <;> simp only [chartOf_one, chartOf_two, Chart.size] <;>
    unfold fracEven <;> unfold Fraction.Interior at h <;> omega

/-- The chart-one slope of the even parent is even. -/
private theorem tileNums_one_wq_even (w : Word) : 2 ∣ (tileNums 1 w).wq := by
  have := (Chart.one.parent_pairs w).2.2
  simpa [tileNums, chartPair_snd, chartOf_one, Chart.s] using this

/-- The chart-two size of the even parent is even. -/
private theorem tileNums_two_q_even (w : Word) : 2 ∣ (tileNums 2 w).q := by
  have := (Chart.two.parent_pairs w).2.1
  simpa [tileNums, chartPair_fst, chartOf_two, Chart.r] using this

/-- The numbers of a word in chart one and of its turn in chart two. -/
theorem swapNums (w : Word) : SwapNums (tileNums 1 w) (tileNums 2 (swapW w)) := by
  have hv := parentsAt_valid w
  have hO := chartPair_two_rotate_even hv.even_parity
  have hE := chartPair_two_rotate_odd hv.odd_parity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, tileNums_a_pos (Or.inl rfl) w,
    tileNums_h_pos (Or.inl rfl) w⟩
  · simp only [tileNums, parentsAt_swapW, Parents.rotate]; exact hO.1
  · simp only [tileNums, parentsAt_swapW, Parents.rotate, hE]
  · simp only [tileNums, parentsAt_swapW, Parents.rotate]; linarith [hO.2]
  · simp only [tileNums, parentsAt_swapW, Parents.rotate, hE]
  · simp only [tileNums, chartSign_swapW]
  · exact chartSign_eq_one_or w
  · exact tileNums_det 1 w

/-- The same relations, read at a chart-two word `w` through `w = swapW (swapW w)`. -/
theorem swapNums' (w : Word) : SwapNums (tileNums 1 (swapW w)) (tileNums 2 w) := by
  have := swapNums (swapW w)
  have h : swapW (swapW w) = w := FLatticePaper.Farey.swapMap_swapMap w
  rwa [h] at this

/-! ### The profiles of one chart as exchanged profiles of the other -/

namespace SwapNums

variable {T₁ T₂ : TileNums} (S : SwapNums T₁ T₂)
include S

theorem a_ne : (T₁.a : ℚ) ≠ 0 := by exact_mod_cast S.a_pos.ne'

theorem h_ne : (T₁.h : ℚ) ≠ 0 := by exact_mod_cast S.h_pos.ne'

theorem a₂ : T₂.a = T₁.h := by
  simp only [TileNums.a, TileNums.h, S.z_eq, S.q_eq]; ring

theorem h₂ : T₂.h = 2 * T₁.a := by
  simp only [TileNums.a, TileNums.h, S.z_eq, S.q_eq]; ring

theorem wa₂ : 2 * T₂.wa = -T₁.wh := by
  have h1 := S.wq_eq; have h2 := S.wq_eq'
  simp only [TileNums.wa, TileNums.wh]; linarith

theorem wh₂ : T₂.wh = -T₁.wa := by
  have h1 := S.wq_eq; have h2 := S.wq_eq'
  simp only [TileNums.wa, TileNums.wh]; linarith

theorem wh₁ : T₁.wh = 2 * (T₁.wz - T₂.wz) := by
  have h1 := S.wq_eq
  simp only [TileNums.wh]; linarith

/-- The rational relations between the numbers, in the form used by `linear_combination`. -/
theorem rels : (T₁.a : ℚ) = T₁.z + T₁.q ∧ (T₁.h : ℚ) = 2 * T₁.z + T₁.q ∧
    (T₁.wa : ℚ) = T₁.wz + T₁.wq ∧ (T₁.wh : ℚ) = 2 * T₁.wz + T₁.wq ∧
    (T₁.wz : ℚ) * T₁.q - T₁.z * T₁.wq = T₁.e ∧ 2 * (T₂.wa : ℚ) = -T₁.wh ∧
    (T₁.e : ℚ) * T₁.e = 1 ∧ (T₁.wq : ℚ) = -2 * T₂.wz := by
  refine ⟨by simp [TileNums.a], by simp [TileNums.h], by simp [TileNums.wa],
    by simp [TileNums.wh], by exact_mod_cast S.det, by exact_mod_cast S.wa₂, ?_,
    by exact_mod_cast S.wq_eq⟩
  rcases S.e_cases with h | h <;> rw [h] <;> norm_num

/-- `P` of chart two from `Q` of chart one (native profiles). -/
theorem nativeP_two : nativeP 2 T₂ = (nativeQ 1 T₁).swapChart T₁.h 0 0 (-T₁.wh) 0 := by
  have ha := S.a_ne; have hh := S.h_ne
  obtain ⟨hA, hH, hWA, hWH, hD, hW2, hE, hWQ⟩ := S.rels
  simp only [nativeP, nativeQ, xyProfile, Profile.swapChart, S.a₂,
    Profile.mk.injEq]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
    linear_combination (1) * hW2
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring

/-- `Q` of chart two from `P` of chart one (native profiles). -/
theorem nativeQ_two : nativeQ 2 T₂ = (nativeP 1 T₁).swapChart T₁.a 0 0 (-T₁.wa) 0 := by
  have ha := S.a_ne; have hh := S.h_ne
  obtain ⟨hA, hH, hWA, hWH, hD, hW2, hE, hWQ⟩ := S.rels
  simp only [nativeP, nativeQ, xyProfile, Profile.swapChart, S.h₂, S.wh₂,
    Profile.mk.injEq]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring

/-- `H` of chart two from `J` of chart one, `e = 1`. -/
theorem nativeH_two_pos (he : T₁.e = 1) :
    nativeH 2 T₂ = (nativeJ 1 T₁).swapChart T₁.a 0 0 (-T₁.wa) 0 := by
  have ha := S.a_ne; have hh := S.h_ne
  obtain ⟨hA, hH, hWA, hWH, hD, hW2, hE, hWQ⟩ := S.rels
  rw [he] at hD; push_cast at hD
  rw [nativeJ, if_pos he]
  simp only [nativeH, xyProfile, Profile.swapChart, S.h₂, S.wh₂,
    Profile.mk.injEq]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring

/-- `H` of chart two from `J` of chart one, `e = -1`. -/
theorem nativeH_two_neg (he : T₁.e = -1) :
    nativeH 2 T₂ = (nativeJ 1 T₁).swapChart T₁.h T₁.q (-T₁.wq) (-T₁.wh)
      (T₁.wh * T₁.q + 1) := by
  have ha := S.a_ne; have hh := S.h_ne
  obtain ⟨hA, hH, hWA, hWH, hD, hW2, hE, hWQ⟩ := S.rels
  rw [he] at hD; push_cast at hD
  rw [nativeJ, if_neg (by rw [he]; decide)]
  simp only [nativeH, xyProfile, Profile.swapChart, S.h₂, S.wh₂,
    Profile.mk.injEq]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
  · field_simp
    linear_combination (2*(T₁.wh : ℚ)) * hA + (-2*(T₁.wa : ℚ)) * hH
      + (-2*(T₁.q : ℚ) - 4*(T₁.z : ℚ)) * hWA + (2*(T₁.q : ℚ)
      + 2*(T₁.z : ℚ)) * hWH + (2) * hD
  · field_simp
    linear_combination ((T₁.wq : ℚ)) * hA + (-(T₁.q : ℚ)) * hWA + (-1) * hD
  · field_simp
    linear_combination (-2*(T₁.q : ℚ)*(T₁.wh : ℚ) - 4) * hA + (2*(T₁.q : ℚ)*(T₁.wa : ℚ) + 2) * hH
      + (2*(T₁.q : ℚ)^2 + 4*(T₁.q : ℚ)*(T₁.z : ℚ)) * hWA
      + (-2*(T₁.q : ℚ)^2 - 2*(T₁.q : ℚ)*(T₁.z : ℚ)) * hWH + (-2*(T₁.q : ℚ)) * hD

/-- `J` of chart two from `H` of chart one, `e = -1`. -/
theorem nativeJ_two_neg (he : T₁.e = -1) :
    nativeJ 2 T₂ = (nativeH 1 T₁).swapChart T₁.a 0 0 (-T₁.wa) 0 := by
  have ha := S.a_ne; have hh := S.h_ne
  obtain ⟨hA, hH, hWA, hWH, hD, hW2, hE, hWQ⟩ := S.rels
  rw [he] at hD; push_cast at hD
  rw [nativeJ, if_neg (by rw [S.e_eq, he]; decide)]
  simp only [nativeH, xyProfile, Profile.swapChart, S.a₂, S.q_eq,
    Profile.mk.injEq]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
    linear_combination (1) * hW2
  · field_simp
    linear_combination (-(T₁.wh : ℚ)) * hA + ((T₁.wa : ℚ)) * hH + ((T₁.q : ℚ)
      + 2*(T₁.z : ℚ)) * hWA + (-(T₁.q : ℚ) - (T₁.z : ℚ)) * hWH + (-1) * hD
  · field_simp
    ring
  · field_simp
    linear_combination (-1) * hA + (1) * hH

/-- `J` of chart two from `H` of chart one, `e = 1`. -/
theorem nativeJ_two_pos (he : T₁.e = 1) :
    nativeJ 2 T₂ = (nativeH 1 T₁).swapChart T₁.h T₁.q (-T₁.wq) (-T₁.wh)
      (T₁.wh * T₁.q - 1) := by
  have ha := S.a_ne; have hh := S.h_ne
  obtain ⟨hA, hH, hWA, hWH, hD, hW2, hE, hWQ⟩ := S.rels
  rw [he] at hD; push_cast at hD
  rw [nativeJ, if_pos (by rw [S.e_eq, he])]
  simp only [nativeH, xyProfile, Profile.swapChart, S.a₂,
    Profile.mk.injEq]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
    linear_combination (1) * hW2
  · field_simp
    ring
  · field_simp
    linear_combination ((T₁.wq : ℚ)) * hH + (-(T₁.q : ℚ)) * hWH + (-2) * hD
  · field_simp
    ring

omit S in
/-- Normalized `H` of chart one is native for `e = 1`. -/
theorem normH_one_pos (he : T₁.e = 1) : normH 1 T₁ = nativeH 1 T₁ := by
  simp only [normH, nativeH, he, Int.cast_one, one_mul]

omit S in
/-- Normalized `J` of chart one is native for `e = 1`. -/
theorem normJ_one_pos (he : T₁.e = 1) : normJ 1 T₁ = nativeJ 1 T₁ := by
  rw [nativeJ, if_pos he]
  simp only [normJ, he, Int.cast_one, one_mul]

/-- Normalized `H` of chart one is the reflected native `H` for `e = -1`. -/
theorem normH_one_neg (he : T₁.e = -1) :
    normH 1 T₁ = (nativeH 1 T₁).hReflect T₁.h (-T₁.wh) 0 0 := by
  have ha := S.a_ne; have hh := S.h_ne
  obtain ⟨hA, hH, hWA, hWH, hD, hW2, hE, hWQ⟩ := S.rels
  simp only [normH, nativeH, he, xyProfile, Profile.hReflect,

    Profile.mk.injEq]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring

/-- Normalized `J` of chart one is the reflected native `J` for `e = -1`. -/
theorem normJ_one_neg (he : T₁.e = -1) :
    normJ 1 T₁ = (nativeJ 1 T₁).hReflect (2 * T₁.a - T₁.q) (T₁.wq - 2 * T₁.wa) 0 0 := by
  have ha := S.a_ne; have hh := S.h_ne
  obtain ⟨hA, hH, hWA, hWH, hD, hW2, hE, hWQ⟩ := S.rels
  rw [he] at hD; push_cast at hD
  rw [nativeJ, if_neg (by rw [he]; decide)]
  simp only [normJ, he, xyProfile, Profile.hReflect,

    Profile.mk.injEq]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
  · field_simp
    linear_combination (-(T₁.wq : ℚ)) * hA + ((T₁.q : ℚ)) * hWA + (1) * hD
  · field_simp
    ring
  · field_simp
    ring

/-- Normalized `P` of chart two from normalized `Q` of chart one. -/
theorem normP_two :
    normP 2 T₂ = (normQ 1 T₁).swapChart T₁.h 0 0 (-(T₁.e * T₁.wh)) 0 := by
  have ha := S.a_ne; have hh := S.h_ne
  obtain ⟨hA, hH, hWA, hWH, hD, hW2, hE, hWQ⟩ := S.rels
  simp only [normP, normQ, xyProfile, Profile.swapChart,
    S.a₂,
    S.e_eq, Profile.mk.injEq]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
    linear_combination ((T₁.e : ℚ)) * hW2
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring

/-- Normalized `Q` of chart one from normalized `P` of chart two. -/
theorem normQ_one :
    normQ 1 T₁ = (normP 2 T₂).swapChart T₁.h 0 0 (T₁.e * T₁.wh) 0 := by
  have ha := S.a_ne; have hh := S.h_ne
  obtain ⟨hA, hH, hWA, hWH, hD, hW2, hE, hWQ⟩ := S.rels
  simp only [normP, normQ, xyProfile, Profile.swapChart,
    S.a₂,
    S.e_eq, Profile.mk.injEq]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
    linear_combination ((T₁.e : ℚ)) * hW2
  · field_simp
    linear_combination (-(T₁.e : ℚ)) * hW2
  · field_simp
    ring
  · field_simp
    ring

/-- Normalized `H` of chart two from normalized `J` of chart one. -/
theorem normH_two :
    normH 2 T₂ = (normJ 1 T₁).swapChart T₁.a 0 0 (-(T₁.e * T₁.wa)) 0 := by
  have ha := S.a_ne; have hh := S.h_ne
  obtain ⟨hA, hH, hWA, hWH, hD, hW2, hE, hWQ⟩ := S.rels
  simp only [normH, normJ, xyProfile, Profile.swapChart,
    S.h₂, S.wh₂,
    S.e_eq, Profile.mk.injEq]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring

/-- Normalized `J` of chart one from normalized `H` of chart two. -/
theorem normJ_one :
    normJ 1 T₁ = (normH 2 T₂).swapChart (2 * T₁.a) T₁.z (T₁.e * T₁.wz) (2 * T₁.e * T₁.wa)
      (-2 * T₁.e * T₁.wa * T₁.z - 1) := by
  have ha := S.a_ne; have hh := S.h_ne
  obtain ⟨hA, hH, hWA, hWH, hD, hW2, hE, hWQ⟩ := S.rels
  simp only [normH, normJ, xyProfile, Profile.swapChart,
    S.h₂, S.wh₂,
    S.e_eq, Profile.mk.injEq]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
  · field_simp
    ring
  · field_simp
    linear_combination (-2*(T₁.e : ℚ)*(T₁.wz : ℚ)) * hA + (2*(T₁.e : ℚ)*(T₁.z : ℚ)) * hWA
      + (-2*(T₁.e : ℚ)) * hD + (-2) * hE
  · field_simp
    ring

/-- Normalized `P` of chart one from normalized `Q` of chart two. -/
theorem normP_one :
    normP 1 T₁ = (normQ 2 T₂).swapChart T₂.h 0 0 (2 * T₁.e * T₁.wa) 0 := by
  have ha := S.a_ne; have hh := S.h_ne
  obtain ⟨hA, hH, hWA, hWH, hD, hW2, hE, hWQ⟩ := S.rels
  simp only [normP, normQ, xyProfile, Profile.swapChart,
    S.h₂, S.wh₂,
    S.e_eq, Profile.mk.injEq]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring

/-- Normalized `Q` of chart two from normalized `P` of chart one. -/
theorem normQ_two :
    normQ 2 T₂ = (normP 1 T₁).swapChart T₁.a 0 0 (-(T₁.e * T₁.wa)) 0 := by
  have ha := S.a_ne; have hh := S.h_ne
  obtain ⟨hA, hH, hWA, hWH, hD, hW2, hE, hWQ⟩ := S.rels
  simp only [normP, normQ, xyProfile, Profile.swapChart,
    S.h₂, S.wh₂,
    S.e_eq, Profile.mk.injEq]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring

/-- Normalized `H` of chart one from normalized `J` of chart two. -/
theorem normH_one :
    normH 1 T₁ = (normJ 2 T₂).swapChart T₂.a 0 0 (T₁.e * T₁.wh) 0 := by
  have ha := S.a_ne; have hh := S.h_ne
  obtain ⟨hA, hH, hWA, hWH, hD, hW2, hE, hWQ⟩ := S.rels
  simp only [normH, normJ, xyProfile, Profile.swapChart,
    S.a₂,
    S.e_eq, Profile.mk.injEq]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
    linear_combination ((T₁.e : ℚ)) * hW2
  · field_simp
    linear_combination (-2*(T₁.e : ℚ)*(T₂.wa : ℚ) - (T₁.e : ℚ)*(T₁.wh : ℚ)) * hH
      + (-(T₁.e : ℚ)*(T₁.q : ℚ) - 2*(T₁.e : ℚ)*(T₁.z : ℚ)) * hW2
  · field_simp
    ring
  · field_simp
    ring

/-- Normalized `J` of chart two from normalized `H` of chart one. -/
theorem normJ_two :
    normJ 2 T₂ = (normH 1 T₁).swapChart T₁.h T₁.q (2 * (T₁.e * T₂.wz)) (-(T₁.e * T₁.wh))
      (T₁.e * T₁.wh * T₁.q - 1) := by
  have ha := S.a_ne; have hh := S.h_ne
  obtain ⟨hA, hH, hWA, hWH, hD, hW2, hE, hWQ⟩ := S.rels
  simp only [normH, normJ, xyProfile, Profile.swapChart,
    S.a₂,
    S.e_eq, Profile.mk.injEq]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
    linear_combination ((T₁.e : ℚ)) * hW2
  · field_simp
    ring
  · field_simp
    linear_combination (-2*(T₁.e : ℚ)*(T₂.wz : ℚ)) * hH + (-(T₁.e : ℚ)*(T₁.q : ℚ)) * hWH
      + (-2*(T₁.e : ℚ)) * hD + (-2) * hE
      + (-(T₁.e : ℚ)*(T₁.q : ℚ) - 2*(T₁.e : ℚ)*(T₁.z : ℚ)) * hWQ
  · field_simp
    ring

end SwapNums

/-! ### Admissibility of the native and normalized profiles -/

/-- A profile `λ j i` without terms of lower degree is admissible in any positive units. -/
private theorem admissible_of_lam {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {L : Profile} (hs : L.sig = 0)
    (ht : L.tau = 0) (hk : L.kap = 0) : Admissible a b L where
  a_pos := ha
  b_pos := hb
  exists_axis := ⟨0, 0, Or.inl ⟨0, by simp [Profile.hslope, ht]⟩⟩
  integral := by
    rintro j i (⟨k, hk'⟩ | ⟨k, hk'⟩)
    · refine ⟨a * k * j, ?_⟩
      simp only [Profile.hslope, ht, add_zero] at hk'
      simp only [Profile.eval, hs, ht, hk]; push_cast
      linear_combination (j : ℚ) * hk'
    · refine ⟨b * k * i, ?_⟩
      simp only [Profile.vslope, hs, add_zero] at hk'
      simp only [Profile.eval, hs, ht, hk]; push_cast
      linear_combination (i : ℚ) * hk'

private theorem admissible_normP (r : ℕ) (hr : 0 < r) (hs : 0 < vUnit r) (T : TileNums) :
    Admissible r (vUnit r) (normP r T) :=
  admissible_of_lam hr hs rfl (by simp [normP, xyProfile]) rfl

private theorem admissible_normQ (r : ℕ) (hr : 0 < r) (hs : 0 < vUnit r) (T : TileNums) :
    Admissible r (vUnit r) (normQ r T) :=
  admissible_of_lam hr hs rfl (by simp [normQ, xyProfile]) rfl

theorem admissible_nativeP_one (w : Word) : Admissible 1 2 (nativeP 1 (tileNums 1 w)) := by
  rw [← physProfile_P]; exact admissible_physProfile_of w .P

theorem admissible_nativeQ_one (w : Word) : Admissible 1 2 (nativeQ 1 (tileNums 1 w)) := by
  rw [← physProfile_Q]; exact admissible_physProfile_of w .Q

theorem admissible_nativeH_one (w : Word) : Admissible 1 2 (nativeH 1 (tileNums 1 w)) := by
  rw [← physProfile_H]; exact admissible_physProfile_of w .H

theorem admissible_nativeJ_one (w : Word) : Admissible 1 2 (nativeJ 1 (tileNums 1 w)) := by
  rw [← physProfile_J]; exact admissible_physProfile_of w .J

/-- Normalized `H` of chart one is admissible. -/
theorem admissible_normH_one (w : Word) : Admissible 1 2 (normH 1 (tileNums 1 w)) := by
  have S := swapNums w
  rcases S.e_cases with he | he
  · rw [SwapNums.normH_one_pos he]; exact admissible_nativeH_one w
  · rw [S.normH_one_neg he]
    refine admissible_hReflect (admissible_nativeH_one w) ?_ (by simp)
    rw [S.wh₁]
    exact Dvd.intro (-((tileNums 1 w).wz - (tileNums 2 (swapW w)).wz)) (by push_cast; ring)

/-- Normalized `J` of chart one is admissible. -/
theorem admissible_normJ_one (w : Word) : Admissible 1 2 (normJ 1 (tileNums 1 w)) := by
  have S := swapNums w
  rcases S.e_cases with he | he
  · rw [SwapNums.normJ_one_pos he]; exact admissible_nativeJ_one w
  · rw [S.normJ_one_neg he]
    refine admissible_hReflect (admissible_nativeJ_one w) ?_ (by simp)
    rw [S.wq_eq]
    exact Dvd.intro (-(tileNums 2 (swapW w)).wz - (tileNums 1 w).wa) (by push_cast; ring)

/-- Normalized `H` of chart two at the turn of a word is admissible. -/
theorem admissible_normH_two (w : Word) :
    Admissible 2 1 (normH 2 (tileNums 2 (swapW w))) := by
  rw [(swapNums w).normH_two]
  exact admissible_swapChart (admissible_normJ_one w) (dvd_zero _) (by simp)

/-- Normalized `J` of chart two is admissible. -/
theorem admissible_normJ_two (w : Word) : Admissible 2 1 (normJ 2 (tileNums 2 w)) := by
  rw [(swapNums' w).normJ_two]
  exact admissible_swapChart (admissible_normH_one (swapW w))
    (Dvd.intro ((tileNums 1 (swapW w)).e * (tileNums 2 w).wz) (by push_cast; ring)) (by simp)

/-! ### Grids under the change of chart -/

/-- From chart one to chart two. -/
theorem chartGrid_two_swapChart {L : Profile} {p q α β K : ℤ} (h : Admissible 1 2 L)
    (hα : (2 : ℤ) ∣ α) :
    chartGrid 2 (L.swapChart p q α β K) = swapGrid (chartGrid 1 L) p q α β K :=
  gridFun_chartTwo h hα

/-- From chart two to chart one. -/
theorem chartGrid_one_swapChart {L : Profile} {p q α β K : ℤ} (h : Admissible 2 1 L)
    (hβ : (2 : ℤ) ∣ β) :
    chartGrid 1 (L.swapChart p q α β K) = swapGrid (chartGrid 2 L) p q α β K :=
  gridFun_swapChart h (by simp) (by exact_mod_cast hβ)

/-! ### The parts `(D_T, V_T)` of the chart-two table -/

/-- The first period of the turn of an odd fraction `(d, n)`: `(d + n, d - n)`. -/
theorem perX_rotate_odd {F : Fraction} (h : F.Odd) :
    perX F.rotate = (F.den + F.num, F.den - F.num) := by
  have hp : (F.num + F.den) % 2 = 1 := h
  rw [perX, Fraction.rotate_of_odd h]
  simp only [Fraction.modifiedDeck, Fraction.periodMultiplicity]
  rw [if_pos (by omega)]
  ext <;> simp

/-- The first period of the turn of a reduced even fraction `(d, n)`: `(d + n, d - n)`. -/
theorem perX_rotate_even {F : Fraction} (h : F.Even) (hr : F.Reduced) :
    perX F.rotate = (F.den + F.num, F.den - F.num) := by
  have hp : (F.num + F.den) % 2 = 0 := h
  have ho : (F.rotate.num + F.rotate.den) % 2 = 1 := Fraction.rotate_odd_of_even h hr
  rw [Fraction.rotate_of_even h] at ho
  rw [perX, Fraction.rotate_of_even h]
  simp only [Fraction.modifiedDeck, Fraction.periodMultiplicity]
  rw [if_neg (by simp only at ho; omega)]
  ext <;> simp <;> omega

/-- The second period of the turn of an even fraction `(d, n)`: `(-n, d)`. -/
theorem perY_rotate_even {F : Fraction} (h : F.Even) : perY F.rotate = (-F.num, F.den) := by
  have hp : (F.num + F.den) % 2 = 0 := h
  rw [perY, Fraction.rotate_of_even h]
  simp only [Fraction.modifiedDeck, Fraction.unmodifiedDeck]
  ext <;> simp <;> omega

section Parts

variable (w : Word)

theorem tileNums_one_z : (tileNums 1 w).z = (parentsAt w).odd.num := by
  simp [tileNums, chartPair]

theorem tileNums_one_q : (tileNums 1 w).q = (parentsAt w).even.num := by
  simp [tileNums, chartPair]

theorem tileNums_one_wz : (tileNums 1 w).wz = (parentsAt w).odd.den + (parentsAt w).odd.num := by
  simp [tileNums, chartPair]

theorem tileNums_one_wq :
    (tileNums 1 w).wq = (parentsAt w).even.den + (parentsAt w).even.num := by
  simp [tileNums, chartPair]

/-- In index coordinates the chart-two transport is `swapGrid` with `p = l(D)/2`, `q = k(V)`,
`α = 2 p(V)`, `β = m(D)`. -/
theorem chartTwoOf_eq (U : ℤ → ℤ → ℤ) (DV : Site × Site) (K : ℤ) :
    chartTwoOf U DV K = swapGrid U ((DV.1.1 - DV.1.2) / 2) (-DV.2.1)
      (2 * ((DV.2.1 - DV.2.2) / 2)) (-DV.1.1) K := by
  simp [chartTwoOf, partL, partK, partP, partM]

/-- `(D_T, V_T)` of `P` at the turn: `D = (wh, wh - 2h)`, `V = 0`. -/
theorem chartTwoPartsP_swapW :
    chartTwoPartsP (swapW w) = (((tileNums 1 w).wh, (tileNums 1 w).wh - 2 * (tileNums 1 w).h),
      (0, 0)) := by
  have hv := parentsAt_valid w
  rw [chartTwoPartsP, ← fracOdd, fracOdd_turn,
    perX_rotate_even (F := fracEven w) hv.current_even_parity (hv.current_reduced .even),
    tileNums_one_wh, tileNums_one_h]
  exact Prod.ext (Prod.ext rfl (by dsimp only; ring)) rfl

/-- `(D_T, V_T)` of `Q` at the turn: `D = (wa, wa - 2a)`, `V = 0`. -/
theorem chartTwoPartsQ_swapW :
    chartTwoPartsQ (swapW w) = (((tileNums 1 w).wa, (tileNums 1 w).wa - 2 * (tileNums 1 w).a),
      (0, 0)) := by
  have hv := parentsAt_valid w
  rw [chartTwoPartsQ, ← fracEven, fracEven_turn,
    perX_rotate_odd (F := fracOdd w) hv.current_odd_parity,
    tileNums_one_wa, tileNums_one_a]
  exact Prod.ext (Prod.ext rfl (by dsimp only; ring)) rfl

/-- The periods `A`, `B`, `R` at the turn in the chart-one numbers of the word. -/
theorem parts_swapW :
    perX (parentsAt (swapW w)).odd =
        ((tileNums 1 w).wq, (tileNums 1 w).wq - 2 * (tileNums 1 w).q) ∧
      perY (parentsAt (swapW w)).odd = (-(tileNums 1 w).q, (tileNums 1 w).wq - (tileNums 1 w).q) ∧
      perX (parentsAt (swapW w)).even =
        ((tileNums 1 w).wz, (tileNums 1 w).wz - 2 * (tileNums 1 w).z) := by
  have hv := parentsAt_valid w
  simp only [parentsAt_swapW, Parents.rotate]
  rw [perX_rotate_even hv.even_parity hv.even_reduced, perY_rotate_even hv.even_parity,
    perX_rotate_odd hv.odd_parity, tileNums_one_wq, tileNums_one_q, tileNums_one_wz,
    tileNums_one_z]
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp <;> ring

end Parts

theorem swapGrid_eq_of {U : ℤ → ℤ → ℤ} {p q α β K p' q' α' β' K' : ℤ} (hp : p = p') (hq : q = q')
    (hα : α = α') (hβ : β = β') (hK : K = K') :
    swapGrid U p q α β K = swapGrid U p' q' α' β' K' := by
  subst hp hq hα hβ hK; rfl

/-! ### The change of charts for the four tiles (the proof of Lemma 9.3) -/

/-- **Change of charts, `P`**: the chart-two odd standard of `swapW w` is the physical even
standard of `w` transported by the chart-two table. -/
theorem chartTwoLinkP (w : Word) : ChartTwoLinkP w := by
  have S := swapNums w
  refine ⟨0, ?_⟩
  rw [chartTwoOf_eq, chartTwoPartsP_swapW, S.nativeP_two,
    chartGrid_two_swapChart (admissible_nativeQ_one w) (dvd_zero _)]
  refine swapGrid_eq_of ?_ ?_ ?_ ?_ rfl <;> dsimp only <;> omega

/-- **Change of charts, `Q`**: the chart-two even standard of `swapW w` is the physical odd
standard of `w` transported. -/
theorem chartTwoLinkQ (w : Word) : ChartTwoLinkQ w := by
  have S := swapNums w
  refine ⟨0, ?_⟩
  rw [chartTwoOf_eq, chartTwoPartsQ_swapW, S.nativeQ_two,
    chartGrid_two_swapChart (admissible_nativeP_one w) (dvd_zero _)]
  refine swapGrid_eq_of ?_ ?_ ?_ ?_ rfl <;> dsimp only <;> omega

/-- **Change of charts, `H`**: the chart-two even alternate of `swapW w` is the physical odd
alternate of `w` transported. -/
theorem chartTwoLinkH (w : Word) : ChartTwoLinkH w := by
  have S := swapNums w
  have hwq := S.wq_eq
  obtain ⟨hA, hB, hR⟩ := parts_swapW w
  have he' : chartSign (swapW w) = (tileNums 1 w).e := chartSign_swapW w
  rcases S.e_cases with he | he
  · refine ⟨0, ?_⟩
    rw [chartTwoOf_eq, S.nativeH_two_pos he,
      chartGrid_two_swapChart (admissible_nativeJ_one w) (dvd_zero _)]
    simp only [chartTwoPartsH, hA, hB, hR, he', he, if_true]
    refine swapGrid_eq_of ?_ ?_ ?_ ?_ rfl
    all_goals (try simp only [TileNums.a, TileNums.wa, Prod.fst_add, Prod.snd_add, Prod.fst_zero,
        Prod.snd_zero])
    all_goals omega
  · refine ⟨(tileNums 1 w).wh * (tileNums 1 w).q + 1, ?_⟩
    rw [chartTwoOf_eq, S.nativeH_two_neg he,
      chartGrid_two_swapChart (admissible_nativeJ_one w)
        (by rw [hwq]; exact ⟨(tileNums 2 (swapW w)).wz, by ring⟩)]
    simp only [chartTwoPartsH, hA, hB, hR, he', he, if_neg (show (-1 : ℤ) ≠ 1 by decide)]
    refine swapGrid_eq_of ?_ ?_ ?_ ?_ rfl
    all_goals (try simp only [TileNums.h, TileNums.wh, two_nsmul, Prod.fst_add,
        Prod.snd_add])
    all_goals omega

/-- **Change of charts, `J`**: the chart-two odd alternate of `swapW w` is the physical even
alternate of `w` transported. -/
theorem chartTwoLinkJ (w : Word) : ChartTwoLinkJ w := by
  have S := swapNums w
  have hwq := S.wq_eq
  obtain ⟨hA, hB, hR⟩ := parts_swapW w
  have he' : chartSign (swapW w) = (tileNums 1 w).e := chartSign_swapW w
  rcases S.e_cases with he | he
  · refine ⟨(tileNums 1 w).wh * (tileNums 1 w).q - 1, ?_⟩
    rw [chartTwoOf_eq, S.nativeJ_two_pos he,
      chartGrid_two_swapChart (admissible_nativeH_one w)
        (by rw [hwq]; exact ⟨(tileNums 2 (swapW w)).wz, by ring⟩)]
    simp only [chartTwoPartsJ, hA, hB, hR, he', he, if_neg (show (1 : ℤ) ≠ -1 by decide)]
    refine swapGrid_eq_of ?_ ?_ ?_ ?_ rfl
    all_goals (try simp only [TileNums.h, TileNums.wh, two_nsmul, Prod.fst_add,
        Prod.snd_add])
    all_goals omega
  · refine ⟨0, ?_⟩
    rw [chartTwoOf_eq, S.nativeJ_two_neg he,
      chartGrid_two_swapChart (admissible_nativeH_one w) (dvd_zero _)]
    simp only [chartTwoPartsJ, hA, hB, hR, he', he, if_true]
    refine swapGrid_eq_of ?_ ?_ ?_ ?_ rfl
    all_goals (try simp only [TileNums.a, TileNums.wa, Prod.fst_add, Prod.snd_add, Prod.fst_zero,
        Prod.snd_zero])
    all_goals omega

/-! ### The other chart for the normalized grids (Section 9.4) -/

/-- **Passing from `Q` to `P` at the other chart**, at every word of chart one or two. -/
theorem otherChartQ_of {r : ℕ} (hr : r = 1 ∨ r = 2) (w : Word) : OtherChartQ r w := by
  rcases hr with rfl | rfl
  · have S := swapNums w
    simp only [OtherChartQ, show otherChart 1 = 2 from rfl]
    by_cases hc : (tileNums 1 w).e = 1
    · simp only [hc, ↓reduceIte]
      refine ⟨(tileNums 1 w).e * (tileNums 1 w).wh, 0, 0, fun j i => ?_⟩
      rw [S.normP_two, chartGrid_two_swapChart (admissible_normQ 1 one_pos two_pos _)
        (dvd_zero _)]
      simp only [swapGrid, sub_zero, sub_sub_cancel]; push_cast; ring
    · simp only [hc, iff_false, not_true_eq_false, ↓reduceIte]
      refine ⟨0, (tileNums 1 w).e * (tileNums 1 w).wh, 0, fun j i => ?_⟩
      rw [S.normQ_one, chartGrid_one_swapChart (admissible_normP 2 two_pos one_pos _)
        (by rw [S.wh₁]; exact ⟨(tileNums 1 w).e * ((tileNums 1 w).wz -
          (tileNums 2 (swapW w)).wz), by ring⟩)]
      simp only [swapGrid, sub_zero, Nat.cast_one, Int.ediv_one]; ring
  · have S := swapNums' w
    simp only [OtherChartQ, show otherChart 2 = 1 from rfl]
    by_cases hc : (2 = 1 ↔ (tileNums 2 w).e = 1)
    · simp only [if_pos hc]
      refine ⟨-((tileNums 1 (swapW w)).e * (tileNums 1 (swapW w)).wa), 0, 0, fun j i => ?_⟩
      rw [S.normP_one, chartGrid_one_swapChart (admissible_normQ 2 two_pos one_pos _)
        ⟨(tileNums 1 (swapW w)).e * (tileNums 1 (swapW w)).wa, by ring⟩]
      simp only [swapGrid, sub_zero, sub_sub_cancel]; push_cast; ring
    · simp only [if_neg hc]
      refine ⟨0, -((tileNums 1 (swapW w)).e * (tileNums 1 (swapW w)).wa), 0, fun j i => ?_⟩
      rw [S.normQ_two, chartGrid_two_swapChart (admissible_normP 1 one_pos two_pos _)
        (dvd_zero _)]
      have h2 : (tileNums 2 w).h / 2 = (tileNums 1 (swapW w)).a := by rw [S.h₂]; omega
      simp only [swapGrid, sub_zero, Nat.cast_ofNat, h2]; ring

/-- **Passing from `J` to `H` at the other chart**, at every word of chart one or two. -/
theorem otherChartJ_of {r : ℕ} (hr : r = 1 ∨ r = 2) (w : Word) : OtherChartJ r w := by
  rcases hr with rfl | rfl
  · have S := swapNums w
    simp only [OtherChartJ, show otherChart 1 = 2 from rfl]
    by_cases hc : (tileNums 1 w).e = 1
    · simp only [hc, ↓reduceIte]
      refine ⟨(tileNums 1 w).e * (tileNums 1 w).wa, 0, 0, fun j i => ?_⟩
      rw [S.normH_two, chartGrid_two_swapChart (admissible_normJ_one w) (dvd_zero _)]
      simp only [swapGrid, sub_zero, sub_sub_cancel]; push_cast; ring
    · simp only [hc, iff_false, not_true_eq_false, ↓reduceIte]
      refine ⟨(tileNums 1 w).e * (tileNums 1 w).wz, 2 * (tileNums 1 w).e * (tileNums 1 w).wa,
        -2 * (tileNums 1 w).e * (tileNums 1 w).wa * (tileNums 1 w).z - 1, fun j i => ?_⟩
      rw [S.normJ_one, chartGrid_one_swapChart (admissible_normH_two w)
        ⟨(tileNums 1 w).e * (tileNums 1 w).wa, by ring⟩]
      simp only [swapGrid, Nat.cast_one, Int.ediv_one]; ring
  · have S := swapNums' w
    simp only [OtherChartJ, show otherChart 2 = 1 from rfl]
    by_cases hc : (2 = 1 ↔ (tileNums 2 w).e = 1)
    · simp only [if_pos hc]
      refine ⟨-((tileNums 1 (swapW w)).e * ((tileNums 1 (swapW w)).wz - (tileNums 2 w).wz)), 0, 0,
        fun j i => ?_⟩
      rw [S.normH_one, chartGrid_one_swapChart (admissible_normJ_two w)
        (by rw [S.wh₁]; exact ⟨(tileNums 1 (swapW w)).e * ((tileNums 1 (swapW w)).wz -
          (tileNums 2 w).wz), by ring⟩)]
      simp only [swapGrid, sub_zero, sub_sub_cancel, S.wh₁]; push_cast; ring
    · simp only [if_neg hc]
      refine ⟨(tileNums 1 (swapW w)).e * (tileNums 2 w).wz,
        -((tileNums 1 (swapW w)).e * (tileNums 1 (swapW w)).wh),
        (tileNums 1 (swapW w)).e * (tileNums 1 (swapW w)).wh * (tileNums 1 (swapW w)).q - 1,
        fun j i => ?_⟩
      rw [S.normJ_two, chartGrid_two_swapChart (admissible_normH_one (swapW w))
        ⟨(tileNums 1 (swapW w)).e * (tileNums 2 w).wz, by ring⟩]
      have h2 : 2 * (tileNums 2 w).a / 2 = (tileNums 1 (swapW w)).h := by rw [S.a₂]; omega
      simp only [swapGrid, Nat.cast_ofNat, h2, S.z_eq]; ring

/-- **Passing from `Q` to `P` at the other chart**, at every chart word. -/
theorem otherChartQ {r : ℕ} {w : Word} (hw : IsChartWord r w) : OtherChartQ r w :=
  otherChartQ_of hw.r_cases w

/-- **Passing from `J` to `H` at the other chart**, at every chart word. -/
theorem otherChartJ {r : ℕ} {w : Word} (hw : IsChartWord r w) : OtherChartJ r w :=
  otherChartJ_of hw.r_cases w

end FLatticePaper.Section9.SlopeGrid
