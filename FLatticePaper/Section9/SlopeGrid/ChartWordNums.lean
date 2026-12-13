import FLatticePaper.Section9.SlopeGrid.ChartInduction
import FLatticePaper.Section9.SlopeGrid.Periods

/-! # The numbers of the chart words (Section 9.4, Section 9.5)

The chart pairs, signs and tile numbers of `ChartDefs` agree with the word arithmetic of
`ChartWords` (`Chart.size`, `Chart.second`, `wordSign`) and the physical profiles of `Periods`.
At a chart word `v δ 3^N` the numbers of the rectangle induction (`rectData`) satisfy
`RectData.Valid` whenever the word is not a base word, and the tile numbers of the chart word are
expressed through `rectData`. The chart words are closed under prefixes and exchanged by the
turn, and every parent of positive size at a nonempty chart word is a child at a proper prefix,
which is again a chart word. -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper FLatticePaper.Farey Tiles.StandardClause

/-! ### Chart pairs and signs in terms of `ChartWords` -/

/-- The chart of `ChartWords` with mesh `r`: chart one for `r = 1`, chart two otherwise. -/
def chartOf (r : ℕ) : Chart := if r = 1 then Chart.one else Chart.two

/-- The chart pair is `(Chart.size, Chart.second)` of the chart of mesh `r`. -/
theorem chartPair_eq (r : ℕ) (F : Fraction) :
    chartPair r F = ((chartOf r).size F, (chartOf r).second F) := by
  unfold chartPair chartOf
  split_ifs <;> rfl

theorem chartPair_fst (r : ℕ) (F : Fraction) : (chartPair r F).1 = (chartOf r).size F := by
  rw [chartPair_eq]

theorem chartPair_snd (r : ℕ) (F : Fraction) : (chartPair r F).2 = (chartOf r).second F := by
  rw [chartPair_eq]

theorem chartOf_one : chartOf 1 = Chart.one := rfl

theorem chartOf_two : chartOf 2 = Chart.two := rfl

/-- The sign of a chart word is the sign `(-1)^{#1}` of the word. -/
theorem chartSign_eq_wordSign (w : Word) : chartSign w = wordSign w :=
  (wordSign_eq_neg_det w).symm

theorem chartSign_sq (w : Word) : chartSign w * chartSign w = 1 := by
  rw [chartSign_eq_wordSign]; exact wordSign_sq w

theorem chartSign_eq_one_or (w : Word) : chartSign w = 1 ∨ chartSign w = -1 := by
  rw [chartSign_eq_wordSign]; exact wordSign_eq_one_or w

/-- The sign of `v δ 3^N` is the sign of `v`, negated for `δ = 1`. -/
theorem chartSign_donorWord (v : Word) (one : Bool) (N : ℕ) :
    chartSign (donorWord v one N) = (if one then -1 else 1) * chartSign v := by
  unfold chartSign
  rw [parentsAt_donorWord_det]
  ring

/-- The tile numbers in terms of the pairs of `ChartWords`. -/
theorem tileNums_eq (r : ℕ) (w : Word) :
    tileNums r w = ⟨(chartOf r).size (parentsAt w).odd, (chartOf r).size (parentsAt w).even,
      (chartOf r).second (parentsAt w).odd, (chartOf r).second (parentsAt w).even,
      wordSign w⟩ := by
  simp only [tileNums, chartPair_eq, chartSign_eq_wordSign]

/-- The size of the odd child of a chart word is the size of its odd child fraction. -/
theorem tileNums_a (r : ℕ) (w : Word) : (tileNums r w).a = (chartOf r).size (fracOdd w) := by
  simp only [TileNums.a, tileNums, chartPair_eq, fracOdd, Parents.current, Chart.size_combine]
  ring

/-- The size of the even child of a chart word is the size of its even child fraction. -/
theorem tileNums_h (r : ℕ) (w : Word) : (tileNums r w).h = (chartOf r).size (fracEven w) := by
  simp only [TileNums.h, tileNums, chartPair_eq, fracEven, Parents.current, Chart.size_combine]
  ring

/-- The chart slope of the odd child is the second entry of the odd child fraction. -/
theorem tileNums_wa (r : ℕ) (w : Word) :
    (tileNums r w).wa = (chartOf r).second (fracOdd w) := by
  simp only [TileNums.wa, tileNums, chartPair_eq, fracOdd, Parents.current, Chart.second_combine]
  ring

/-- The chart slope of the even child is the second entry of the even child fraction. -/
theorem tileNums_wh (r : ℕ) (w : Word) :
    (tileNums r w).wh = (chartOf r).second (fracEven w) := by
  simp only [TileNums.wh, tileNums, chartPair_eq, fracEven, Parents.current,
    Chart.second_combine]
  ring

/-- The parent identity `wz q - z wq = e` of the tile numbers. -/
theorem tileNums_det (r : ℕ) (w : Word) :
    (tileNums r w).wz * (tileNums r w).q - (tileNums r w).z * (tileNums r w).wq =
      (tileNums r w).e := by
  rw [tileNums_eq]
  exact ((chartOf r).parent_pairs w).1

/-! ### Facts on the parents of a word -/

section Frame

variable (v : Word)

theorem odd_num_nonneg : 0 ≤ (parentsAt v).odd.num := (parentsAt_valid v).odd_bounds.2.1

theorem even_num_nonneg : 0 ≤ (parentsAt v).even.num := (parentsAt_valid v).even_bounds.2.1

theorem odd_num_le : (parentsAt v).odd.num ≤ (parentsAt v).odd.den :=
  (parentsAt_valid v).odd_bounds.2.2

theorem even_num_le : (parentsAt v).even.num ≤ (parentsAt v).even.den :=
  (parentsAt_valid v).even_bounds.2.2

theorem odd_parity : ((parentsAt v).odd.num + (parentsAt v).odd.den) % 2 = 1 :=
  (parentsAt_valid v).odd_parity

theorem even_parity' : ((parentsAt v).even.num + (parentsAt v).even.den) % 2 = 0 :=
  (parentsAt_valid v).even_parity

theorem parents_det :
    (parentsAt v).odd.num * (parentsAt v).even.den -
        (parentsAt v).even.num * (parentsAt v).odd.den = 1 ∨
      (parentsAt v).odd.num * (parentsAt v).even.den -
        (parentsAt v).even.num * (parentsAt v).odd.den = -1 :=
  (parentsAt_valid v).unit_det

/-- The even parent has a positive numerator: its chart-one size is positive. -/
theorem even_num_pos : 0 < (parentsAt v).even.num := by
  rcases (even_num_nonneg v).lt_or_eq with h | h
  · exact h
  exfalso
  have hp := even_parity' v
  rw [← h] at hp
  obtain ⟨k, hk⟩ : ∃ k, (parentsAt v).even.den = 2 * k := ⟨(parentsAt v).even.den / 2, by omega⟩
  have hd := parents_det v
  rw [← h, hk] at hd
  have : 2 * ((parentsAt v).odd.num * k) = 1 ∨ 2 * ((parentsAt v).odd.num * k) = -1 := by
    rcases hd with hd | hd
    · left; linear_combination hd
    · right; linear_combination hd
  generalize (parentsAt v).odd.num * k = m at this
  omega

/-- The odd parent has `n < d`: its chart-two size is positive. -/
theorem odd_num_lt : (parentsAt v).odd.num < (parentsAt v).odd.den := by
  have h1 := odd_num_le v
  have h2 := odd_parity v
  omega

/-- If the chart-two size of the even parent vanishes, the word has only the digit `2`. -/
theorem all_two_of_even_size_two_eq_zero :
    Chart.two.size (parentsAt v).even = 0 → ∀ d ∈ v, d = Digit.two := by
  induction v using List.reverseRecOn with
  | nil => intro _ d hd; simp at hd
  | append_singleton u δ ih =>
    intro h
    rw [parentsAt_append_singleton] at h
    have ho := odd_num_lt u
    have he := even_num_le u
    have hf : Chart.two.size (parentsAt u).even =
        (parentsAt u).even.den - (parentsAt u).even.num := rfl
    cases δ
    · change Chart.two.size ((parentsAt u).combine 2 1) = 0 at h
      rw [Chart.size_combine] at h
      have hg : Chart.two.size (parentsAt u).odd =
          (parentsAt u).odd.den - (parentsAt u).odd.num := rfl
      exfalso; omega
    · intro d hd
      rcases List.mem_append.mp hd with hd | hd
      · exact ih h d hd
      · simpa using hd
    · change Chart.two.size ((parentsAt u).combine 2 1) = 0 at h
      rw [Chart.size_combine] at h
      have hg : Chart.two.size (parentsAt u).odd =
          (parentsAt u).odd.den - (parentsAt u).odd.num := rfl
      exfalso; omega

end Frame

/-! ### Chart words -/

theorem IsChartWord.r_cases {r : ℕ} {w : Word} (h : IsChartWord r w) : r = 1 ∨ r = 2 := by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inl h
  · exact Or.inr h

/-- The chart words of chart one are the physical words. -/
theorem isChartWord_one_iff (w : Word) : IsChartWord 1 w ↔ Physical w := by
  unfold IsChartWord Physical
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact h
    · exact absurd h (by decide)
  · intro h
    exact Or.inl ⟨rfl, h⟩

/-- The chart words of chart two: empty or beginning with `1` or `2`. -/
theorem isChartWord_two_iff (w : Word) :
    IsChartWord 2 w ↔ (w = [] ∨ w.head? = some Digit.one ∨ w.head? = some Digit.two) := by
  unfold IsChartWord
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact absurd h (by decide)
    · exact h
  · intro h
    exact Or.inr ⟨rfl, h⟩

/-- The turn of a physical word is a chart word of chart two, and conversely. -/
theorem isChartWord_two_swapW (w : Word) :
    IsChartWord 2 (Tiles.Standard.swapW w) ↔ IsChartWord 1 w := by
  rw [isChartWord_two_iff, isChartWord_one_iff, Physical]
  rcases w with _ | ⟨d, u⟩
  · simp [Tiles.Standard.swapW]
  · cases d <;> simp [Tiles.Standard.swapW, Digit.swapTwoThree]

/-- The turn of a chart word of chart two is a physical word, and conversely. -/
theorem isChartWord_one_swapW (w : Word) :
    IsChartWord 1 (Tiles.Standard.swapW w) ↔ IsChartWord 2 w := by
  rw [isChartWord_two_iff, isChartWord_one_iff, Physical]
  rcases w with _ | ⟨d, u⟩
  · simp [Tiles.Standard.swapW]
  · cases d <;> simp [Tiles.Standard.swapW, Digit.swapTwoThree]

/-- Every prefix of a chart word is a chart word of the same chart. -/
theorem IsChartWord.of_prefix {r : ℕ} {w u : Word} (hw : IsChartWord r w) (hu : u <+: w) :
    IsChartWord r u := by
  rcases u with _ | ⟨d, u⟩
  · rcases hw with ⟨hr, _⟩ | ⟨hr, _⟩
    · exact Or.inl ⟨hr, Or.inl rfl⟩
    · exact Or.inr ⟨hr, Or.inl rfl⟩
  · obtain ⟨t, rfl⟩ := hu
    simpa [IsChartWord] using hw

/-- A nonempty chart word of chart one has a digit other than `2`. -/
theorem IsChartWord.not_all_two {w : Word} (hw : IsChartWord 1 w) (hne : w ≠ []) :
    ¬ ∀ d ∈ w, d = Digit.two := by
  rcases w with _ | ⟨d, u⟩
  · exact absurd rfl hne
  · intro h
    have hd := h d (by simp)
    subst hd
    rcases hw with ⟨_, h1 | h1 | h1⟩ | ⟨h2, _⟩
    · exact absurd h1 (by simp)
    · simp at h1
    · simp at h1
    · exact absurd h2 (by decide)

/-- A nonempty chart word of chart two has a digit other than `3`. -/
theorem IsChartWord.not_all_three {w : Word} (hw : IsChartWord 2 w) (hne : w ≠ []) :
    ¬ ∀ d ∈ w, d = Digit.three := by
  rcases w with _ | ⟨d, u⟩
  · exact absurd rfl hne
  · intro h
    have hd := h d (by simp)
    subst hd
    rcases hw with ⟨h2, _⟩ | ⟨_, h1 | h1 | h1⟩
    · exact absurd h2 (by decide)
    · exact absurd h1 (by simp)
    · simp at h1
    · simp at h1

/-! ### Parents as children of shorter words -/

/-- The odd parent of a word is the root `0/1` (only threes) or the odd child of a proper
prefix. -/
theorem odd_parent_root_or_child (w : Word) :
    ((∀ d ∈ w, d = Digit.three) ∧ (parentsAt w).odd = ⟨0, 1⟩) ∨
      ∃ u, u <+: w ∧ u.length < w.length ∧ (parentsAt w).odd = fracOdd u := by
  induction w using List.reverseRecOn with
  | nil => exact Or.inl ⟨by simp, rfl⟩
  | append_singleton w δ ih =>
    rw [parentsAt_append_singleton]
    cases δ
    · exact Or.inr ⟨w, List.prefix_append _ _, by simp, rfl⟩
    · exact Or.inr ⟨w, List.prefix_append _ _, by simp, rfl⟩
    · rcases ih with ⟨h3, ho⟩ | ⟨u, hu, hl, ho⟩
      · refine Or.inl ⟨?_, ho⟩
        intro d hd
        rcases List.mem_append.mp hd with hd | hd
        · exact h3 d hd
        · simpa using hd
      · exact Or.inr ⟨u, hu.trans (List.prefix_append _ _), by simp; omega, ho⟩

/-- The even parent of a word is the root `1/1` (only twos) or the even child of a proper
prefix. -/
theorem even_parent_root_or_child (w : Word) :
    ((∀ d ∈ w, d = Digit.two) ∧ (parentsAt w).even = ⟨1, 1⟩) ∨
      ∃ u, u <+: w ∧ u.length < w.length ∧ (parentsAt w).even = fracEven u := by
  induction w using List.reverseRecOn with
  | nil => exact Or.inl ⟨by simp, rfl⟩
  | append_singleton w δ ih =>
    rw [parentsAt_append_singleton]
    cases δ
    · exact Or.inr ⟨w, List.prefix_append _ _, by simp, rfl⟩
    · rcases ih with ⟨h2, he⟩ | ⟨u, hu, hl, he⟩
      · refine Or.inl ⟨?_, he⟩
        intro d hd
        rcases List.mem_append.mp hd with hd | hd
        · exact h2 d hd
        · simpa using hd
      · exact Or.inr ⟨u, hu.trans (List.prefix_append _ _), by simp; omega, he⟩
    · exact Or.inr ⟨w, List.prefix_append _ _, by simp, rfl⟩

/-- At a nonempty chart word, an odd parent of positive size is the odd child of a shorter
chart word of the same chart. -/
theorem odd_parent_child {r : ℕ} {w : Word} (hw : IsChartWord r w) (hne : w ≠ [])
    (hpos : 0 < (chartPair r (parentsAt w).odd).1) :
    ∃ u, IsChartWord r u ∧ u.length < w.length ∧ (parentsAt w).odd = fracOdd u := by
  rcases odd_parent_root_or_child w with ⟨h3, ho⟩ | ⟨u, hu, hl, ho⟩
  · exfalso
    rcases hw.r_cases with rfl | rfl
    · rw [chartPair_fst, ho] at hpos
      exact absurd hpos (by decide)
    · exact hw.not_all_three hne h3
  · exact ⟨u, hw.of_prefix hu, hl, ho⟩

/-- At a nonempty chart word, an even parent of positive size is the even child of a shorter
chart word of the same chart. -/
theorem even_parent_child {r : ℕ} {w : Word} (hw : IsChartWord r w) (hne : w ≠ [])
    (hpos : 0 < (chartPair r (parentsAt w).even).1) :
    ∃ u, IsChartWord r u ∧ u.length < w.length ∧ (parentsAt w).even = fracEven u := by
  rcases even_parent_root_or_child w with ⟨h2, he⟩ | ⟨u, hu, hl, he⟩
  · exfalso
    rcases hw.r_cases with rfl | rfl
    · exact hw.not_all_two hne h2
    · rw [chartPair_fst, he] at hpos
      exact absurd hpos (by decide)
  · exact ⟨u, hw.of_prefix hu, hl, he⟩

/-! ### The numbers `rectData` of a chart word `v δ 3^N` -/

section Rect

variable (r : ℕ) (v : Word) (one : Bool) (N eps : ℕ)

/-- The even parent of `v δ 3^N` is `2k` times the odd parent plus `2k ∓ 1` times the even parent
at `v` (`k = N + 1`, sign `-` for `δ = 1`; `k = N`, sign `+` for `δ = 2`). -/
theorem donorWord_even_eq_combine :
    (parentsAt (donorWord v one N)).even =
      (parentsAt v).combine (2 * ((N : ℤ) + if one then 1 else 0))
        (2 * ((N : ℤ) + if one then 1 else 0) + if one then -1 else 1) := by
  rw [parentsAt_donorWord_even]
  cases one <;> apply Fraction.ext <;>
    simp [Parents.combine, Parents.current] <;> ring

@[simp] theorem rectData_r : (rectData r v one N eps).r = r := rfl

@[simp] theorem rectData_one : (rectData r v one N eps).one = one := rfl

@[simp] theorem rectData_N : (rectData r v one N eps).N = N := rfl

@[simp] theorem rectData_eps : (rectData r v one N eps).eps = eps := rfl

theorem rectData_z : (rectData r v one N eps).z = (chartOf r).size (parentsAt v).odd :=
  chartPair_fst _ _

theorem rectData_q : (rectData r v one N eps).q = (chartOf r).size (parentsAt v).even :=
  chartPair_fst _ _

theorem rectData_γ : (rectData r v one N eps).γ =
    chartSign (donorWord v one N) * (chartOf r).second (parentsAt v).odd := by
  simp only [rectData, chartPair_snd]

theorem rectData_φ : (rectData r v one N eps).φ =
    chartSign (donorWord v one N) * (chartOf r).second (parentsAt v).even := by
  simp only [rectData, chartPair_snd]

/-- `b g - a f = 1` at every chart word (`γ q - z φ = e e_v = ∓1` for `δ = 1, 2`). -/
theorem rectData_det : (rectData r v one N eps).b * (rectData r v one N eps).g -
    (rectData r v one N eps).a * (rectData r v one N eps).f = 1 := by
  have hpp := ((chartOf r).parent_pairs v).1
  have he := chartSign_donorWord v one N
  have hsq := chartSign_sq v
  rw [← chartSign_eq_wordSign] at hpp
  simp only [RectData.b, RectData.g, RectData.f, RectData.a, rectData_z, rectData_q,
    rectData_γ, rectData_φ, he, rectData_one]
  cases one
  · simp only [Bool.false_eq_true, ↓reduceIte]
    linear_combination chartSign v * hpp + hsq
  · simp only [↓reduceIte]
    linear_combination chartSign v * hpp + hsq

theorem rectData_z_nonneg : 0 ≤ (rectData r v one N eps).z := by
  rw [rectData_z, chartOf]
  have := odd_num_le v
  have := odd_num_nonneg v
  split_ifs <;> simp only [Chart.size] <;> omega

theorem rectData_q_nonneg : 0 ≤ (rectData r v one N eps).q := by
  rw [rectData_q, chartOf]
  have := even_num_le v
  have := even_num_nonneg v
  split_ifs <;> simp only [Chart.size] <;> omega

/-- Chart one: `b` odd, `f` even, `q > 0`. -/
theorem rectData_chart_one :
    Odd (rectData 1 v one N eps).b ∧ Even (rectData 1 v one N eps).f ∧
      0 < (rectData 1 v one N eps).q := by
  have ho := odd_parity v
  have hev := even_parity' v
  have hq := even_num_pos v
  rcases chartSign_eq_one_or (donorWord v one N) with he | he <;>
  · simp only [RectData.b, RectData.f, rectData_q, rectData_γ, rectData_φ, chartOf_one,
      Chart.size, Chart.second, he, rectData_one]
    refine ⟨Int.odd_iff.mpr (by omega), ?_, hq⟩
    cases one <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact Int.even_iff.mpr (by omega)

/-- Chart two: `a` odd, `q` even, `z > 0`. -/
theorem rectData_chart_two :
    Odd (rectData 2 v one N eps).a ∧ Even (rectData 2 v one N eps).q ∧
      0 < (rectData 2 v one N eps).z := by
  have ho := odd_parity v
  have hev := even_parity' v
  have hz := odd_num_lt v
  simp only [RectData.a, rectData_z, rectData_q, chartOf_two, Chart.size]
  exact ⟨Int.odd_iff.mpr (by omega), Int.even_iff.mpr (by omega), by omega⟩

/-- `z = 0` only in chart one, with `q = 1` (the words `3^k`). -/
theorem rectData_z_zero (hr : r = 1 ∨ r = 2) :
    (rectData r v one N eps).z = 0 → r = 1 ∧ (rectData r v one N eps).q = 1 := by
  intro hz
  rcases hr with rfl | rfl
  · refine ⟨rfl, ?_⟩
    rw [rectData_z, chartOf_one] at hz
    rw [rectData_q, chartOf_one]
    simp only [Chart.size] at hz ⊢
    have hd := parents_det v
    rw [hz] at hd
    have hn := even_num_nonneg v
    have hpos := (parentsAt_valid v).odd_bounds.1
    have hm : (parentsAt v).even.num * (parentsAt v).odd.den = 1 := by
      rcases hd with hd | hd
      · nlinarith
      · linarith
    exact Int.eq_one_of_mul_eq_one_right hn hm
  · exact absurd hz (rectData_chart_two v one N eps).2.2.ne'

/-- `q = 0` only in chart two, with `z = 1` (the words `2^k`). -/
theorem rectData_q_zero (hr : r = 1 ∨ r = 2) :
    (rectData r v one N eps).q = 0 → r = 2 ∧ (rectData r v one N eps).z = 1 := by
  intro hq
  rcases hr with rfl | rfl
  · exact absurd hq (rectData_chart_one v one N eps).2.2.ne'
  · refine ⟨rfl, ?_⟩
    rw [rectData_q, chartOf_two] at hq
    rw [rectData_z, chartOf_two]
    simp only [Chart.size] at hq ⊢
    have hd := parents_det v
    have hn := even_num_nonneg v
    have hlt := odd_num_lt v
    have heq : (parentsAt v).even.den = (parentsAt v).even.num := by omega
    rw [heq] at hd
    have hm : (parentsAt v).even.num * ((parentsAt v).odd.den - (parentsAt v).odd.num) = 1 := by
      have h0 : 0 ≤ (parentsAt v).even.num * ((parentsAt v).odd.den - (parentsAt v).odd.num) :=
        mul_nonneg hn (by omega)
      rcases hd with hd | hd
      · linarith
      · linarith
    exact Int.eq_one_of_mul_eq_one_left (by omega) hm

/-- `g = 0` happens only at the chart-two base words `2^{k+1}` (`δ = 2`, `N = 0`, `v = 2^k`). -/
theorem rectData_g_zero (hr : r = 1 ∨ r = 2) (hb : ¬ Tiles.Standard.IsBase (donorWord v one N)) :
    (rectData r v one N eps).g = 0 → 1 ≤ N := by
  intro hg
  have hdet := rectData_det r v one N eps
  have hz := rectData_z_nonneg r v one N eps
  have hq := rectData_q_nonneg r v one N eps
  cases one
  · simp only [RectData.g, rectData_one, Bool.false_eq_true, ↓reduceIte] at hg
    obtain ⟨rfl, -⟩ := rectData_q_zero r v false N eps hr hg
    rw [rectData_q, chartOf_two] at hg
    have h2 := all_two_of_even_size_two_eq_zero v hg
    by_contra hN
    have hN0 : N = 0 := by omega
    subst hN0
    apply hb
    refine Or.inr (Or.inr ?_)
    intro d hd
    simp only [donorWord, Bool.false_eq_true, ↓reduceIte, List.replicate_zero, List.append_nil,
      List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | hd
    · exact h2 d hd
    · exact hd
  · exfalso
    simp only [RectData.g, RectData.a, rectData_one, ↓reduceIte] at hg
    have hz0 : (rectData r v true N eps).z = 0 := by omega
    have hq0 : (rectData r v true N eps).q = 0 := by omega
    simp only [RectData.g, RectData.a, hz0, hq0, rectData_one, ↓reduceIte] at hdet
    simp at hdet

/-- **The numbers of every nonbase chart word satisfy `RectData.Valid`.** -/
theorem valid_of_not_isBase (hw : IsChartWord r (donorWord v one N))
    (hb : ¬ Tiles.Standard.IsBase (donorWord v one N)) (heps : eps ≤ 1) :
    (rectData r v one N eps).Valid where
  r_cases := hw.r_cases
  eps_le := heps
  z_nonneg := rectData_z_nonneg r v one N eps
  q_nonneg := rectData_q_nonneg r v one N eps
  det := rectData_det r v one N eps
  g_zero := rectData_g_zero r v one N eps hw.r_cases hb
  chart_one := by rintro rfl; exact rectData_chart_one v one N eps
  chart_two := by rintro rfl; exact rectData_chart_two v one N eps
  z_zero := rectData_z_zero r v one N eps hw.r_cases
  q_zero := rectData_q_zero r v one N eps hw.r_cases

end Rect

/-- The corrected `ValidStatement`: the numbers of every nonbase chart word satisfy
`RectData.Valid`. -/
theorem validStatement_of_not_isBase :
    ∀ r v one N, IsChartWord r (donorWord v one N) →
      ¬ Tiles.Standard.IsBase (donorWord v one N) →
        ∀ eps ≤ 1, (rectData r v one N eps).Valid :=
  fun r v one N hw hb eps heps => valid_of_not_isBase r v one N eps hw hb heps

/-- The numbers of every nonbase chart word satisfy `RectData.Valid`. Without the nonbase
hypothesis this fails at the chart-two word `2` (`v = []`, `δ = 2`, `N = 0`, so `g = q = 0`):
see `not_valid_two`. -/
theorem validStatement : ValidStatement := validStatement_of_not_isBase

/-- At the chart-two word `2` the field `g_zero` of `RectData.Valid` fails. -/
theorem not_valid_two : ¬ (rectData 2 [] false 0 0).Valid := by
  intro hv
  have hg : (rectData 2 [] false 0 0).g = 0 := by decide
  exact absurd (hv.g_zero hg) (by decide)

/-! ### The tile numbers of `v δ 3^N` in terms of `rectData` -/

section Donor

variable (r : ℕ) (v : Word) (one : Bool) (N eps : ℕ)

theorem tileNums_e (w : Word) : (tileNums r w).e = chartSign w := rfl

/-- The sign of `v δ 3^N`. -/
theorem tileNums_donorWord_e :
    (tileNums r (donorWord v one N)).e = (if one then -1 else 1) * chartSign v :=
  chartSign_donorWord v one N

/-- The odd parent of `v δ 3^N` has size `a`. -/
theorem tileNums_donorWord_z :
    (tileNums r (donorWord v one N)).z = (rectData r v one N eps).a := by
  simp only [tileNums, chartPair_fst, parentsAt_donorWord_odd, Parents.current,
    Chart.size_combine, RectData.a, rectData_z, rectData_q]
  ring

/-- The even parent of `v δ 3^N` has size `c`. -/
theorem tileNums_donorWord_q :
    (tileNums r (donorWord v one N)).q = (rectData r v one N eps).c := by
  simp only [tileNums, chartPair_fst, donorWord_even_eq_combine, Chart.size_combine,
    RectData.c, RectData.g, RectData.a, rectData_z, rectData_q, rectData_one, rectData_N]
  cases one <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

/-- `b = e w_z`: the signed slope of the odd parent of `v δ 3^N`. -/
theorem rectData_b_eq :
    (rectData r v one N eps).b =
      (tileNums r (donorWord v one N)).e * (tileNums r (donorWord v one N)).wz := by
  simp only [tileNums, chartPair_snd, parentsAt_donorWord_odd, Parents.current,
    Chart.second_combine, RectData.b, rectData_γ, rectData_φ]
  ring

/-- `d = e w_q`: the signed slope of the even parent of `v δ 3^N`. -/
theorem rectData_d_eq :
    (rectData r v one N eps).d =
      (tileNums r (donorWord v one N)).e * (tileNums r (donorWord v one N)).wq := by
  simp only [tileNums, chartPair_snd, donorWord_even_eq_combine, Chart.second_combine,
    RectData.d, RectData.f, RectData.b, rectData_γ, rectData_φ, rectData_one, rectData_N]
  cases one <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

theorem tileNums_donorWord_wz :
    (tileNums r (donorWord v one N)).wz =
      (tileNums r (donorWord v one N)).e * (rectData r v one N eps).b := by
  rw [rectData_b_eq, ← mul_assoc, tileNums_e, chartSign_sq, one_mul]

theorem tileNums_donorWord_wq :
    (tileNums r (donorWord v one N)).wq =
      (tileNums r (donorWord v one N)).e * (rectData r v one N eps).d := by
  rw [rectData_d_eq, ← mul_assoc, tileNums_e, chartSign_sq, one_mul]

/-- The odd child of `v δ 3^N` has size `a + c`, the child size `h` of `ε = 0`. -/
theorem rectData_h_zero :
    (rectData r v one N 0).h = (tileNums r (donorWord v one N)).a := by
  rw [TileNums.a, tileNums_donorWord_z r v one N 0, tileNums_donorWord_q r v one N 0]
  simp only [RectData.h, RectData.t, RectData.c, rectData_N, rectData_eps]
  push_cast
  ring

/-- The even child of `v δ 3^N` has size `2a + c`, the child size `h` of `ε = 1`. -/
theorem rectData_h_one :
    (rectData r v one N 1).h = (tileNums r (donorWord v one N)).h := by
  rw [TileNums.h, tileNums_donorWord_z r v one N 1, tileNums_donorWord_q r v one N 1]
  simp only [RectData.h, RectData.t, RectData.c, rectData_N, rectData_eps]
  push_cast
  ring

/-- The signed slope `ℓ` of `ε = 0` is `e w` of the odd child of `v δ 3^N`. -/
theorem rectData_ell_zero :
    (rectData r v one N 0).ell =
      (tileNums r (donorWord v one N)).e * (tileNums r (donorWord v one N)).wa := by
  rw [TileNums.wa, mul_add, ← rectData_b_eq r v one N 0, ← rectData_d_eq r v one N 0]
  simp only [RectData.ell, RectData.t, RectData.d, rectData_N, rectData_eps]
  push_cast
  ring

/-- The signed slope `ℓ` of `ε = 1` is `e w` of the even child of `v δ 3^N`. -/
theorem rectData_ell_one :
    (rectData r v one N 1).ell =
      (tileNums r (donorWord v one N)).e * (tileNums r (donorWord v one N)).wh := by
  rw [TileNums.wh, mul_add, ← mul_assoc, mul_comm _ (2 : ℤ), mul_assoc,
    ← rectData_b_eq r v one N 1, ← rectData_d_eq r v one N 1]
  simp only [RectData.ell, RectData.t, RectData.d, rectData_N, rectData_eps]
  push_cast
  ring

end Donor

/-! ### The physical profiles are the native profiles of chart one -/

/-- The native profile of a tile type in chart `r`. -/
def nativeOf (r : ℕ) (T : TileNums) : TileType → Profile
  | .P => nativeP r T
  | .Q => nativeQ r T
  | .J => nativeJ r T
  | .H => nativeH r T

section Phys

variable (w : Word)

theorem tileNums_one_a : (tileNums 1 w).a = (fracOdd w).num := tileNums_a 1 w

theorem tileNums_one_h : (tileNums 1 w).h = (fracEven w).num := tileNums_h 1 w

theorem tileNums_one_wa : (tileNums 1 w).wa = (fracOdd w).den + (fracOdd w).num :=
  tileNums_wa 1 w

theorem tileNums_one_wh : (tileNums 1 w).wh = (fracEven w).den + (fracEven w).num :=
  tileNums_wh 1 w

theorem physProfile_P : physProfile w .P = nativeP 1 (tileNums 1 w) := by
  have hn : ((fracOdd w).num : ℚ) ≠ 0 := by exact_mod_cast (frac_num_pos w .P).ne'
  simp only [physProfile, numProfile, nativeP, xyProfile, tileNums_one_a, tileNums_one_wa,
    TileType.frac, sigNum, tauNum, kapNum, Profile.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> field_simp <;> ring

theorem physProfile_Q : physProfile w .Q = nativeQ 1 (tileNums 1 w) := by
  have hn : ((fracEven w).num : ℚ) ≠ 0 := by exact_mod_cast (frac_num_pos w .Q).ne'
  simp only [physProfile, numProfile, nativeQ, xyProfile, tileNums_one_h, tileNums_one_wh,
    TileType.frac, sigNum, tauNum, kapNum, Profile.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> field_simp <;> ring

theorem physProfile_H : physProfile w .H = nativeH 1 (tileNums 1 w) := by
  have hn : ((fracEven w).num : ℚ) ≠ 0 := by exact_mod_cast (frac_num_pos w .H).ne'
  simp only [physProfile, numProfile, nativeH, xyProfile, tileNums_one_h, tileNums_one_wh,
    TileType.frac, sigNum, tauNum, kapNum, Profile.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> field_simp <;> ring

theorem physProfile_J : physProfile w .J = nativeJ 1 (tileNums 1 w) := by
  have hn : ((fracOdd w).num : ℚ) ≠ 0 := by exact_mod_cast (frac_num_pos w .J).ne'
  have hq : (tileNums 1 w).q = (parentsAt w).even.num := by
    simp only [tileNums, chartPair_fst, chartOf_one, Chart.size]
  rcases wordSign_eq_one_or w with he | he
  · have he' : (tileNums 1 w).e = 1 := by rw [tileNums_e, chartSign_eq_wordSign, he]
    simp only [physProfile, numProfile, nativeJ, xyProfile, tileNums_one_a, tileNums_one_wa,
      TileType.frac, sigNum, tauNum, kapNum, Profile.mk.injEq, he, he', ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> field_simp <;> ring
  · have he' : (tileNums 1 w).e = -1 := by rw [tileNums_e, chartSign_eq_wordSign, he]
    have hne : ¬ (tileNums 1 w).e = 1 := by rw [he']; decide
    simp only [physProfile, TileType.frac, sigNum_J_neg he, tauNum_J_neg he, kapNum_J_neg he]
    rw [nativeJ, if_neg hne]
    simp only [numProfile, xyProfile, tileNums_one_a, tileNums_one_wa, Profile.mk.injEq, hq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> field_simp

/-- **The physical profile of a tile type is its native profile in chart one.** -/
theorem physProfile_eq_nativeOf (t : TileType) :
    physProfile w t = nativeOf 1 (tileNums 1 w) t := by
  cases t
  · exact physProfile_P w
  · exact physProfile_Q w
  · exact physProfile_J w
  · exact physProfile_H w

/-- The physical grid of a tile type is the chart-one grid of its native profile. -/
theorem physGrid_eq_chartGrid (t : TileType) :
    physGrid w t = chartGrid 1 (nativeOf 1 (tileNums 1 w) t) := by
  rw [physGrid, physProfile_eq_nativeOf]
  rfl

end Phys

/-! ### Base words among the chart words -/

/-- The turn of a base word is a base word, and conversely. -/
theorem isBase_swapW (w : Word) :
    Tiles.Standard.IsBase (Tiles.Standard.swapW w) ↔ Tiles.Standard.IsBase w := by
  have h3 : ∀ d : Digit, d.swapTwoThree = .three ↔ d = .two := by intro d; cases d <;> decide
  have h2 : ∀ d : Digit, d.swapTwoThree = .two ↔ d = .three := by intro d; cases d <;> decide
  simp only [Tiles.Standard.IsBase, Tiles.Standard.swapW, List.map_eq_nil_iff,
    List.forall_mem_map, h3, h2]
  tauto

theorem donorWord_ne_nil (v : Word) (one : Bool) (N : ℕ) : donorWord v one N ≠ [] := by
  simp [donorWord]

/-- The origin `v` of a chart word `v δ 3^N` is a shorter chart word of the same chart. -/
theorem IsChartWord.origin {r : ℕ} {v : Word} {one : Bool} {N : ℕ}
    (hw : IsChartWord r (donorWord v one N)) :
    IsChartWord r v ∧ v.length < (donorWord v one N).length :=
  ⟨hw.of_prefix (by rw [donorWord, List.append_assoc]; exact List.prefix_append _ _),
    length_origin_lt_donorWord v one N⟩

/-- No chart word `v δ 3^N` of chart one is a base word. -/
theorem not_isBase_of_chart_one {v : Word} {one : Bool} {N : ℕ}
    (hw : IsChartWord 1 (donorWord v one N)) : ¬ Tiles.Standard.IsBase (donorWord v one N) := by
  rintro (h | h | h)
  · exact donorWord_ne_nil v one N h
  · have hδ := h (if one then .one else .two) (by simp [donorWord])
    cases one <;> simp at hδ
  · exact hw.not_all_two (donorWord_ne_nil v one N) h

/-- In chart one the numbers of every chart word `v δ 3^N` satisfy `RectData.Valid`. -/
theorem valid_chart_one {v : Word} {one : Bool} {N eps : ℕ}
    (hw : IsChartWord 1 (donorWord v one N)) (heps : eps ≤ 1) :
    (rectData 1 v one N eps).Valid :=
  valid_of_not_isBase 1 v one N eps hw (not_isBase_of_chart_one hw) heps

end FLatticePaper.Section9.SlopeGrid
