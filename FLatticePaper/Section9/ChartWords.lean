import FLatticePaper.Farey.EarlierChain
import FLatticePaper.Tiles.StandardClauseA

/-! # Word arithmetic for the two charts

The paper writes a fraction `(d, n)`, denominator first; Lean stores it as `⟨n, d⟩`. This file
records, for every word, the bound `2n ≤ d` at physical words (the empty word and words beginning in
`1` or `3`), the sign `e = (-1)^{#1}` of the parent pair (the negative of `Fraction.det`), the turn
`swapW`, the parent pairs `(u, w)` of the two charts with `vq - zf = e`, and the decomposition
`v δ 3^N` of a word with its parameters `z, q, a, b, g, f, c, d` (`ChartData`). It also names the
four tile types. -/

namespace FLatticePaper.Section9

open Farey Tiles Tiles.Standard Tiles.StandardClause

/-! ## Physical words -/

/-- A physical word: the empty word or a word beginning in `1` or `3`. -/
def Physical (w : Word) : Prop :=
  w = [] ∨ w.head? = some Digit.one ∨ w.head? = some Digit.three

/-- A word is physical or its turn is physical. -/
theorem physical_or_swapW_physical (w : Word) : Physical w ∨ Physical (Standard.swapW w) := by
  rcases w with _ | ⟨d, u⟩
  · exact Or.inl (Or.inl rfl)
  · cases d
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl (Or.inr (Or.inr rfl))

/-- Every prefix of a physical word is physical. -/
theorem Physical.of_prefix {w v : Word} (hw : Physical w) (hv : v <+: w) : Physical v := by
  rcases v with _ | ⟨d, u⟩
  · exact Or.inl rfl
  · obtain ⟨t, rfl⟩ := hv
    simpa [Physical] using hw

/-- The parents at the empty word are `0/1` (odd) and `1/1` (even). -/
theorem parentsAt_nil : parentsAt [] = ⟨⟨0, 1⟩, ⟨1, 1⟩⟩ := rfl

/-- The bound `2n ≤ d` for both parents of a parent pair. -/
def HalfParents (p : Parents) : Prop :=
  2 * p.odd.num ≤ p.odd.den ∧ 2 * p.even.num ≤ p.even.den

theorem HalfParents.current {p : Parents} (h : HalfParents p) (parity : Parity) :
    2 * (p.current parity).num ≤ (p.current parity).den := by
  obtain ⟨h1, h2⟩ := h
  cases parity <;> simp only [Parents.current, Parents.combine] <;> omega

theorem HalfParents.step {p : Parents} (h : HalfParents p) (d : Digit) :
    HalfParents (p.step d) := by
  have hc := h.current
  cases d
  · exact ⟨hc .odd, hc .even⟩
  · exact ⟨hc .odd, h.2⟩
  · exact ⟨h.1, hc .even⟩

theorem HalfParents.walk {p : Parents} (h : HalfParents p) (w : Word) :
    HalfParents (p.walk w) := by
  induction w generalizing p with
  | nil => exact h
  | cons d u ih =>
    rw [Parents.walk_cons]
    exact ih (h.step d)

/-- At a nonempty physical word both parents satisfy `2n ≤ d`. -/
theorem physical_parents_half {w : Word} (hw : Physical w) (hne : w ≠ []) :
    2 * (parentsAt w).odd.num ≤ (parentsAt w).odd.den ∧
      2 * (parentsAt w).even.num ≤ (parentsAt w).even.den := by
  rcases w with _ | ⟨d, u⟩
  · exact absurd rfl hne
  · have hd : d = Digit.one ∨ d = Digit.three := by
      rcases hw with h | h | h
      · exact absurd h hne
      · exact Or.inl (by simpa using h)
      · exact Or.inr (by simpa using h)
    have h0 : HalfParents (root.step d) := by
      rcases hd with rfl | rfl <;> exact ⟨by decide, by decide⟩
    exact h0.walk u

/-- At a physical word both children satisfy `2n ≤ d`. -/
theorem physical_children_half {w : Word} (hw : Physical w) :
    2 * (fracOdd w).num ≤ (fracOdd w).den ∧ 2 * (fracEven w).num ≤ (fracEven w).den := by
  by_cases hne : w = []
  · subst hne
    decide
  · have h : HalfParents (parentsAt w) := physical_parents_half hw hne
    exact ⟨h.current .odd, h.current .even⟩

/-- At every prefix of a physical word both children satisfy `2n ≤ d`. -/
theorem physical_prefix_children_half {w v : Word} (hw : Physical w) (hv : v <+: w) :
    2 * (fracOdd v).num ≤ (fracOdd v).den ∧ 2 * (fracEven v).num ≤ (fracEven v).den :=
  physical_children_half (hw.of_prefix hv)

/-- At every nonempty prefix of a physical word both parents satisfy `2n ≤ d`. -/
theorem physical_prefix_parents_half {w v : Word} (hw : Physical w) (hv : v <+: w)
    (hne : v ≠ []) :
    2 * (parentsAt v).odd.num ≤ (parentsAt v).odd.den ∧
      2 * (parentsAt v).even.num ≤ (parentsAt v).even.den :=
  physical_parents_half (hw.of_prefix hv) hne

/-- `λ ≥ 3`: a child `n/d` of a physical word with `0 < n` has `3n ≤ n + d`. -/
theorem physical_child_three_le {w : Word} (hw : Physical w) {F : Fraction}
    (hF : F = fracOdd w ∨ F = fracEven w) : 3 * F.num ≤ F.num + F.den := by
  have h := physical_children_half hw
  rcases hF with rfl | rfl <;> omega

/-- `λ ≥ 3` over the rationals: a child `n/d` of a physical word with `0 < n` has
`3 ≤ 1 + d/n`. -/
theorem physical_child_three_le_rat {w : Word} (hw : Physical w) {F : Fraction}
    (hF : F = fracOdd w ∨ F = fracEven w) (hpos : 0 < F.num) :
    (3 : ℚ) ≤ 1 + (F.den : ℚ) / F.num := by
  have h := physical_child_three_le hw hF
  have hpos' : (0 : ℚ) < F.num := by exact_mod_cast hpos
  have h' : (2 : ℚ) * F.num ≤ F.den := by exact_mod_cast (by omega : 2 * F.num ≤ F.den)
  have : (2 : ℚ) ≤ F.den / F.num := by rw [le_div_iff₀ hpos']; linarith
  linarith

/-! ## The sign -/

/-- The sign `e = (-1)^{#1}` of a word. -/
def wordSign (w : Word) : ℤ := (-1) ^ w.count Digit.one

/-- The determinant of the parents at the empty word is `-1`. -/
theorem root_det : root.odd.det root.even = -1 := rfl

/-- The determinant of the parents of `w` is `(-1)^{#1} * (-1)`. -/
theorem parentsAt_det (w : Word) :
    (parentsAt w).odd.det (parentsAt w).even = (-1) ^ w.count Digit.one * (-1) := by
  unfold parentsAt
  rw [Parents.det_walk, root_det]

/-- The paper's sign `e` is the negative of the determinant of the parents. -/
theorem wordSign_eq_neg_det (w : Word) :
    wordSign w = -(parentsAt w).odd.det (parentsAt w).even := by
  rw [parentsAt_det, wordSign]
  ring

theorem wordSign_sq (w : Word) : wordSign w * wordSign w = 1 := by
  rw [wordSign, ← pow_add, ← two_mul, pow_mul]
  norm_num

theorem wordSign_eq_one_or (w : Word) : wordSign w = 1 ∨ wordSign w = -1 := by
  rw [wordSign]
  exact neg_one_pow_eq_or ℤ _

/-! ## The turn -/

theorem count_one_map_swapTwoThree (w : Word) :
    (Standard.swapW w).count Digit.one = w.count Digit.one := by
  induction w with
  | nil => rfl
  | cons d u ih =>
    cases d <;> simpa [Standard.swapW, Digit.swapTwoThree, List.count_cons] using ih

/-- The turn preserves the sign. -/
theorem wordSign_swapW (w : Word) : wordSign (Standard.swapW w) = wordSign w := by
  rw [wordSign, wordSign, count_one_map_swapTwoThree]

/-- The turn preserves the determinant of the parents. -/
theorem parentsAt_det_swapW (w : Word) :
    (parentsAt (Standard.swapW w)).odd.det (parentsAt (Standard.swapW w)).even =
      (parentsAt w).odd.det (parentsAt w).even := by
  rw [parentsAt_det, parentsAt_det, count_one_map_swapTwoThree]

/-- The odd child of the turned word is the rotation of the even child. -/
theorem fracOdd_turn (w : Word) : fracOdd (Standard.swapW w) = (fracEven w).rotate := by
  unfold fracOdd fracEven
  rw [parentsAt_swapW]
  exact ((parentsAt_valid w).rotate_current_even).symm

/-- The even child of the turned word is the rotation of the odd child. -/
theorem fracEven_turn (w : Word) : fracEven (Standard.swapW w) = (fracOdd w).rotate := by
  unfold fracOdd fracEven
  rw [parentsAt_swapW]
  exact ((parentsAt_valid w).rotate_current_odd).symm

/-! ## The two charts and their parent pairs -/

/-- The chart `r = 1` (at the physical word) or `r = 2` (at its turn). -/
inductive Chart
  | one | two
  deriving DecidableEq, Repr

/-- The mesh `r` of a chart. -/
def Chart.r : Chart → ℤ
  | .one => 1
  | .two => 2

/-- The mesh `s = 2 / r` of a chart. -/
def Chart.s : Chart → ℤ
  | .one => 2
  | .two => 1

/-- The size `u` of the chart fraction `(d, n)`: `n` for `r = 1`, `d - n` for `r = 2`. -/
def Chart.size : Chart → Fraction → ℤ
  | .one, F => F.num
  | .two, F => F.den - F.num

/-- The second entry `w` of the pair of `(d, n)`: `d + n` for `r = 1`, `-d` for `r = 2`. -/
def Chart.second : Chart → Fraction → ℤ
  | .one, F => F.den + F.num
  | .two, F => -F.den

/-- The pairs obey the parent rule. -/
theorem Chart.size_combine (c : Chart) (p : Parents) (x y : ℤ) :
    c.size (p.combine x y) = x * c.size p.odd + y * c.size p.even := by
  cases c <;> simp [Chart.size, Parents.combine]; ring

theorem Chart.second_combine (c : Chart) (p : Parents) (x y : ℤ) :
    c.second (p.combine x y) = x * c.second p.odd + y * c.second p.even := by
  cases c <;> simp [Chart.second, Parents.combine] <;> ring

/-- For parent pairs `(z, v), (q, f)` at a word: `vq - zf = e`, `r ∣ q` and `s ∣ f`. -/
theorem Chart.parent_pairs (c : Chart) (w : Word) :
    c.second (parentsAt w).odd * c.size (parentsAt w).even -
        c.size (parentsAt w).odd * c.second (parentsAt w).even = wordSign w ∧
      c.r ∣ c.size (parentsAt w).even ∧ c.s ∣ c.second (parentsAt w).even := by
  have he := wordSign_eq_neg_det w
  have hpar : ((parentsAt w).even.num + (parentsAt w).even.den) % 2 = 0 :=
    (parentsAt_valid w).even_parity
  unfold Fraction.det at he
  cases c
  · refine ⟨?_, one_dvd _, ?_⟩
    · simp only [Chart.size, Chart.second]; linear_combination -he
    · simp only [Chart.s, Chart.second]; omega
  · refine ⟨?_, ?_, one_dvd _⟩
    · simp only [Chart.size, Chart.second]; linear_combination -he
    · simp only [Chart.r, Chart.size]; omega

/-- Chart two of the turn of an odd fraction `(d, n)` reads `(2n, -(d + n))`. -/
theorem Chart.two_rotate_of_odd {F : Fraction} (h : F.Odd) :
    Chart.two.size F.rotate = 2 * Chart.one.size F ∧
      Chart.two.second F.rotate = -Chart.one.second F := by
  rw [Fraction.rotate_of_odd h]
  refine ⟨?_, rfl⟩
  simp only [Chart.size]
  ring

/-- Chart two of the turn of an even fraction `(d, n)` reads `(n, -(d + n)/2)`. -/
theorem Chart.two_rotate_of_even {F : Fraction} (h : F.Even) :
    Chart.two.size F.rotate = Chart.one.size F ∧
      2 * Chart.two.second F.rotate = -Chart.one.second F := by
  have hp : (F.num + F.den) % 2 = 0 := h
  rw [Fraction.rotate_of_even h]
  simp only [Chart.size, Chart.second]
  omega

/-! ## The decomposition `v δ 3^N` -/

/-- The data of a nonbase chart word `v δ 3^N`, `δ ∈ {1, 2}`, in chart `c` (fl-a 456–465): the
parent sizes `z, q` at `v`; the parent pairs `(a, b), (g, f)` at `v δ` with the second entries
multiplied by the sign `e`; and the even parent `(c, d) = (g + 2Na, f + 2Nb)` at the full word. -/
structure ChartData (ch : Chart) (word : Word) where
  v : Word
  δ : Digit
  N : ℕ
  e : ℤ
  z : ℤ
  q : ℤ
  a : ℤ
  b : ℤ
  g : ℤ
  f : ℤ
  c : ℤ
  d : ℤ
  δ_mem : δ = Digit.one ∨ δ = Digit.two
  word_eq : word = v ++ [δ] ++ List.replicate N Digit.three
  e_eq : e = wordSign word
  e_eq_prefix : e = wordSign (v ++ [δ])
  e_sq : e * e = 1
  z_eq : z = ch.size (parentsAt v).odd
  q_eq : q = ch.size (parentsAt v).even
  a_eq_size : a = ch.size (parentsAt (v ++ [δ])).odd
  b_eq_second : e * b = ch.second (parentsAt (v ++ [δ])).odd
  g_eq_size : g = ch.size (parentsAt (v ++ [δ])).even
  f_eq_second : e * f = ch.second (parentsAt (v ++ [δ])).even
  a_eq : a = z + q
  g_eq : g = if δ = Digit.one then a + z else q
  unit_det : b * g - a * f = 1
  c_eq : c = g + 2 * N * a
  d_eq : d = f + 2 * N * b
  odd_size : ch.size (parentsAt word).odd = a
  odd_second : ch.second (parentsAt word).odd = e * b
  even_size : ch.size (parentsAt word).even = c
  even_second : ch.second (parentsAt word).even = e * d

/-- The chart data of `v δ 3^N`. -/
def ChartData.ofDecomp (ch : Chart) (v : Word) (δ : Digit) (hδ : δ = Digit.one ∨ δ = Digit.two)
    (N : ℕ) : ChartData ch (v ++ [δ] ++ List.replicate N Digit.three) :=
  let P := parentsAt (v ++ [δ])
  let e := wordSign (v ++ [δ])
  have hP : P = (parentsAt v).step δ := parentsAt_append_singleton v δ
  have hsq : e * e = 1 := wordSign_sq _
  have hW : parentsAt (v ++ [δ] ++ List.replicate N Digit.three) =
      ⟨P.odd, P.combine (2 * N) 1⟩ := by
    unfold parentsAt
    rw [Parents.walk_append, Parents.walk_threes]
    rfl
  have hcount : (v ++ [δ] ++ List.replicate N Digit.three).count Digit.one =
      (v ++ [δ]).count Digit.one := by
    rw [List.count_append, List.count_replicate]
    simp
  have hpairs : ch.second P.odd * ch.size P.even - ch.size P.odd * ch.second P.even = e :=
    (ch.parent_pairs (v ++ [δ])).1
  have ha : ch.size P.odd = ch.size (parentsAt v).odd + ch.size (parentsAt v).even := by
    rw [hP]
    rcases hδ with rfl | rfl <;>
      simp only [Parents.step, Parents.current, Chart.size_combine] <;> ring
  have hg : ch.size P.even = if δ = Digit.one then ch.size P.odd + ch.size (parentsAt v).odd
      else ch.size (parentsAt v).even := by
    rw [ha, hP]
    rcases hδ with rfl | rfl
    · simp only [Parents.step, Parents.current, Chart.size_combine, if_true]; ring
    · simp only [Parents.step, Parents.current]; simp
  { v := v, δ := δ, N := N, e := e
    z := ch.size (parentsAt v).odd, q := ch.size (parentsAt v).even
    a := ch.size P.odd, b := e * ch.second P.odd
    g := ch.size P.even, f := e * ch.second P.even
    c := ch.size P.even + 2 * N * ch.size P.odd
    d := e * ch.second P.even + 2 * N * (e * ch.second P.odd)
    δ_mem := hδ, word_eq := rfl
    e_eq := by simp only [e, wordSign, hcount]
    e_eq_prefix := rfl, e_sq := hsq, z_eq := rfl, q_eq := rfl, a_eq_size := rfl
    b_eq_second := by rw [← mul_assoc, hsq, one_mul]
    g_eq_size := rfl
    f_eq_second := by rw [← mul_assoc, hsq, one_mul]
    a_eq := ha, g_eq := hg
    unit_det := by
      rw [← hsq]
      linear_combination e * hpairs
    c_eq := rfl, d_eq := rfl
    odd_size := by rw [hW]
    odd_second := by rw [hW, ← mul_assoc, hsq, one_mul]
    even_size := by
      rw [hW]
      simp only [Chart.size_combine]
      ring
    even_second := by
      rw [hW]
      simp only [Chart.second_combine]
      linear_combination (-(2 * (N : ℤ)) * ch.second P.odd - ch.second P.even) * hsq }

/-- Every word is a pure power of `3` or carries chart data `v δ 3^N` in each chart. -/
theorem exists_chartData (ch : Chart) (word : Word) :
    (∃ N, word = List.replicate N Digit.three) ∨ Nonempty (ChartData ch word) := by
  rcases Word.eq_threes_or_eq_donorWord word with h | ⟨v, replaceEven, N, rfl⟩
  · exact Or.inl h
  · refine Or.inr ⟨ChartData.ofDecomp ch v (if replaceEven then .one else .two) ?_ N⟩
    cases replaceEven <;> simp

/-- The children of the full word in the chart: odd `(a + c, e(b + d))`, even
`(2a + c, e(2b + d))`. -/
theorem ChartData.children {ch : Chart} {word : Word} (D : ChartData ch word) :
    ch.size (fracOdd word) = D.a + D.c ∧ ch.second (fracOdd word) = D.e * (D.b + D.d) ∧
      ch.size (fracEven word) = 2 * D.a + D.c ∧
        ch.second (fracEven word) = D.e * (2 * D.b + D.d) := by
  unfold fracOdd fracEven
  simp only [Parents.current, Chart.size_combine, Chart.second_combine, D.odd_size, D.odd_second,
    D.even_size, D.even_second]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-! ## Tile types -/

/-- The four tile types: odd standard `P`, even standard `Q`, odd alternate `J`, even alternate
`H`. -/
inductive TileType
  | P | Q | J | H
  deriving DecidableEq, Repr

/-- The child parity of a tile type: odd for `P, J`, even for `Q, H`. -/
def TileType.child : TileType → Parity
  | .P => .odd
  | .J => .odd
  | .Q => .even
  | .H => .even

/-- The fraction of a tile type at a word: the odd child for `P, J`, the even child for `Q, H`. -/
def TileType.frac (w : Word) : TileType → Fraction
  | .P => fracOdd w
  | .J => fracOdd w
  | .Q => fracEven w
  | .H => fracEven w

theorem TileType.frac_eq_current (w : Word) (t : TileType) :
    t.frac w = (parentsAt w).current t.child := by
  cases t <;> rfl

end FLatticePaper.Section9
