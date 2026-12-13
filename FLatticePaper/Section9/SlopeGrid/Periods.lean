import FLatticePaper.Section9.SlopeGrid.Moves
import FLatticePaper.Section9.SlopeGrid.Equivariance
import FLatticePaper.Section9.SlopeGrid.Inverse
import FLatticePaper.Section9.ChartWords
import FLatticePaper.Plane.OdometerTheorem
import FLatticePaper.Construction.OffsetTables
import FLatticePaper.Tiles.SurgicalOdometers

/-! # The four physical profiles: periods, growth and the plane half-turn

In the physical chart (`r = 1`, `(ξ, η) = (j, i)`) the child `(d, n)` of a word has the profile
`L = λ ξ η + σ η + τ ξ + κ` with `λ = (d + n)/n` and (Section 9.4)

* `σ = τ = κ = 0` on the standards `P, Q`;
* `σ = 1/n` on the even alternate `H`;
* `τ = 1/(2n)` on the odd alternate `J` for `e = 1`, and `σ = -1/n`, `τ = -1/(2n)`,
  `κ = 1 - q/(2n)` for `e = -1`, where `q` is the size of the even parent.

The axes are `η ≡ 0 mod n`, `ξ ≡ 0 mod μ n` on the standards; only the first family on `H`; only the
second on `J`, shifted to `-q mod 2n` for `e = -1`; the profile is integral on every axis
(Section 9.4). The profile gains an affine function with allowed coefficients and integral constant
along `(μ n, 0)` and `(0, n)` in `(j, i)`, so the plane field read back from the grid function has
the periods `c_X = -μ n τ`, `c_Y = -h₀(Y) - n σ` with gradients `0` and `a = H₀Y`, hence
`eq:periodicity` and quadratic growth. It is reversed through `(l(D), k(V))` with `D = X, V = Y` on
the standards and `V = 2B + S`, `D = A + (1 ∓ e) R` on `H, J`, so the plane field has the half-turn
`f(Q - z) = f(z) - (H₀V)ᵗz + (H₀V)ᵗQ/2` about `Q = D + V + (1, -1)` (the proof of Lemma 9.3). -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper Farey Tiles.StandardClause

/-! ### From the grid to the plane -/

section Plane

variable {L : Profile} (hA : Admissible 1 2 L) (hC : ∀ i j, 3 ≤ mixed (gridFun 1 2 L) i j)
include hA hC

/-- Translation in the plane: if the profile gains `(D* + n) η + (E* + b) ξ + K` under the
translation by `(n, b)` in `(ξ, η)`, the plane field gains `(H₀V)ᵗz + b (D* + n) - h₀(V) - K`
along `P + V`, with `P = (D*, n)` and `V = (b - E*, b + E*)`. -/
theorem invField_gridFun_add (Dst Est N B K : ℤ) (hw : Even (Dst + N))
    (hL : ∀ j i, L.eval (j + N) (i + B) =
      L.eval j i + ((Dst + N : ℤ) : ℚ) * i + ((Est + B : ℤ) : ℚ) * j + K)
    (z : Site) :
    invField (gridFun 1 2 L) ((Dst, N) + (B - Est, B + Est) + z) =
      invField (gridFun 1 2 L) z + Tiles.dotS (hZero (B - Est, B + Est)) z +
        (B * (Dst + N) + Induction.harmonicGrid (B - Est, B + Est) - K) := by
  have hE : ExtremaExist (gridFun 1 2 L) := extremaExist_of_mixed (gridFun_spec hA).1 hC
  have hα : ((2 : ℕ) : ℤ) ∣ Dst + N := by exact_mod_cast hw.two_dvd
  have hβ : ((1 : ℕ) : ℤ) ∣ Est + B := by exact_mod_cast one_dvd _
  have hper := gridFun_add_period hA hα hβ hL
  have hU : shiftGrid (gridFun 1 2 L) N B (Dst + N) (Est + B) K = gridFun 1 2 L := by
    funext j i
    have := hper (j - N) (i - B)
    simp only [sub_add_cancel] at this
    simp only [shiftGrid, this]
  have := invField_place (gridFun 1 2 L) hE Dst Est N B K hw z
  rwa [hU] at this

/-- Reversal in the plane: if the profile is reversed through `(n, b)` in `(ξ, η)` up to
`-(D* + n) η - (E* + b) ξ - K`, the plane field is reversed through `P + V + (1, -1)` with
gradient `-(H₀V)`. -/
theorem invField_gridFun_reverse (Dst Est N B K : ℤ) (hw : Even (Dst + N))
    (hL : ∀ j i, L.eval (N - j) (B - i) =
      L.eval j i + ((-(Dst + N) : ℤ) : ℚ) * i + ((-(Est + B) : ℤ) : ℚ) * j - K) (z : Site) :
    invField (gridFun 1 2 L) ((Dst, N) + (B - Est, B + Est) + (1, -1) - z) =
      invField (gridFun 1 2 L) z - Tiles.dotS (hZero (B - Est, B + Est)) z +
        (B ^ 2 + N * (N - 1) / 2 - (N - 1 + (Est + B)) * (N + (Est + B)) / 2 - K) := by
  have hE : ExtremaExist (gridFun 1 2 L) := extremaExist_of_mixed (gridFun_spec hA).1 hC
  have hα : ((2 : ℕ) : ℤ) ∣ -(Dst + N) := by exact_mod_cast (dvd_neg.2 hw.two_dvd)
  have hβ : ((1 : ℕ) : ℤ) ∣ -(Est + B) := by exact_mod_cast one_dvd _
  have hrev := gridFun_reflect hA hα hβ hL
  have hU : reverseGrid (gridFun 1 2 L) N B (-(Dst + N)) (-(Est + B)) K = gridFun 1 2 L := by
    funext j i
    simp only [reverseGrid, hrev j i]
    ring
  have := invField_reverse_place (gridFun 1 2 L) hE Dst Est N B K hw z
  rwa [hU] at this

end Plane

/-- A reversal with gradient `-a` about `Q` fixes its constant at `aᵗQ/2`: the half-turn identity
`2 (g(Q - z) - g(z)) = aᵗQ - 2 aᵗz`. -/
theorem halfTurn_of_reverse {g : Site → ℤ} {Q a : Site} {c : ℤ}
    (h : ∀ z, g (Q - z) = g z - Tiles.dotS a z + c) (z : Site) :
    2 * (g (Q - z) - g z) = Tiles.dotS a Q - 2 * Tiles.dotS a z := by
  have h1 := h z
  have h2 := h (Q - z)
  rw [sub_sub_cancel] at h2
  simp only [Tiles.dotS, Prod.fst_sub, Prod.snd_sub] at h1 h2 ⊢
  linear_combination h1 - h2

theorem hZero_sub_add (B E : ℤ) : hZero (B - E, B + E) = (B, -E) := by
  unfold hZero
  ext <;> simp only <;> omega

/-! ### Profiles with integer numerators -/

/-- The profile `L(ξ, η) = ((d + n)/n) ξ η + (s/n) η + (t/(2n)) ξ + k/(2n)`. -/
def numProfile (n d s t k : ℤ) : Profile where
  lam := ((d + n : ℤ) : ℚ) / n
  sig := (s : ℚ) / n
  tau := (t : ℚ) / (2 * n)
  kap := (k : ℚ) / (2 * n)

section Num

variable {n d s t k : ℤ}

private theorem ratDiv_eq_iff {X m : ℤ} (hm : m ≠ 0) (c : ℤ) :
    (X : ℚ) / m = c ↔ X = m * c := by
  rw [div_eq_iff (by exact_mod_cast hm)]
  constructor
  · intro h
    have : (X : ℚ) = ((m * c : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  · intro h
    rw [h]; push_cast; ring

theorem numProfile_eval (hn : 0 < n) (j i : ℤ) :
    (numProfile n d s t k).eval j i =
      ((2 * (d + n) * i * j + 2 * s * i + t * j + k : ℤ) : ℚ) / ((2 * n : ℤ) : ℚ) := by
  have hq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Profile.eval, numProfile]
  push_cast
  field_simp

/-- Row `η = i` is an axis iff `2n ∣ 2(d + n) i + t`. -/
theorem numProfile_hAxis_iff (hn : 0 < n) (i : ℤ) :
    IsHAxis 1 (numProfile n d s t k) i ↔ 2 * n ∣ 2 * (d + n) * i + t := by
  have hq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : (numProfile n d s t k).hslope i =
      ((2 * (d + n) * i + t : ℤ) : ℚ) / ((2 * n : ℤ) : ℚ) := by
    simp only [Profile.hslope, numProfile]; push_cast; field_simp
  unfold IsHAxis
  simp only [e, Nat.cast_one, one_mul, ratDiv_eq_iff (show 2 * n ≠ 0 by omega)]
  rfl

/-- Column `ξ = j` is an axis iff `2n ∣ (d + n) j + s`. -/
theorem numProfile_vAxis_iff (hn : 0 < n) (j : ℤ) :
    IsVAxis 2 (numProfile n d s t k) j ↔ 2 * n ∣ (d + n) * j + s := by
  have hq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : (numProfile n d s t k).vslope j =
      2 * (((d + n) * j + s : ℤ) : ℚ) / ((2 * n : ℤ) : ℚ) := by
    simp only [Profile.vslope, numProfile]; push_cast; field_simp
  unfold IsVAxis
  simp only [e, Nat.cast_ofNat]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, (ratDiv_eq_iff (show 2 * n ≠ 0 by omega) c).1 ?_⟩
    rw [mul_div_assoc] at hc
    linarith
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [mul_div_assoc, (ratDiv_eq_iff (show 2 * n ≠ 0 by omega) c).2 hc]

theorem numProfile_integral_iff (hn : 0 < n) (j i : ℤ) :
    (∃ c : ℤ, (numProfile n d s t k).eval j i = c) ↔
      2 * n ∣ 2 * (d + n) * i * j + 2 * s * i + t * j + k := by
  simp only [numProfile_eval hn, ratDiv_eq_iff (show 2 * n ≠ 0 by omega)]
  rfl

/-- Admissibility of an integer profile from an axis and integrality on the axes. -/
theorem admissible_numProfile (hn : 0 < n)
    (hax : ∃ j i, 2 * n ∣ 2 * (d + n) * i + t ∨ 2 * n ∣ (d + n) * j + s)
    (hint : ∀ j i, (2 * n ∣ 2 * (d + n) * i + t ∨ 2 * n ∣ (d + n) * j + s) →
      2 * n ∣ 2 * (d + n) * i * j + 2 * s * i + t * j + k) :
    Admissible 1 2 (numProfile n d s t k) where
  a_pos := one_pos
  b_pos := two_pos
  exists_axis := by
    obtain ⟨j, i, h⟩ := hax
    exact ⟨j, i, by
      unfold OnAxis; rw [numProfile_hAxis_iff hn, numProfile_vAxis_iff hn]; exact h⟩
  integral := by
    intro j i h
    unfold OnAxis at h
    rw [numProfile_hAxis_iff hn, numProfile_vAxis_iff hn] at h
    exact (numProfile_integral_iff hn j i).2 (hint j i h)

/-- The translation rule of the integer profile. -/
theorem numProfile_add (hn : 0 < n) {N B α β K : ℤ} (h1 : (d + n) * N = n * α)
    (h2 : (d + n) * B = n * β) (h3 : 2 * (d + n) * N * B + 2 * s * B + t * N = 2 * n * K)
    (j i : ℤ) :
    (numProfile n d s t k).eval (j + N) (i + B) =
      (numProfile n d s t k).eval j i + α * i + β * j + K := by
  have hq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have key : 2 * (d + n) * (i + B) * (j + N) + 2 * s * (i + B) + t * (j + N) + k =
      (2 * (d + n) * i * j + 2 * s * i + t * j + k) + 2 * n * (α * i + β * j + K) := by
    linear_combination 2 * i * h1 + 2 * j * h2 + h3
  rw [numProfile_eval hn, numProfile_eval hn, key]
  push_cast
  field_simp
  ring

/-- The reversal rule of the integer profile. -/
theorem numProfile_reverse (hn : 0 < n) {N B α β K : ℤ} (h1 : (d + n) * N + 2 * s = -(n * α))
    (h2 : (d + n) * B + t = -(n * β))
    (h3 : 2 * (d + n) * N * B + 2 * s * B + t * N = -(2 * n * K)) (j i : ℤ) :
    (numProfile n d s t k).eval (N - j) (B - i) =
      (numProfile n d s t k).eval j i + α * i + β * j - K := by
  have hq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have key : 2 * (d + n) * (B - i) * (N - j) + 2 * s * (B - i) + t * (N - j) + k =
      (2 * (d + n) * i * j + 2 * s * i + t * j + k) + 2 * n * (α * i + β * j - K) := by
    linear_combination -2 * i * h1 - 2 * j * h2 + h3
  rw [numProfile_eval hn, numProfile_eval hn, key]
  push_cast
  field_simp
  ring

end Num

/-! ### Divisibility on the axes -/

section Div

variable {n d : ℤ}

theorem dvd_of_dvd_add_mul (hc : IsCoprime n d) {x : ℤ} (h : n ∣ (d + n) * x) : n ∣ x := by
  apply hc.dvd_of_dvd_mul_left
  have e : d * x = (d + n) * x - n * x := by ring
  rw [e]
  exact dvd_sub h (dvd_mul_right n x)

/-- `2n ∣ 2(d + n) x ↔ n ∣ x`. -/
theorem two_mul_dvd_iff (hc : IsCoprime n d) (x : ℤ) :
    2 * n ∣ 2 * (d + n) * x ↔ n ∣ x := by
  rw [mul_assoc, mul_dvd_mul_iff_left two_ne_zero]
  exact ⟨dvd_of_dvd_add_mul hc, fun h => Dvd.dvd.mul_left h _⟩

/-- For `d + n` odd: `2n ∣ (d + n) x ↔ 2n ∣ x`. -/
theorem dvd_mul_iff_of_odd (hn : 0 < n) (hc : IsCoprime n d) (hodd : (n + d) % 2 = 1)
    (x : ℤ) : 2 * n ∣ (d + n) * x ↔ 2 * n ∣ x := by
  constructor
  · intro h
    obtain ⟨m, rfl⟩ := dvd_of_dvd_add_mul hc (dvd_trans (dvd_mul_left n 2) h)
    have h2 : 2 ∣ (d + n) * m := by
      rw [show (d + n) * (n * m) = n * ((d + n) * m) by ring, mul_comm 2 n] at h
      exact (mul_dvd_mul_iff_left hn.ne').1 h
    obtain ⟨r, hr⟩ : ∃ r, d + n = 2 * r + 1 := ⟨(d + n) / 2, by omega⟩
    rw [hr, show (2 * r + 1) * m = 2 * (r * m) + m by ring] at h2
    have hm : 2 ∣ m := by
      generalize r * m = y at h2
      omega
    rw [mul_comm 2 n]
    exact mul_dvd_mul_left n hm
  · exact fun h => Dvd.dvd.mul_left h _

/-- For `d + n` even: `2n ∣ (d + n) x ↔ n ∣ x`. -/
theorem dvd_mul_iff_of_even (hc : IsCoprime n d) (hev : (n + d) % 2 = 0) (x : ℤ) :
    2 * n ∣ (d + n) * x ↔ n ∣ x := by
  constructor
  · exact fun h => dvd_of_dvd_add_mul hc (dvd_trans (dvd_mul_left n 2) h)
  · rintro ⟨m, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, d + n = 2 * r := ⟨(d + n) / 2, by omega⟩
    exact ⟨r * m, by rw [hr]; ring⟩

private theorem not_two_mul_add_one {a b : ℤ} (h : 2 * a + 1 = 2 * b) : False := by omega

private theorem not_two_mul_sub_one {a b : ℤ} (h : 2 * a - 1 = 2 * b) : False := by omega

end Div

/-! ### Word arithmetic of the child -/

section Word

variable (w : Word)

theorem fracOdd_parents : fracOdd w =
    ⟨(parentsAt w).odd.num + (parentsAt w).even.num,
      (parentsAt w).odd.den + (parentsAt w).even.den⟩ := by
  simp [fracOdd, Parents.current, Parents.combine]

theorem fracEven_parents : fracEven w =
    ⟨2 * (parentsAt w).odd.num + (parentsAt w).even.num,
      2 * (parentsAt w).odd.den + (parentsAt w).even.den⟩ := by
  simp [fracEven, Parents.current, Parents.combine]

/-- `e = q z_d - z q_d` in terms of the numerators and denominators of the parents. -/
theorem wordSign_parents : wordSign w =
    (parentsAt w).even.num * (parentsAt w).odd.den -
      (parentsAt w).odd.num * (parentsAt w).even.den := by
  rw [wordSign_eq_neg_det]
  unfold Fraction.det
  ring

theorem frac_num_pos (t : TileType) : 0 < (t.frac w).num := by
  rw [TileType.frac_eq_current]
  exact ((parentsAt_valid w).current_interior _).1

theorem frac_coprime (t : TileType) : IsCoprime (t.frac w).num (t.frac w).den := by
  rw [TileType.frac_eq_current]
  exact (parentsAt_valid w).current_reduced _

theorem frac_inUnitInterval (t : TileType) : (t.frac w).InUnitInterval := by
  rw [TileType.frac_eq_current]
  exact ((parentsAt_valid w).current_interior _).inUnitInterval

theorem fracOdd_parity : ((fracOdd w).num + (fracOdd w).den) % 2 = 1 :=
  (parentsAt_valid w).current_odd_parity

theorem fracEven_parity : ((fracEven w).num + (fracEven w).den) % 2 = 0 :=
  (parentsAt_valid w).current_even_parity

theorem evenParent_parity :
    ((parentsAt w).even.num + (parentsAt w).even.den) % 2 = 0 :=
  (parentsAt_valid w).even_parity

theorem periodMultiplicity_fracOdd : (fracOdd w).periodMultiplicity = 2 := by
  unfold Fraction.periodMultiplicity
  rw [if_neg (by have := fracOdd_parity w; omega)]

theorem periodMultiplicity_fracEven : (fracEven w).periodMultiplicity = 1 := by
  unfold Fraction.periodMultiplicity
  rw [if_pos (fracEven_parity w)]

/-- `X = μ (d, n)` has even coordinate sum. -/
theorem even_periodMultiplicity (F : Fraction) :
    Even (F.periodMultiplicity * F.den + F.periodMultiplicity * F.num) := by
  unfold Fraction.periodMultiplicity
  split_ifs with h
  · exact ⟨(F.den + F.num) / 2, by omega⟩
  · exact ⟨F.den + F.num, by ring⟩

/-- The odd-child form of the parent identity `w q - u f = e` (Section 9.4):
`(d + n) q + 1 = n f` for `e = -1`, with `q, f` the size and second entry of the even
parent. -/
theorem fracOdd_parent_identity :
    ((fracOdd w).den + (fracOdd w).num) * (parentsAt w).even.num - (fracOdd w).num *
      ((parentsAt w).even.den + (parentsAt w).even.num) = wordSign w := by
  rw [fracOdd_parents, wordSign_parents]
  ring

end Word

/-! ### The four physical profiles -/

/-- `n σ` of a tile type: `0` on `P, Q`, `1` on `H`, `0` or `-1` on `J` for `e = 1` or `-1`. -/
def sigNum (w : Word) : TileType → ℤ
  | .P => 0
  | .Q => 0
  | .H => 1
  | .J => if wordSign w = 1 then 0 else -1

/-- `2 n τ` of a tile type: `0` on `P, Q, H`, `e` on `J`. -/
def tauNum (w : Word) : TileType → ℤ
  | .P => 0
  | .Q => 0
  | .H => 0
  | .J => if wordSign w = 1 then 1 else -1

/-- `2 n κ` of a tile type: `0` except `2n - q` on `J` for `e = -1`, with `q` the size of the
even parent. -/
def kapNum (w : Word) : TileType → ℤ
  | .P => 0
  | .Q => 0
  | .H => 0
  | .J => if wordSign w = 1 then 0 else 2 * (fracOdd w).num - (parentsAt w).even.num

/-- The physical profile of a tile type at a word (Section 9.4, `u = n` the numerator of the
child): `λ = (d + n)/n`, `σ = sigNum/n`, `τ = tauNum/(2n)`, `κ = kapNum/(2n)`. -/
noncomputable def physProfile (w : Word) (t : TileType) : Profile :=
  numProfile (t.frac w).num (t.frac w).den (sigNum w t) (tauNum w t) (kapNum w t)

/-- The physical grid of a tile type at a word. -/
noncomputable def physGrid (w : Word) (t : TileType) : ℤ → ℤ → ℤ :=
  gridFun 1 2 (physProfile w t)

section Profiles

variable {w : Word}

private theorem admissible_zero {n d : ℤ} (hn : 0 < n) : Admissible 1 2 (numProfile n d 0 0 0) := by
  refine admissible_numProfile hn ⟨0, 0, Or.inl (by simp)⟩ ?_
  rintro j i (⟨c, hc⟩ | ⟨c, hc⟩)
  · exact ⟨c * j, by linear_combination j * hc⟩
  · exact ⟨2 * i * c, by linear_combination 2 * i * hc⟩

private theorem admissible_H {n d : ℤ} (hn : 0 < n) (hc : IsCoprime n d) :
    Admissible 1 2 (numProfile n d 1 0 0) := by
  refine admissible_numProfile hn ⟨0, 0, Or.inl (by simp)⟩ ?_
  rintro j i (h | ⟨c, hc'⟩)
  · rw [add_zero, two_mul_dvd_iff hc] at h
    obtain ⟨m, rfl⟩ := h
    exact ⟨(d + n) * m * j + m, by ring⟩
  · exact ⟨2 * i * c, by linear_combination 2 * i * hc'⟩

private theorem admissible_J_pos {n d : ℤ} (hn : 0 < n) (hc : IsCoprime n d)
    (hodd : (n + d) % 2 = 1) : Admissible 1 2 (numProfile n d 0 1 0) := by
  refine admissible_numProfile hn ⟨0, 0, Or.inr (by simp)⟩ ?_
  rintro j i (⟨c, hc'⟩ | h)
  · exact (not_two_mul_add_one (a := (d + n) * i) (b := n * c)
      (by linear_combination hc')).elim
  · rw [add_zero, dvd_mul_iff_of_odd hn hc hodd] at h
    obtain ⟨m, rfl⟩ := h
    exact ⟨2 * (d + n) * i * m + m, by ring⟩

private theorem admissible_J_neg {n d q f : ℤ} (hn : 0 < n) (hc : IsCoprime n d)
    (hodd : (n + d) % 2 = 1) (hpar : (d + n) * q - n * f = -1) (hf : f % 2 = 0) :
    Admissible 1 2 (numProfile n d (-1) (-1) (2 * n - q)) := by
  obtain ⟨f', rfl⟩ : ∃ f', f = 2 * f' := ⟨f / 2, by omega⟩
  refine admissible_numProfile hn ⟨-q, 0, Or.inr ⟨-f', by linear_combination -hpar⟩⟩ ?_
  rintro j i (⟨c, hc'⟩ | ⟨c, hc'⟩)
  · exact (not_two_mul_sub_one (a := (d + n) * i) (b := n * c)
      (by linear_combination hc')).elim
  · have h : 2 * n ∣ (d + n) * (j + q) := ⟨c + f', by linear_combination hc' + hpar⟩
    rw [dvd_mul_iff_of_odd hn hc hodd] at h
    obtain ⟨m, hm⟩ := h
    exact ⟨2 * i * c - m + 1, by linear_combination 2 * i * hc' - hm⟩

theorem sigNum_J_pos (h : wordSign w = 1) : sigNum w .J = 0 := by simp [sigNum, h]
theorem tauNum_J_pos (h : wordSign w = 1) : tauNum w .J = 1 := by simp [tauNum, h]
theorem kapNum_J_pos (h : wordSign w = 1) : kapNum w .J = 0 := by simp [kapNum, h]
theorem sigNum_J_neg (h : wordSign w = -1) : sigNum w .J = -1 := by simp [sigNum, h]
theorem tauNum_J_neg (h : wordSign w = -1) : tauNum w .J = -1 := by simp [tauNum, h]
theorem kapNum_J_neg (h : wordSign w = -1) :
    kapNum w .J = 2 * (fracOdd w).num - (parentsAt w).even.num := by simp [kapNum, h]

/-- Every physical profile is admissible in units `(1, 2)`: it has an axis and is integral on
all axes (Section 9.4). -/
theorem admissible_physProfile_of (w : Word) (t : TileType) :
    Admissible 1 2 (physProfile w t) := by
  have hn := frac_num_pos w t
  have hc := frac_coprime w t
  cases t
  · exact admissible_zero hn
  · exact admissible_zero hn
  · rcases wordSign_eq_one_or w with he | he
    · unfold physProfile
      rw [sigNum_J_pos he, tauNum_J_pos he, kapNum_J_pos he]
      exact admissible_J_pos hn hc (fracOdd_parity w)
    · unfold physProfile
      rw [sigNum_J_neg he, tauNum_J_neg he, kapNum_J_neg he]
      have hpar := fracOdd_parent_identity w
      rw [he] at hpar
      exact admissible_J_neg hn hc (fracOdd_parity w) hpar
        (by have := evenParent_parity w; omega)
  · exact admissible_H hn hc

/-- The physical form: every physical profile is admissible. -/
theorem admissible_physProfile (_hw : Physical w) (t : TileType) :
    Admissible 1 2 (physProfile w t) :=
  admissible_physProfile_of w t

/-- `λ = 1 + d/n ≥ 3` at a physical word. -/
theorem three_le_lam (hw : Physical w) (t : TileType) : 3 ≤ (physProfile w t).lam := by
  have hn := frac_num_pos w t
  have hF : t.frac w = fracOdd w ∨ t.frac w = fracEven w := by
    cases t <;> simp [TileType.frac]
  have h := physical_child_three_le_rat hw hF hn
  have hq : ((t.frac w).num : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : (physProfile w t).lam = 1 + ((t.frac w).den : ℚ) / (t.frac w).num := by
    simp only [physProfile, numProfile]
    push_cast
    rw [add_div, div_self hq, add_comm]
  rw [e]
  exact h

end Profiles

/-! ### The axis families (Section 9.4) -/

section Axes

variable (w : Word)

/-- On the standards the axes are the rows `η ≡ 0 mod n` and the columns `ξ ≡ 0 mod μ n`. -/
theorem axes_std {t : TileType} (ht : t = .P ∨ t = .Q) (i j : ℤ) :
    (IsHAxis 1 (physProfile w t) i ↔ (t.frac w).num ∣ i) ∧
      (IsVAxis 2 (physProfile w t) j ↔ (t.frac w).periodMultiplicity * (t.frac w).num ∣ j) := by
  have hn := frac_num_pos w t
  have hc := frac_coprime w t
  unfold physProfile
  rw [numProfile_hAxis_iff hn, numProfile_vAxis_iff hn]
  rcases ht with rfl | rfl
  · simp only [sigNum, tauNum, add_zero]
    refine ⟨two_mul_dvd_iff hc i, ?_⟩
    rw [dvd_mul_iff_of_odd hn hc (fracOdd_parity w)]
    show _ ↔ (fracOdd w).periodMultiplicity * _ ∣ j
    rw [periodMultiplicity_fracOdd]
  · simp only [sigNum, tauNum, add_zero]
    refine ⟨two_mul_dvd_iff hc i, ?_⟩
    rw [dvd_mul_iff_of_even hc (fracEven_parity w)]
    show _ ↔ (fracEven w).periodMultiplicity * _ ∣ j
    rw [periodMultiplicity_fracEven, one_mul]

/-- On `H` the axes are the rows `η ≡ 0 mod n` only. -/
theorem axes_H (i j : ℤ) :
    (IsHAxis 1 (physProfile w .H) i ↔ (fracEven w).num ∣ i) ∧
      ¬ IsVAxis 2 (physProfile w .H) j := by
  have hn : 0 < (fracEven w).num := frac_num_pos w .H
  have hc : IsCoprime (fracEven w).num (fracEven w).den := frac_coprime w .H
  unfold physProfile
  simp only [TileType.frac]
  rw [numProfile_hAxis_iff hn, numProfile_vAxis_iff hn]
  simp only [sigNum, tauNum, add_zero]
  refine ⟨two_mul_dvd_iff hc i, ?_⟩
  rintro ⟨c, hc'⟩
  obtain ⟨r, hr⟩ : ∃ r, (fracEven w).den + (fracEven w).num = 2 * r :=
    ⟨((fracEven w).den + (fracEven w).num) / 2, by have := fracEven_parity w; omega⟩
  exact not_two_mul_add_one (a := r * j) (b := (fracEven w).num * c)
    (by linear_combination hc' - j * hr)

/-- On `J` the axes are the columns `ξ ≡ 0 mod 2n` only, shifted to `ξ ≡ -q mod 2n` for
`e = -1`, with `q` the size of the even parent. -/
theorem axes_J (i j : ℤ) :
    ¬ IsHAxis 1 (physProfile w .J) i ∧
      (IsVAxis 2 (physProfile w .J) j ↔
        2 * (fracOdd w).num ∣ j + if wordSign w = 1 then 0 else (parentsAt w).even.num) := by
  have hn : 0 < (fracOdd w).num := frac_num_pos w .J
  have hc : IsCoprime (fracOdd w).num (fracOdd w).den := frac_coprime w .J
  have hodd := fracOdd_parity w
  unfold physProfile
  simp only [TileType.frac]
  rw [numProfile_hAxis_iff hn, numProfile_vAxis_iff hn]
  rcases wordSign_eq_one_or w with he | he
  · rw [sigNum_J_pos he, tauNum_J_pos he, if_pos he, add_zero, add_zero]
    refine ⟨?_, dvd_mul_iff_of_odd hn hc hodd j⟩
    rintro ⟨c, hc'⟩
    exact not_two_mul_add_one (a := ((fracOdd w).den + (fracOdd w).num) * i)
      (b := (fracOdd w).num * c) (by linear_combination hc')
  · rw [sigNum_J_neg he, tauNum_J_neg he, if_neg (by omega)]
    refine ⟨?_, ?_⟩
    · rintro ⟨c, hc'⟩
      exact not_two_mul_sub_one (a := ((fracOdd w).den + (fracOdd w).num) * i)
        (b := (fracOdd w).num * c) (by linear_combination hc')
    · have hpar := fracOdd_parent_identity w
      rw [he] at hpar
      obtain ⟨f', hf'⟩ : ∃ f', (parentsAt w).even.den + (parentsAt w).even.num = 2 * f' :=
        ⟨((parentsAt w).even.den + (parentsAt w).even.num) / 2,
          by have := evenParent_parity w; omega⟩
      rw [hf'] at hpar
      constructor
      · rintro ⟨c, hc'⟩
        exact (dvd_mul_iff_of_odd hn hc hodd _).1
          ⟨c + f', by linear_combination hc' + hpar⟩
      · intro h
        obtain ⟨m, hm⟩ := (dvd_mul_iff_of_odd hn hc hodd _).2 h
        exact ⟨m - f', by linear_combination hm - hpar⟩

end Axes

/-! ### Periods and growth -/

section Periods

variable {w : Word}

private theorem mu_tauNum (w : Word) (t : TileType) :
    (t.frac w).periodMultiplicity * tauNum w t = 2 * tauNum w t := by
  cases t
  · simp [tauNum]
  · simp [tauNum]
  · show (fracOdd w).periodMultiplicity * _ = _
    rw [periodMultiplicity_fracOdd]
  · simp [tauNum]

private theorem harmonicGrid_zero : Induction.harmonicGrid ((0 : ℤ) - 0, (0 : ℤ) + 0) = 0 := by
  norm_num [Induction.harmonicGrid]

/-- The generator periods of the physical field (the proof of Lemma 9.3): `c_X = -μ n τ` along
`X = μ (d, n)` and `c_Y = -h₀(Y) - n σ` along `Y = (n - d, n + d)` with gradient `a = (n, -d)`,
where `-h₀` is `Induction.harmonicGrid`. -/
theorem generatorPeriods_physField (t : TileType)
    (hC : ∀ i j, 3 ≤ mixed (physGrid w t) i j) :
    HasGeneratorPeriods (t.frac w) (invField (physGrid w t)) (-tauNum w t)
      (Induction.harmonicGrid (t.frac w).modifiedDeck.transverse - sigNum w t) := by
  have hn := frac_num_pos w t
  have hA := admissible_physProfile_of w t
  set F := t.frac w with hFdef
  set μ := F.periodMultiplicity with hμdef
  have hμ : μ * tauNum w t = 2 * tauNum w t := mu_tauNum w t
  unfold physGrid
  refine ⟨fun z => ?_, fun z => ?_⟩
  · have hL := fun j i => numProfile_add (k := kapNum w t) (s := sigNum w t) (t := tauNum w t)
      (n := F.num) (d := F.den) hn (N := μ * F.num) (B := 0) (α := μ * F.den + μ * F.num)
      (β := 0 + 0) (K := tauNum w t) (by ring) (by ring) (by linear_combination F.num * hμ) j i
    have := invField_gridFun_add hA hC (μ * F.den) 0 (μ * F.num) 0 (tauNum w t)
      (even_periodMultiplicity F) hL z
    rw [harmonicGrid_zero] at this
    have hz : ((μ * F.den, μ * F.num) + ((0 : ℤ) - 0, (0 : ℤ) + 0) + z : Site) =
        z + F.modifiedDeck.kernel := by
      simp only [Fraction.modifiedDeck, hμdef]
      ext <;> simp <;> ring
    rw [hz] at this
    rw [this]
    simp [Tiles.dotS, hZero]
  · have hL := fun j i => numProfile_add (k := kapNum w t) (s := sigNum w t) (t := tauNum w t)
      (n := F.num) (d := F.den) hn (N := 0) (B := F.num) (α := 0 + 0)
      (β := F.den + F.num) (K := sigNum w t) (by ring) (by ring) (by ring) j i
    have := invField_gridFun_add hA hC 0 F.den 0 F.num (sigNum w t) ⟨0, by ring⟩ hL z
    have hz : ((0, 0) + (F.num - F.den, F.num + F.den) + z : Site) =
        z + F.modifiedDeck.transverse := by
      simp only [Fraction.modifiedDeck, Fraction.unmodifiedDeck]
      ext <;> simp <;> ring
    have hT : F.modifiedDeck.transverse = (F.num - F.den, F.num + F.den) := rfl
    rw [hz, hZero_sub_add] at this
    rw [this, hT]
    simp only [Tiles.dotS, Fraction.transverseGrade]
    ring

/-- The physical field satisfies `eq:periodicity` on `L'(n, d)` and grows like the quadratic
form of `M`. -/
theorem planeField_physField (t : TileType) (hC : ∀ i j, 3 ≤ mixed (physGrid w t) i j) :
    SatisfiesPeriodicity (t.frac w) (invField (physGrid w t)) ∧
      HasQuadraticGrowth (invField (physGrid w t)) (t.frac w).matrix :=
  ⟨satisfiesPeriodicity_of_generatorPeriods (frac_inUnitInterval w t)
      (generatorPeriods_physField t hC),
    generator_periods_growth (frac_inUnitInterval w t) (generatorPeriods_physField t hC)⟩

end Periods

/-! ### The plane half-turn -/

/-- The horizontal part `D` of the half-turn (the proof of Lemma 9.3): `X` on the standards,
`A + (1 - e) R` on `H` and `A + (1 + e) R` on `J`, where `A, R` are the periods `X` of the odd
and even parents. -/
def physD (w : Word) : TileType → Site
  | .P => Construction.texV1Odd (fracOdd w)
  | .Q => Construction.texV1Even (fracEven w)
  | .H => Construction.texV1Odd (parentsAt w).odd +
      (1 - wordSign w) • Construction.texV1Even (parentsAt w).even
  | .J => Construction.texV1Odd (parentsAt w).odd +
      (1 + wordSign w) • Construction.texV1Even (parentsAt w).even

/-- The vertical part `V` of the half-turn: `Y` on the standards and `2B + S` on `H, J`, where
`B, S` are the periods `Y` of the odd and even parents. -/
def physV (w : Word) : TileType → Site
  | .P => Construction.texV2 (fracOdd w)
  | .Q => Construction.texV2 (fracEven w)
  | .H => (2 : ℤ) • Construction.texV2 (parentsAt w).odd + Construction.texV2 (parentsAt w).even
  | .J => (2 : ℤ) • Construction.texV2 (parentsAt w).odd + Construction.texV2 (parentsAt w).even

/-- The centre `Q_t = D + V + (1, -1)` of the half-turn. -/
def physCentre (w : Word) (t : TileType) : Site := physD w t + physV w t + (1, -1)

/-- The gradient `H₀V` of the half-turn. -/
def physSlope (w : Word) (t : TileType) : Site := hZero (physV w t)

section HalfTurn

variable {w : Word}

private theorem halfTurn_data {t : TileType} (hC : ∀ i j, 3 ≤ mixed (physGrid w t) i j)
    {Dst Est N B K : ℤ} (hD : physD w t = (Dst, N)) (hV : physV w t = (B - Est, B + Est))
    (hw : Even (Dst + N))
    (h1 : ((t.frac w).den + (t.frac w).num) * N + 2 * sigNum w t =
      -((t.frac w).num * -(Dst + N)))
    (h2 : ((t.frac w).den + (t.frac w).num) * B + tauNum w t = -((t.frac w).num * -(Est + B)))
    (h3 : 2 * ((t.frac w).den + (t.frac w).num) * N * B + 2 * sigNum w t * B +
      tauNum w t * N = -(2 * (t.frac w).num * K)) (z : Site) :
    2 * (invField (physGrid w t) (physCentre w t - z) - invField (physGrid w t) z) =
      Tiles.dotS (physSlope w t) (physCentre w t) - 2 * Tiles.dotS (physSlope w t) z := by
  have hn := frac_num_pos w t
  have hA := admissible_physProfile_of w t
  have hL := fun j i => numProfile_reverse (k := kapNum w t) hn h1 h2 h3 j i
  have hrev := invField_gridFun_reverse hA hC Dst Est N B K hw hL
  unfold physCentre physSlope
  rw [hD, hV]
  exact halfTurn_of_reverse hrev z

private theorem even_alt (w : Word) (c : ℤ) :
    Even (2 * (parentsAt w).odd.den + c * (parentsAt w).even.den +
      (2 * (parentsAt w).odd.num + c * (parentsAt w).even.num)) := by
  obtain ⟨r, hr⟩ : ∃ r, (parentsAt w).even.num + (parentsAt w).even.den = 2 * r :=
    ⟨((parentsAt w).even.num + (parentsAt w).even.den) / 2,
      by have := evenParent_parity w; omega⟩
  exact ⟨(parentsAt w).odd.den + (parentsAt w).odd.num + c * r, by linear_combination c * hr⟩

private theorem physV_alt (w : Word) {t : TileType} (ht : t = .H ∨ t = .J) :
    physV w t = ((2 * (parentsAt w).odd.num + (parentsAt w).even.num) -
        (2 * (parentsAt w).odd.den + (parentsAt w).even.den),
      (2 * (parentsAt w).odd.num + (parentsAt w).even.num) +
        (2 * (parentsAt w).odd.den + (parentsAt w).even.den)) := by
  rcases ht with rfl | rfl <;>
  · simp only [physV, Construction.texV2]
    ext <;> simp <;> ring

/-- The plane half-turn of the physical field (the proof of Lemma 9.3): about `Q_t = D + V + (1, -1)` with
gradient `-(H₀V)`, in the form `2 (f(Q_t - z) - f(z)) = (H₀V)ᵗQ_t - 2 (H₀V)ᵗz` of
`Tiles.TileHalfTurnStd.RawHT`. -/
theorem halfTurn_physField_raw (t : TileType) (hC : ∀ i j, 3 ≤ mixed (physGrid w t) i j)
    (z : Site) :
    2 * (invField (physGrid w t) (physCentre w t - z) - invField (physGrid w t) z) =
      Tiles.dotS (physSlope w t) (physCentre w t) - 2 * Tiles.dotS (physSlope w t) z := by
  cases t
  · -- `P`: `D = X = (2d, 2n)`, `V = Y`.
    refine halfTurn_data hC (Dst := 2 * (fracOdd w).den) (N := 2 * (fracOdd w).num)
      (B := (fracOdd w).num) (Est := (fracOdd w).den)
      (K := -((fracOdd w).num * (2 * (fracOdd w).den + 2 * (fracOdd w).num)))
      (by simp [physD, Construction.texV1Odd]) rfl ⟨(fracOdd w).den + (fracOdd w).num, by ring⟩
      ?_ ?_ ?_ z <;> simp only [TileType.frac, sigNum, tauNum] <;> ring
  · -- `Q`: `D = X = (d, n)`, `V = Y`.
    refine halfTurn_data hC (Dst := (fracEven w).den) (N := (fracEven w).num)
      (B := (fracEven w).num) (Est := (fracEven w).den)
      (K := -((fracEven w).num * ((fracEven w).den + (fracEven w).num)))
      (by simp [physD, Construction.texV1Even]) rfl
      ⟨((fracEven w).den + (fracEven w).num) / 2, by have := fracEven_parity w; omega⟩
      ?_ ?_ ?_ z <;> simp only [TileType.frac, sigNum, tauNum] <;> ring
  · -- `J`: `D = A + (1 + e) R`, `V = 2B + S`.
    have he := wordSign_parents w
    have hF := fracOdd_parents w
    have hD : physD w .J =
        (2 * (parentsAt w).odd.den + (1 + wordSign w) * (parentsAt w).even.den,
          2 * (parentsAt w).odd.num + (1 + wordSign w) * (parentsAt w).even.num) := by
      simp only [physD, Construction.texV1Odd, Construction.texV1Even]
      ext <;> simp
    have hfn : (TileType.J.frac w).num = (parentsAt w).odd.num + (parentsAt w).even.num := by
      show (fracOdd w).num = _; rw [hF]
    have hfd : (TileType.J.frac w).den = (parentsAt w).odd.den + (parentsAt w).even.den := by
      show (fracOdd w).den = _; rw [hF]
    have hev := even_alt w (1 + wordSign w)
    rcases wordSign_eq_one_or w with h1 | h1
    · refine halfTurn_data hC hD (physV_alt w (Or.inr rfl)) hev
        (K := -((2 * (parentsAt w).odd.num + (parentsAt w).even.num) *
          (2 * (parentsAt w).odd.den + (1 + wordSign w) * (parentsAt w).even.den +
            (2 * (parentsAt w).odd.num + (1 + wordSign w) * (parentsAt w).even.num)) + 1))
        ?_ ?_ ?_ z <;>
      simp only [hfn, hfd, sigNum_J_pos h1, tauNum_J_pos h1, h1] <;> rw [h1] at he
      · ring
      · linear_combination he
      · ring
    · refine halfTurn_data hC hD (physV_alt w (Or.inr rfl)) hev
        (K := -((2 * (parentsAt w).odd.num + (parentsAt w).even.num) *
          (2 * (parentsAt w).odd.den + (1 + wordSign w) * (parentsAt w).even.den +
            (2 * (parentsAt w).odd.num + (1 + wordSign w) * (parentsAt w).even.num)) + 1))
        ?_ ?_ ?_ z <;>
      simp only [hfn, hfd, sigNum_J_neg h1, tauNum_J_neg h1, h1] <;> rw [h1] at he
      · linear_combination 2 * he
      · linear_combination he
      · linear_combination 4 * (2 * (parentsAt w).odd.num + (parentsAt w).even.num) * he
  · -- `H`: `D = A + (1 - e) R`, `V = 2B + S = Y`.
    have he := wordSign_parents w
    have hsq := wordSign_sq w
    have hF := fracEven_parents w
    have hD : physD w .H =
        (2 * (parentsAt w).odd.den + (1 - wordSign w) * (parentsAt w).even.den,
          2 * (parentsAt w).odd.num + (1 - wordSign w) * (parentsAt w).even.num) := by
      simp only [physD, Construction.texV1Odd, Construction.texV1Even]
      ext <;> simp
    have hfn : (TileType.H.frac w).num =
        2 * (parentsAt w).odd.num + (parentsAt w).even.num := by
      show (fracEven w).num = _; rw [hF]
    have hfd : (TileType.H.frac w).den =
        2 * (parentsAt w).odd.den + (parentsAt w).even.den := by
      show (fracEven w).den = _; rw [hF]
    refine halfTurn_data hC hD (physV_alt w (Or.inl rfl)) (even_alt w (1 - wordSign w))
      (K := -((2 * (parentsAt w).odd.num + (parentsAt w).even.num) *
        (2 * (parentsAt w).odd.den + (1 - wordSign w) * (parentsAt w).even.den +
          (2 * (parentsAt w).odd.num + (1 - wordSign w) * (parentsAt w).even.num)) - 1))
      ?_ ?_ ?_ z <;> simp only [hfn, hfd, sigNum, tauNum]
    · linear_combination 2 * wordSign w * he - 2 * hsq
    · ring
    · linear_combination 2 * (2 * (parentsAt w).odd.num + (parentsAt w).even.num) *
        (2 * wordSign w * he - 2 * hsq)

/-- The plane half-turn of the physical field: `f(Q_t - z) = f(z) - (H₀V)ᵗz + (H₀V)ᵗQ_t / 2`,
with `(H₀V)ᵗQ_t` even. -/
theorem halfTurn_physField (t : TileType) (hC : ∀ i j, 3 ≤ mixed (physGrid w t) i j)
    (z : Site) :
    invField (physGrid w t) (physCentre w t - z) =
      invField (physGrid w t) z - Tiles.dotS (physSlope w t) z +
        Tiles.dotS (physSlope w t) (physCentre w t) / 2 := by
  have h := halfTurn_physField_raw t hC z
  have h0 := halfTurn_physField_raw t hC 0
  simp only [sub_zero, Tiles.dotS, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero] at h0
  unfold Tiles.dotS at h ⊢
  omega

/-! ### Comparison with the tile half-turn of Lemma 8.4(b)

On the standards the centre is `v₁ + v₂ + (1, -1)` and the gradient is `a_{n/d,2} = (n, -d)`, the
centre `TileHalfTurnStd.cOdd`, `cEven` and slope `TileHalfTurnStd.aF` of `RawHT` in `Tiles/`. On
the alternates the centre is `v_{p,1} + 2 v_{p,2} + (1 ∓ e) v_{q,1} + v_{q,2} + (1, -1)` and the
gradient `2 a_{p,2} + a_{q,2}`, the `JointFamily.altD` and `altE` of `RawHT` in `Tiles/`. -/

theorem physCentre_P : physCentre w .P =
    Construction.texV1Odd (fracOdd w) + Construction.texV2 (fracOdd w) + ((1 : ℤ), (-1 : ℤ)) :=
  rfl

theorem physCentre_Q : physCentre w .Q =
    Construction.texV1Even (fracEven w) + Construction.texV2 (fracEven w) + ((1 : ℤ), (-1 : ℤ)) :=
  rfl

theorem physSlope_P : physSlope w .P = Tiles.offsetA (fracOdd w).num (fracOdd w).den true := by
  simp only [physSlope, physV, Construction.texV2, hZero_sub_add, Tiles.offsetA]

theorem physSlope_Q : physSlope w .Q = Tiles.offsetA (fracEven w).num (fracEven w).den true := by
  simp only [physSlope, physV, Construction.texV2, hZero_sub_add, Tiles.offsetA]

theorem physCentre_H : physCentre w .H =
    Construction.texV1Odd (parentsAt w).odd + (1 - wordSign w) •
      Construction.texV1Even (parentsAt w).even +
    ((2 : ℤ) • Construction.texV2 (parentsAt w).odd + Construction.texV2 (parentsAt w).even) +
    ((1 : ℤ), (-1 : ℤ)) :=
  rfl

theorem physCentre_J : physCentre w .J =
    Construction.texV1Odd (parentsAt w).odd + (1 + wordSign w) •
      Construction.texV1Even (parentsAt w).even +
    ((2 : ℤ) • Construction.texV2 (parentsAt w).odd + Construction.texV2 (parentsAt w).even) +
    ((1 : ℤ), (-1 : ℤ)) :=
  rfl

theorem physSlope_alt {t : TileType} (ht : t = .H ∨ t = .J) : physSlope w t =
    (2 : ℤ) • Tiles.offsetA (parentsAt w).odd.num (parentsAt w).odd.den true +
      Tiles.offsetA (parentsAt w).even.num (parentsAt w).even.den true := by
  rw [physSlope, physV_alt w ht, hZero_sub_add]
  simp only [Tiles.offsetA]
  ext <;> simp; ring

end HalfTurn

end FLatticePaper.Section9.SlopeGrid
