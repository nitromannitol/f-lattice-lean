import FLatticePaper.Section9.SlopeGrid.Lowered
import FLatticePaper.Plane.QuadraticGrowth

/-! # The slope grid: three columns (no forbidden set)

Proposition 9.1: the field `f = F - C(y+1,2)` read back from a grid function whose
mixed differences are at least three has no forbidden set, when `λ ≥ 3`.

Suppose `H` is forbidden and let `G = F - 1_H` be the lowered field, with column minima `n_s` and
slope values `D'`. Then `D ≤ D' ≤ D + 1`. The raised set `S = {D' > D}` is finite, since a raised
pair forces a lowered point of `H` on its active column, and nonempty, since otherwise `G ≥ W`,
impossible on an odd site of `H`. Center at `(i,j) ∈ S` maximizing `U - L` there, ties broken by
least `i + j`, and subtract the linear terms with the allowed floors `a, b` of the `i, j` slopes of
`L`. The centered offsets `A(k,l)` obey `A(0,1) ≤ 0`, `A(0,-1) ≤ -1`, `A(k,l) ≤ 2k - 1 + 3kl` for
`k ≥ 1`, `l ≤ 0` and `A(k,l) ≤ -1 + (1 + 3k) l` for `k ≤ -1`, `l ≥ 0`: inside `S` from the choice of
the center, outside `S` from the difference bounds of the grid function. Hence on the three
columns `0, 1, 2` (centered) `n_0(0), n_0(2), n_{-1}(0), n_1(2) ≥ 0` and `n_0(1) ≤ 0`; at an even
minimizer `(1, y)` of `n_0(1)` the horizontal inequality forces both horizontal readings to vanish,
and they are at least `-y` and `y`, so `y = 0`, contradicting parity.

The growth hypothesis of the proposition is not used: the bounds `m_s - 1 ≤ n_s ≤ m_s` already
give the existence of all extrema. -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper

/-! ### Arithmetic helpers -/

/-- `C(l,2) = l (l - 1) / 2`. -/
def tri2 (l : ℤ) : ℤ := l * (l - 1) / 2

theorem two_mul_tri2 (l : ℤ) : 2 * tri2 l = l * (l - 1) := by
  unfold tri2
  exact Int.mul_ediv_cancel' (even_iff_two_dvd.1 (Int.even_mul_pred_self l))

theorem tri2_add (j l : ℤ) : tri2 (j + l) = tri2 j + j * l + tri2 l := by
  have h1 := two_mul_tri2 (j + l)
  have h2 := two_mul_tri2 j
  have h3 := two_mul_tri2 l
  linarith

theorem Dfun_eq_tri2 (U : ℤ → ℤ → ℤ) (i j : ℤ) : Dfun U i j = i ^ 2 + tri2 j + U j i := rfl

/-- Summing forward differences bounded above by `c`. -/
theorem step_sum_le {f : ℤ → ℤ} {c : ℤ} (h : ∀ n, f (n + 1) - f n ≤ c) (m t : ℤ) (ht : 0 ≤ t) :
    f (m + t) - f m ≤ c * t := by
  induction t, ht using Int.leInduction with
  | base => simp
  | succ t _ ih =>
    have := h (m + t)
    rw [← add_assoc]
    linarith

/-- Summing backward along forward differences bounded below by `c`. -/
theorem step_sum_le_down {f : ℤ → ℤ} {c : ℤ} (h : ∀ n, c ≤ f (n + 1) - f n) (m t : ℤ)
    (ht : 0 ≤ t) : f (m - t) - f m ≤ -(c * t) := by
  induction t, ht using Int.leInduction with
  | base => simp
  | succ t _ ih =>
    have := h (m - (t + 1))
    rw [show m - (t + 1) + 1 = m - t by ring] at this
    linarith

/-- A finite nonempty set of pairs has a point maximizing `φ`, with least coordinate sum among
the maximizers. -/
theorem exists_center {S : Set (ℤ × ℤ)} (hS : S.Finite) (hne : S.Nonempty) (φ : ℤ × ℤ → ℚ) :
    ∃ c ∈ S, (∀ p ∈ S, φ p ≤ φ c) ∧ ∀ p ∈ S, p.1 + p.2 < c.1 + c.2 → φ p < φ c := by
  classical
  obtain ⟨c0, hc0, hmax⟩ := hS.toFinset.exists_max_image φ (by simpa using hne)
  obtain ⟨c, hcT, hmin⟩ := (hS.toFinset.filter fun p => φ p = φ c0).exists_min_image
    (fun p => p.1 + p.2) ⟨c0, Finset.mem_filter.2 ⟨hc0, rfl⟩⟩
  obtain ⟨hcS, hcv⟩ := Finset.mem_filter.1 hcT
  refine ⟨c, hS.mem_toFinset.1 hcS, fun p hp => ?_, fun p hp hlt => ?_⟩
  · rw [hcv]; exact hmax p (hS.mem_toFinset.2 hp)
  · rcases (hmax p (hS.mem_toFinset.2 hp)).lt_or_eq with h | h
    · rwa [hcv]
    · exact absurd (hmin p (Finset.mem_filter.2 ⟨hS.mem_toFinset.2 hp, h⟩)) (not_le.2 hlt)

/-- The horizontal differences of a grid function lie between the floor and the ceiling of the
row slope. -/
theorem row_steps {L : Profile} {U : ℤ → ℤ → ℤ} (hU : GridRules 1 2 L U) (i j : ℤ) :
    ⌊L.hslope i⌋ ≤ U (j + 1) i - U j i ∧ U (j + 1) i - U j i ≤ ⌈L.hslope i⌉ := by
  have h := hU.1.1 j i
  simp only [aFloor, aCeil, Nat.cast_one, div_one, one_mul] at h
  exact h

/-! ### The raised set -/

section Raised

variable {L : Profile} {U : ℤ → ℤ → ℤ} {H : Finset Site}
  (hU : GridRules 1 2 L U) (hC : ∀ i j, 3 ≤ mixed U i j) (hH : Forbidden (invField U) H)
include hU hC hH

/-- The raised set is nonempty: otherwise `G ≥ W`, impossible at an odd site of `H`. -/
theorem exists_raised (hne : H.Nonempty) : ∃ i j, lowD U H i j = Dfun U i j + 1 := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨w, hw, hwO⟩ : ∃ w ∈ H, ¬ EvenSite w := by
    by_cases hE : EvenSite z
    · have hin : incomingNeg z ∈ H ∨ incomingPos z ∈ H := by
        rcases binaryHeight_invField hU hC z with h0 | h1
        · exact hH.input_mem_of_height_zero hz h0
        · exact Or.inl (hH.inputs_mem_of_height_one hz h1).1
      rcases hin with h | h
      · refine ⟨_, h, ?_⟩
        simp only [incomingNeg, if_pos hE]
        unfold EvenSite at hE ⊢; omega
      · refine ⟨_, h, ?_⟩
        simp only [incomingPos, if_pos hE]
        unfold EvenSite at hE ⊢; omega
    · exact ⟨z, hz, hE⟩
  obtain ⟨x, y⟩ := w
  obtain ⟨s, h1, h2⟩ := exists_Ythr_bracket hU hC x y
  have hW := Wfun_eq hU hC h1.le h2
  have hF := Ffun_of_not_even (U := U) hwO
  have hlow := lowColMin_le (H := H) hU hC s x y
  unfold lowF lowInd at hlow
  rw [if_pos hw] at hlow
  obtain ⟨i, hi⟩ := exists_lowColMin_eq_lowD hU hC hH s x
  have := colMin_le hU hC s x i
  have := lowD_le_Dfun_add_one (H := H) hU hC i (s - i)
  exact ⟨i, s - i, by omega⟩

set_option linter.unusedSectionVars false in
/-- The raised set is finite: a raised pair forces a point of `H` on its active column, where
the two vertical neighbors bound `s`, and the pair is then determined by `s` and the column. -/
theorem raised_finite : Set.Finite {p : ℤ × ℤ | lowD U H p.1 p.2 = Dfun U p.1 p.2 + 1} := by
  let T : Set (ℤ × ℤ) := ⋃ z ∈ (H : Set Site),
    ⋃ s ∈ Set.Icc (Ffun U z - Ffun U (z.1, z.2 - 1)) (Ffun U (z.1, z.2 + 1) - Ffun U z),
      {p : ℤ × ℤ | p.1 + p.2 = s ∧ lEnd U p.1 p.2 = z.1}
  have hT : T.Finite := by
    refine H.finite_toSet.biUnion fun z _ => (Set.finite_Icc _ _).biUnion fun s _ => ?_
    refine Set.Subsingleton.finite ?_
    rintro p ⟨hp1, hp2⟩ q ⟨hq1, hq2⟩
    have a1 := lEnd_antidiag hU hC p.1 p.2
    have a2 := lEnd_antidiag hU hC q.1 q.2
    have := ractive_unique hU hC (x := z.1) (show p.1 + p.2 = q.1 + q.2 by omega)
      hp2.le (by omega) hq2.le (by omega)
    exact Prod.ext this (by omega)
  refine hT.subset ?_
  rintro ⟨i, j⟩ hp
  simp only [Set.mem_setOf_eq] at hp
  have ha : Active U i j (lEnd U i j) :=
    ⟨le_rfl, by have := lEnd_antidiag hU hC i j; omega⟩
  have e := colMin_pair hU hC (rfl : i + j = i + j) ha
  have h1 := lowD_le (H := H) hU hC i j (lEnd U i j)
  have h2 := colMin_sub_one_le_lowColMin (H := H) hU hC (i + j) (lEnd U i j)
  obtain ⟨y, hy⟩ := exists_lowColMin_eq (H := H) hU hC (i + j) (lEnd U i j)
  have f0 := (isLeast_colMin_F hU hC (i + j) (lEnd U i j)).2 ⟨y, rfl⟩
  have f1 := (isLeast_colMin_F hU hC (i + j) (lEnd U i j)).2 ⟨y + 1, rfl⟩
  have f2 := (isLeast_colMin_F hU hC (i + j) (lEnd U i j)).2 ⟨y - 1, rfl⟩
  simp only at f0 f1 f2
  rw [show (i + j) * (y + 1) = (i + j) * y + (i + j) by ring] at f1
  rw [show (i + j) * (y - 1) = (i + j) * y - (i + j) by ring] at f2
  have hmem : (lEnd U i j, y) ∈ H := by
    by_contra hn
    unfold lowF lowInd at hy
    rw [if_neg hn] at hy
    omega
  unfold lowF lowInd at hy
  rw [if_pos hmem] at hy
  simp only [T, Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_Icc, Finset.mem_coe]
  exact ⟨(lEnd U i j, y), hmem, i + j, ⟨by simp only; omega, by simp only; omega⟩, rfl, rfl⟩

end Raised

/-! ### The centered offsets -/

/-- The data of the center `(i₀, j₀)`: a raised pair maximizing `U - L` on the raised set, with
least `i + j` among the maximizers, and the allowed floors `a, b` of the `i, j` slopes of `L`
there. -/
structure CenterData (L : Profile) (U : ℤ → ℤ → ℤ) (H : Finset Site) (i0 j0 a b : ℤ) :
    Prop where
  raised : lowD U H i0 j0 = Dfun U i0 j0 + 1
  max : ∀ i j, lowD U H i j = Dfun U i j + 1 →
    (U j i : ℚ) - L.eval j i ≤ (U j0 i0 : ℚ) - L.eval j0 i0
  strict : ∀ i j, lowD U H i j = Dfun U i j + 1 → i + j < i0 + j0 →
    (U j i : ℚ) - L.eval j i < (U j0 i0 : ℚ) - L.eval j0 i0
  a_le : (a : ℚ) ≤ L.vslope j0
  a_lt : L.vslope j0 < a + 2
  col : ∀ i, a ≤ U j0 (i + 1) - U j0 i ∧ U j0 (i + 1) - U j0 i ≤ a + 2
  b_le : (b : ℚ) ≤ L.hslope i0
  b_lt : L.hslope i0 < b + 1

/-- The centered offset `A(k,l)`: the centered slope value `D'(i₀+k, j₀+l) - D'(i₀,j₀)` minus
the linear terms `(2 i₀ + a) k + (j₀ + b) l` and the quadratic part `k² + C(l,2)`. -/
noncomputable def Aoff (U : ℤ → ℤ → ℤ) (H : Finset Site) (i0 j0 a b k l : ℤ) : ℤ :=
  lowD U H (i0 + k) (j0 + l) - lowD U H i0 j0 - (2 * i0 + a) * k - (j0 + b) * l -
    (k ^ 2 + tri2 l)

theorem Aoff_eq (U : ℤ → ℤ → ℤ) (H : Finset Site) (i0 j0 a b k l : ℤ) :
    Aoff U H i0 j0 a b k l = U (j0 + l) (i0 + k) - U j0 i0 +
      (lowD U H (i0 + k) (j0 + l) - Dfun U (i0 + k) (j0 + l)) -
      (lowD U H i0 j0 - Dfun U i0 j0) - a * k - b * l := by
  have := tri2_add j0 l
  unfold Aoff
  rw [Dfun_eq_tri2, Dfun_eq_tri2]
  linarith

theorem Aoff_zero (U : ℤ → ℤ → ℤ) (H : Finset Site) (i0 j0 a b : ℤ) :
    Aoff U H i0 j0 a b 0 0 = 0 := by
  unfold Aoff tri2; simp

section Center

variable {L : Profile} {U : ℤ → ℤ → ℤ} {H : Finset Site}
  (hU : GridRules 1 2 L U) (hC : ∀ i j, 3 ≤ mixed U i j) (hlam : 3 ≤ L.lam)
  {i0 j0 a b : ℤ} (hX : CenterData L U H i0 j0 a b)

include hX in
/-- Inside the raised set: `A(k,l) ≤ λ k l + α k + β l`, strictly when `k + l < 0`. -/
theorem Aoff_inside (k l : ℤ)
    (hp : lowD U H (i0 + k) (j0 + l) = Dfun U (i0 + k) (j0 + l) + 1) :
    ((Aoff U H i0 j0 a b k l : ℤ) : ℚ) ≤
        L.lam * k * l + (L.vslope j0 - a) * k + (L.hslope i0 - b) * l ∧
      (k + l < 0 → ((Aoff U H i0 j0 a b k l : ℤ) : ℚ) <
        L.lam * k * l + (L.vslope j0 - a) * k + (L.hslope i0 - b) * l) := by
  have e := Aoff_eq U H i0 j0 a b k l
  rw [hp, hX.raised] at e
  have e' : Aoff U H i0 j0 a b k l = U (j0 + l) (i0 + k) - U j0 i0 - a * k - b * l := by
    omega
  rw [e']
  have h1 := hX.max _ _ hp
  have h2 := hX.strict _ _ hp
  unfold Profile.eval at h1 h2
  unfold Profile.vslope Profile.hslope
  push_cast at h1 h2 ⊢
  refine ⟨by linarith, fun hkl => ?_⟩
  have := h2 (by omega)
  linarith

include hU hC in
/-- The raised value at a pair is one or zero. -/
theorem raised_or (i j : ℤ) :
    lowD U H i j = Dfun U i j + 1 ∨ lowD U H i j = Dfun U i j := by
  have := Dfun_le_lowD (H := H) hU hC i j
  have := lowD_le_Dfun_add_one (H := H) hU hC i j
  omega

include hU hC hlam hX in
/-- `A(k,l) ≤ 2k - 1 + 3kl` for `k ≥ 1` and `l ≤ 0`. -/
theorem Aoff_le_pos (k l : ℤ) (hk : 1 ≤ k) (hl : l ≤ 0) :
    Aoff U H i0 j0 a b k l ≤ 2 * k - 1 + 3 * k * l := by
  rcases raised_or hU hC (i0 + k) (j0 + l) with hp | hp
  · obtain ⟨h1, -⟩ := Aoff_inside hX k l hp
    by_contra hlt
    have hlt' : ((2 * k + 3 * k * l : ℤ) : ℚ) ≤ ((Aoff U H i0 j0 a b k l : ℤ) : ℚ) := by
      exact_mod_cast (by omega : 2 * k + 3 * k * l ≤ Aoff U H i0 j0 a b k l)
    push_cast at hlt'
    have hk' : (1 : ℚ) ≤ k := by exact_mod_cast hk
    have hl' : (l : ℚ) ≤ 0 := by exact_mod_cast hl
    have p1 : (L.lam - 3) * ((k : ℚ) * l) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith)
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) hl')
    have p2 : 0 < (a + 2 - L.vslope j0) * (k : ℚ) :=
      mul_pos (by linarith [hX.a_lt]) (by linarith)
    have p3 : (L.hslope i0 - b) * (l : ℚ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith [hX.b_le]) hl'
    linarith
  · have e := Aoff_eq U H i0 j0 a b k l
    rw [hp, hX.raised] at e
    have c1 := step_sum_le (f := fun i => U j0 i) (c := a + 2) (fun n => (hX.col n).2) i0 k
      (by omega)
    have r1 := step_sum_le_down (f := fun j => U j (i0 + k)) (c := ⌊L.hslope (i0 + k)⌋)
      (fun n => (row_steps hU (i0 + k) n).1) j0 (-l) (by omega)
    simp only [sub_neg_eq_add] at c1 r1
    have fl : b + 3 * k ≤ ⌊L.hslope (i0 + k)⌋ := by
      refine Int.le_floor.2 ?_
      have hb := hX.b_le
      have hk' : (1 : ℚ) ≤ k := by exact_mod_cast hk
      have : 0 ≤ (L.lam - 3) * (k : ℚ) := mul_nonneg (by linarith) (by linarith)
      unfold Profile.hslope at *
      push_cast
      linarith
    have := mul_nonneg (sub_nonneg.2 fl) (show (0 : ℤ) ≤ -l by omega)
    nlinarith

include hU hC hlam hX in
/-- `A(k,l) ≤ -1 + (1 + 3k) l` for `k ≤ -1` and `l ≥ 0`. -/
theorem Aoff_le_neg (k l : ℤ) (hk : k ≤ -1) (hl : 0 ≤ l) :
    Aoff U H i0 j0 a b k l ≤ -1 + (1 + 3 * k) * l := by
  rcases raised_or hU hC (i0 + k) (j0 + l) with hp | hp
  · obtain ⟨h1, h2⟩ := Aoff_inside hX k l hp
    by_contra hlt
    have hlt' : (((1 + 3 * k) * l : ℤ) : ℚ) ≤ ((Aoff U H i0 j0 a b k l : ℤ) : ℚ) := by
      exact_mod_cast (by omega : (1 + 3 * k) * l ≤ Aoff U H i0 j0 a b k l)
    push_cast at hlt'
    have hk' : (k : ℚ) ≤ -1 := by exact_mod_cast hk
    have hl' : (0 : ℚ) ≤ l := by exact_mod_cast hl
    have p1 : (L.lam - 3) * ((k : ℚ) * l) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith)
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hl')
    have p2 : (L.vslope j0 - a) * (k : ℚ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith [hX.a_le]) (by linarith)
    rcases eq_or_lt_of_le hl with h0 | hpos
    · subst h0
      have := h2 (by omega)
      push_cast at this hlt' p1
      linarith
    · have hl1 : (1 : ℚ) ≤ l := by exact_mod_cast hpos
      have p3 : 0 < (b + 1 - L.hslope i0) * (l : ℚ) :=
        mul_pos (by linarith [hX.b_lt]) (by linarith)
      linarith
  · have e := Aoff_eq U H i0 j0 a b k l
    rw [hp, hX.raised] at e
    have c1 := step_sum_le_down (f := fun i => U j0 i) (c := a) (fun n => (hX.col n).1) i0 (-k)
      (by omega)
    have r1 := step_sum_le (f := fun j => U j (i0 + k)) (c := ⌈L.hslope (i0 + k)⌉)
      (fun n => (row_steps hU (i0 + k) n).2) j0 l hl
    simp only [sub_neg_eq_add] at c1 r1
    have cl : ⌈L.hslope (i0 + k)⌉ ≤ b + 1 + 3 * k := by
      refine Int.ceil_le.2 ?_
      have hb := hX.b_lt
      have hk' : (k : ℚ) ≤ -1 := by exact_mod_cast hk
      have : (L.lam - 3) * (k : ℚ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      unfold Profile.hslope at *
      push_cast
      linarith
    have := mul_nonneg (sub_nonneg.2 cl) hl
    nlinarith

include hU hC hX in
/-- `A(0,1) ≤ 0`. -/
theorem Aoff_zero_one : Aoff U H i0 j0 a b 0 1 ≤ 0 := by
  rcases raised_or hU hC (i0 + 0) (j0 + 1) with hp | hp
  · obtain ⟨h1, -⟩ := Aoff_inside hX 0 1 hp
    by_contra hlt
    have hlt' : ((1 : ℤ) : ℚ) ≤ ((Aoff U H i0 j0 a b 0 1 : ℤ) : ℚ) := by
      exact_mod_cast (by omega : 1 ≤ Aoff U H i0 j0 a b 0 1)
    push_cast at hlt' h1
    linarith [hX.b_lt]
  · have e := Aoff_eq U H i0 j0 a b 0 1
    rw [hp, hX.raised] at e
    have r := (row_steps hU i0 j0).2
    have cl : ⌈L.hslope i0⌉ ≤ b + 1 := Int.ceil_le.2 (by push_cast; linarith [hX.b_lt])
    simp only [add_zero] at e
    omega

include hU hC hX in
/-- `A(0,-1) ≤ -1`. -/
theorem Aoff_zero_neg_one : Aoff U H i0 j0 a b 0 (-1) ≤ -1 := by
  rcases raised_or hU hC (i0 + 0) (j0 + -1) with hp | hp
  · obtain ⟨-, h2⟩ := Aoff_inside hX 0 (-1) hp
    have := h2 (by omega)
    by_contra hlt
    have hlt' : ((0 : ℤ) : ℚ) ≤ ((Aoff U H i0 j0 a b 0 (-1) : ℤ) : ℚ) := by
      exact_mod_cast (by omega : 0 ≤ Aoff U H i0 j0 a b 0 (-1))
    push_cast at hlt' this
    linarith [hX.b_le]
  · have e := Aoff_eq U H i0 j0 a b 0 (-1)
    rw [hp, hX.raised] at e
    have r := (row_steps hU i0 (j0 + -1)).1
    rw [show j0 + -1 + 1 = j0 by ring] at r
    have fl : b ≤ ⌊L.hslope i0⌋ := Int.le_floor.2 hX.b_le
    simp only [add_zero] at e
    omega

/-! ### The three columns -/

set_option linter.unusedSectionVars false in
include hU hC hX in
/-- Reading a column minimum from the centered offsets: if `k² + C(σ-k,2) + A(k,σ-k) ≤ k x₀`
for all `k`, then the centered `n_σ(x₀)` is nonnegative. -/
theorem lowColMin_center_ge (hH : Forbidden (invField U) H) (σ x0 : ℤ)
    (hN : ∀ k, k ^ 2 + tri2 (σ - k) + Aoff U H i0 j0 a b k (σ - k) ≤ k * x0) :
    i0 * (2 * i0 + a - j0 - b + x0) - lowD U H i0 j0 - σ * (j0 + b) ≤
      lowColMin U H (i0 + j0 + σ) (2 * i0 + a - j0 - b + x0) := by
  obtain ⟨i, hi⟩ := exists_lowColMin_eq_lowD hU hC hH (i0 + j0 + σ) (2 * i0 + a - j0 - b + x0)
  have h := hN (i - i0)
  unfold Aoff at h
  rw [show i0 + (i - i0) = i by ring, show j0 + (σ - (i - i0)) = i0 + j0 + σ - i by ring] at h
  rw [hi]
  nlinarith

include hU hC hlam hX in
theorem center_col_zero : ∀ k, k ^ 2 + tri2 (0 - k) + Aoff U H i0 j0 a b k (0 - k) ≤ k * 0 := by
  intro k
  have t := two_mul_tri2 (0 - k)
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have := Aoff_le_neg hU hC hlam hX k (0 - k) (by omega) (by omega)
    have := mul_nonneg_of_nonpos_of_nonpos (show k ≤ 0 by omega) (show 3 * k + 1 ≤ 0 by omega)
    nlinarith
  · simp [Aoff_zero, tri2]
  · have := Aoff_le_pos hU hC hlam hX k (0 - k) (by omega) (by omega)
    have := mul_nonneg (show 0 ≤ k - 1 by omega) (show 0 ≤ 3 * k - 2 by omega)
    nlinarith

include hU hC hlam hX in
theorem center_col_two : ∀ k, k ^ 2 + tri2 (0 - k) + Aoff U H i0 j0 a b k (0 - k) ≤ k * 2 := by
  intro k
  have t := two_mul_tri2 (0 - k)
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have := Aoff_le_neg hU hC hlam hX k (0 - k) (by omega) (by omega)
    have := mul_nonneg_of_nonpos_of_nonpos (show 3 * k + 2 ≤ 0 by omega) (show k + 1 ≤ 0 by omega)
    nlinarith
  · simp [Aoff_zero, tri2]
  · have := Aoff_le_pos hU hC hlam hX k (0 - k) (by omega) (by omega)
    have := mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ 3 * k - 1 by omega)
    nlinarith

include hU hC hlam hX in
theorem center_col_zero_pred :
    ∀ k, k ^ 2 + tri2 (-1 - k) + Aoff U H i0 j0 a b k (-1 - k) ≤ k * 0 := by
  intro k
  have t := two_mul_tri2 (-1 - k)
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have := Aoff_le_neg hU hC hlam hX k (-1 - k) (by omega) (by omega)
    have := mul_nonneg_of_nonpos_of_nonpos (show 3 * k + 2 ≤ 0 by omega) (show k + 1 ≤ 0 by omega)
    nlinarith
  · have := Aoff_zero_neg_one hU hC hX
    have t1 : tri2 (-1) = 1 := by decide
    simp only [sub_zero, t1]
    omega
  · have := Aoff_le_pos hU hC hlam hX k (-1 - k) (by omega) (by omega)
    have := mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ 3 * k - 1 by omega)
    nlinarith

include hU hC hlam hX in
theorem center_col_two_succ :
    ∀ k, k ^ 2 + tri2 (1 - k) + Aoff U H i0 j0 a b k (1 - k) ≤ k * 2 := by
  intro k
  have t := two_mul_tri2 (1 - k)
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have := Aoff_le_neg hU hC hlam hX k (1 - k) (by omega) (by omega)
    have := mul_nonneg_of_nonpos_of_nonpos (show k ≤ 0 by omega) (show 3 * k + 1 ≤ 0 by omega)
    nlinarith
  · have := Aoff_zero_one hU hC hX
    have t1 : tri2 1 = 0 := by decide
    simp only [sub_zero, t1]
    omega
  · have := Aoff_le_pos hU hC hlam hX k (1 - k) (by omega) (by omega)
    have := mul_nonneg (show 0 ≤ k - 1 by omega) (show 0 ≤ 3 * k - 2 by omega)
    nlinarith

include hU hC hlam hX in
/-- The parity contradiction on the three centered columns. -/
theorem three_columns (hH : Forbidden (invField U) H) (ha2 : ∃ t, a = 2 * t) : False := by
  have n00 := lowColMin_center_ge hU hC hX hH 0 0 (center_col_zero hU hC hlam hX)
  have n02 := lowColMin_center_ge hU hC hX hH 0 2 (center_col_two hU hC hlam hX)
  have n10 := lowColMin_center_ge hU hC hX hH (-1) 0 (center_col_zero_pred hU hC hlam hX)
  have n12 := lowColMin_center_ge hU hC hX hH 1 2 (center_col_two_succ hU hC hlam hX)
  obtain ⟨y, hE, hy⟩ :=
    exists_even_lowColMin hU hC hH (i0 + j0 + 0) (2 * i0 + a - j0 - b + 1)
  have hD := lowD_le (H := H) hU hC i0 j0 (2 * i0 + a - j0 - b + 1)
  have he := lowF_even hU hC hH hE
  rw [show 2 * i0 + a - j0 - b + 1 - 1 = 2 * i0 + a - j0 - b + 0 by ring,
    show 2 * i0 + a - j0 - b + 1 + 1 = 2 * i0 + a - j0 - b + 2 by ring] at he
  have l1 := lowColMin_le (H := H) hU hC (i0 + j0 + 0) (2 * i0 + a - j0 - b + 0) y
  have l2 := lowColMin_le (H := H) hU hC (i0 + j0 + 0) (2 * i0 + a - j0 - b + 2) y
  have l3 := lowColMin_le (H := H) hU hC (i0 + j0 + -1) (2 * i0 + a - j0 - b + 0) y
  have l4 := lowColMin_le (H := H) hU hC (i0 + j0 + 1) (2 * i0 + a - j0 - b + 2) y
  rw [add_zero] at hy
  have y1 : y ≤ j0 + b := by nlinarith
  have y2 : j0 + b ≤ y := by nlinarith
  obtain ⟨t, rfl⟩ := ha2
  unfold EvenSite at hE
  simp only at hE
  omega

end Center

/-! ### The proposition -/

/-- Proposition 9.1, in the form proved: if `U` obeys the grid rules in the physical
chart, every mixed difference of `D` is at least three and `λ ≥ 3`, then the field
`f = F - C(y+1,2)` read back from `U` has no forbidden set. -/
theorem noForbidden_invField_of_gridRules {L : Profile} (hlam : 3 ≤ L.lam)
    {U : ℤ → ℤ → ℤ} (hU : GridRules 1 2 L U) (hC : ∀ i j, 3 ≤ mixed U i j) :
    NoForbidden (invField U) := by
  intro H hne hH
  obtain ⟨i1, j1, hr⟩ := exists_raised hU hC hH hne
  obtain ⟨⟨i0, j0⟩, hc, hmax, hstr⟩ := exists_center (raised_finite hU hC hH)
    ⟨(i1, j1), hr⟩ (fun p => (U p.2 p.1 : ℚ) - L.eval p.2 p.1)
  have hX : CenterData L U H i0 j0 (aFloor 2 (L.vslope j0)) (aFloor 1 (L.hslope i0)) := by
    have fa := Int.floor_le (L.vslope j0 / 2)
    have fa' := Int.lt_floor_add_one (L.vslope j0 / 2)
    have fb := Int.floor_le (L.hslope i0)
    have fb' := Int.lt_floor_add_one (L.hslope i0)
    refine ⟨hc, fun i j h => hmax (i, j) h, fun i j h hlt => hstr (i, j) h hlt, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [aFloor, Nat.cast_ofNat]; push_cast; linarith
    · simp only [aFloor, Nat.cast_ofNat]; push_cast; linarith
    · intro i
      have h := hU.1.2 j0 i
      have hc' : aCeil 2 (L.vslope j0) ≤ aFloor 2 (L.vslope j0) + 2 := by
        simp only [aFloor, aCeil, Nat.cast_ofNat]
        have := Int.ceil_le_floor_add_one (L.vslope j0 / 2)
        omega
      omega
    · simp only [aFloor, Nat.cast_one, div_one, one_mul]; exact fb
    · simp only [aFloor, Nat.cast_one, div_one, one_mul]; exact fb'
  exact three_columns hU hC hlam hX hH
    ⟨⌊L.vslope j0 / 2⌋, by simp only [aFloor, Nat.cast_ofNat]⟩

/-- Proposition 9.1: under the hypotheses of the inverse lemma, quadratic growth
implies that the field `f` read back from the grid function has no forbidden set. -/
theorem noForbidden_invField {L : Profile} (_hL : Admissible 1 2 L) (hlam : 3 ≤ L.lam)
    {U : ℤ → ℤ → ℤ} (hU : IsGridFun 1 2 L U) (hC : ∀ i j, 3 ≤ mixed U i j)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (_hM : M 0 0 < 0 ∧ 0 < 1 + M 1 1)
    (_hg : HasQuadraticGrowth (invField U) M) : NoForbidden (invField U) :=
  noForbidden_invField_of_gridRules hlam hU.1 hC

end FLatticePaper.Section9.SlopeGrid
