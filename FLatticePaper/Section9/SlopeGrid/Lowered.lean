import FLatticePaper.Section9.SlopeGrid.Inverse

/-! # The slope grid: the lowered field and its slope grid

Let `f = F - C(y+1,2)` be the field read back from a grid function `U` whose mixed differences
are at least three, and let `H` be a forbidden set for `f`. The lowered field
`G = F - 1_H` (that is, `g + C(y+1,2)` with `g = f - 1_H`) is superharmonic in the shifted
sense: its horizontal second difference at even sites is at most zero and its vertical second
difference at odd sites is at most one.

Its column minima `n_s(x) = min_y (G(x,y) - s y)` exist and satisfy `m_s - 1 ≤ n_s ≤ m_s`; each is
attained at an even site, so `n_s` is concave in `x`. Its slope values
`D'(i,j) = min_x (i x - n_{i+j}(x))` exist and satisfy `D ≤ D' ≤ D + 1`, and every `n_s(x)` equals
`i x - D'(i, s-i)` for a supporting integer slope `i`. -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper

/-- The indicator of `H` at `(x, y)`. -/
def lowInd (H : Finset Site) (x y : ℤ) : ℤ := if (x, y) ∈ H then 1 else 0

/-- The lowered field `G = F - 1_H`. -/
noncomputable def lowF (U : ℤ → ℤ → ℤ) (H : Finset Site) (x y : ℤ) : ℤ :=
  Ffun U (x, y) - lowInd H x y

/-- The set whose infimum is `n_s(x)`. -/
def lowColMinSet (U : ℤ → ℤ → ℤ) (H : Finset Site) (s x : ℤ) : Set ℤ :=
  Set.range fun y : ℤ => lowF U H x y - s * y

/-- The column minimum `n_s(x) = min_y (G(x,y) - s y)` of the lowered field. -/
noncomputable def lowColMin (U : ℤ → ℤ → ℤ) (H : Finset Site) (s x : ℤ) : ℤ :=
  sInf (lowColMinSet U H s x)

/-- The set whose infimum is `D'(i,j)`. -/
def lowDSet (U : ℤ → ℤ → ℤ) (H : Finset Site) (i j : ℤ) : Set ℤ :=
  Set.range fun x : ℤ => i * x - lowColMin U H (i + j) x

/-- The slope value `D'(i,j) = min_x (i x - n_{i+j}(x))` of the lowered field. -/
noncomputable def lowD (U : ℤ → ℤ → ℤ) (H : Finset Site) (i j : ℤ) : ℤ := sInf (lowDSet U H i j)

theorem lowInd_bounds (H : Finset Site) (x y : ℤ) : 0 ≤ lowInd H x y ∧ lowInd H x y ≤ 1 := by
  unfold lowInd; split_ifs <;> omega

/-! ### Concave integer sequences -/

/-- A concave integer sequence lies below the line through `x` with its forward difference
at `x` as slope. -/
theorem concave_le_support {φ : ℤ → ℤ} (hφ : ∀ x, φ (x - 1) + φ (x + 1) ≤ 2 * φ x) (x : ℤ) :
    ∀ x', φ x' ≤ φ x + (φ (x + 1) - φ x) * (x' - x) := by
  intro x'
  rcases le_total x x' with h | h
  · suffices φ x' ≤ φ x + (φ (x + 1) - φ x) * (x' - x) ∧
        φ (x' + 1) - φ x' ≤ φ (x + 1) - φ x from this.1
    induction x', h using Int.leInduction with
    | base => constructor <;> nlinarith
    | succ n _ ih =>
      have c := hφ (n + 1)
      simp only [add_sub_cancel_right] at c
      constructor
      · have e : (φ (x + 1) - φ x) * (n + 1 - x) =
          (φ (x + 1) - φ x) * (n - x) + (φ (x + 1) - φ x) := by ring
        rw [e]; linarith [ih.1, ih.2]
      · linarith [ih.2]
  · suffices φ x' ≤ φ x + (φ (x + 1) - φ x) * (x' - x) ∧
        φ (x + 1) - φ x ≤ φ x' - φ (x' - 1) from this.1
    induction x', h using Int.leInductionDown with
    | base =>
      have c := hφ x
      constructor <;> nlinarith
    | pred n _ ih =>
      have c := hφ (n - 1)
      simp only [sub_add_cancel] at c
      constructor
      · have e : (φ (x + 1) - φ x) * (n - 1 - x) =
          (φ (x + 1) - φ x) * (n - x) - (φ (x + 1) - φ x) := by ring
        rw [e]; linarith [ih.1, ih.2]
      · linarith [ih.2]

section Lowered

variable {L : Profile} {U : ℤ → ℤ → ℤ} {H : Finset Site}
  (hU : GridRules 1 2 L U) (hC : ∀ i j, 3 ≤ mixed U i j)

/-! ### Superharmonicity of the lowered field -/

include hU hC in
/-- At an even site the horizontal second difference of `G = F - 1_H` is at most zero. -/
theorem lowF_even (hH : Forbidden (invField U) H) {x y : ℤ} (hE : EvenSite (x, y)) :
    lowF U H (x - 1) y + lowF U H (x + 1) y ≤ 2 * lowF U H x y := by
  have hb := binaryHeight_invField hU hC (x, y)
  have hd : (x, y) ∈ H → height (invField U) (x, y) < incomingDegree H (x, y) := hH (x, y)
  unfold height laplacian at hb hd
  unfold incomingDegree at hd
  simp only [incomingNeg, incomingPos, if_pos hE] at hb hd
  unfold invField at hb hd
  simp only at hb hd
  unfold lowF lowInd
  by_cases h0 : (x, y) ∈ H
  · have hd := hd h0
    simp only [h0, if_true]
    rcases hb with hb | hb <;> split_ifs at hd ⊢ <;> omega
  · clear hd
    simp only [h0, if_false]
    rcases hb with hb | hb <;> split_ifs <;> omega

include hU hC in
/-- At an odd site the vertical second difference of `G = F - 1_H` is at most one. -/
theorem lowF_odd (hH : Forbidden (invField U) H) {x y : ℤ} (hO : ¬ EvenSite (x, y)) :
    lowF U H x (y - 1) + lowF U H x (y + 1) ≤ 2 * lowF U H x y + 1 := by
  have hb := binaryHeight_invField hU hC (x, y)
  have hd : (x, y) ∈ H → height (invField U) (x, y) < incomingDegree H (x, y) := hH (x, y)
  unfold height laplacian at hb hd
  unfold incomingDegree at hd
  simp only [incomingNeg, incomingPos, if_neg hO] at hb hd
  unfold invField at hb hd
  simp only at hb hd
  rw [tri_pred, tri_succ] at hb hd
  unfold lowF lowInd
  by_cases h0 : (x, y) ∈ H
  · have hd := hd h0
    simp only [h0, if_true]
    rcases hb with hb | hb <;> split_ifs at hd ⊢ <;> omega
  · clear hd
    simp only [h0, if_false]
    rcases hb with hb | hb <;> split_ifs <;> omega

/-! ### The column minima `n_s` -/

include hU hC in
theorem lowColMinSet_bddBelow (s x : ℤ) : BddBelow (lowColMinSet U H s x) := by
  refine ⟨colMin U s x - 1, ?_⟩
  rintro _ ⟨y, rfl⟩
  have := (isLeast_colMin_F hU hC s x).2 ⟨y, rfl⟩
  have := lowInd_bounds H x y
  simp only at *
  unfold lowF
  omega

include hU hC in
theorem lowColMin_le (s x y : ℤ) : lowColMin U H s x ≤ lowF U H x y - s * y :=
  csInf_le (lowColMinSet_bddBelow hU hC s x) ⟨y, rfl⟩

include hU hC in
/-- The column minimum `n_s(x)` is attained. -/
theorem exists_lowColMin_eq (s x : ℤ) : ∃ y, lowF U H x y - s * y = lowColMin U H s x := by
  have := Int.csInf_mem (s := lowColMinSet U H s x) ⟨_, ⟨0, rfl⟩⟩
    (lowColMinSet_bddBelow hU hC s x)
  obtain ⟨y, hy⟩ := this
  exact ⟨y, hy⟩

include hU hC in
/-- `m_s(x) - 1 ≤ n_s(x)`. -/
theorem colMin_sub_one_le_lowColMin (s x : ℤ) : colMin U s x - 1 ≤ lowColMin U H s x := by
  obtain ⟨y, hy⟩ := exists_lowColMin_eq (H := H) hU hC s x
  have := (isLeast_colMin_F hU hC s x).2 ⟨y, rfl⟩
  have := lowInd_bounds H x y
  simp only at *
  unfold lowF at hy
  omega

include hU hC in
/-- `n_s(x) ≤ m_s(x)`. -/
theorem lowColMin_le_colMin (s x : ℤ) : lowColMin U H s x ≤ colMin U s x := by
  obtain ⟨y, hy⟩ := (isLeast_colMin_F hU hC s x).1
  have h1 := lowColMin_le (H := H) hU hC s x y
  have := lowInd_bounds H x y
  simp only at hy
  unfold lowF at h1
  omega

include hU hC in
/-- A column minimum of the lowered field is attained at an even site: at an odd minimum the
two adjacent excesses sum to at most one. -/
theorem exists_even_lowColMin (hH : Forbidden (invField U) H) (s x : ℤ) :
    ∃ y, EvenSite (x, y) ∧ lowF U H x y - s * y = lowColMin U H s x := by
  obtain ⟨y, hy⟩ := exists_lowColMin_eq (H := H) hU hC s x
  by_cases hE : EvenSite (x, y)
  · exact ⟨y, hE, hy⟩
  · have h1 := lowColMin_le (H := H) hU hC s x (y - 1)
    have h2 := lowColMin_le (H := H) hU hC s x (y + 1)
    have h3 := lowF_odd hU hC hH hE
    have e1 : s * (y - 1) = s * y - s := by ring
    have e2 : s * (y + 1) = s * y + s := by ring
    rw [e1] at h1
    rw [e2] at h2
    by_cases hm : lowF U H x (y - 1) - s * (y - 1) = lowColMin U H s x
    · refine ⟨y - 1, ?_, hm⟩
      unfold EvenSite at hE ⊢; simp only at hE ⊢; omega
    · refine ⟨y + 1, ?_, ?_⟩
      · unfold EvenSite at hE ⊢; simp only at hE ⊢; omega
      · rw [e1] at hm; rw [e2]; omega

include hU hC in
/-- Concavity of `n_s` in `x`. -/
theorem lowColMin_concave (hH : Forbidden (invField U) H) (s x : ℤ) :
    lowColMin U H s (x - 1) + lowColMin U H s (x + 1) ≤ 2 * lowColMin U H s x := by
  obtain ⟨y, hE, hy⟩ := exists_even_lowColMin hU hC hH s x
  have h1 := lowColMin_le (H := H) hU hC s (x - 1) y
  have h2 := lowColMin_le (H := H) hU hC s (x + 1) y
  have h3 := lowF_even hU hC hH hE
  omega

/-! ### The slope values `D'` -/

include hU hC in
theorem lowDSet_bddBelow (i j : ℤ) : BddBelow (lowDSet U H i j) := by
  refine ⟨Dfun U i j, ?_⟩
  rintro _ ⟨x, rfl⟩
  have := lowColMin_le_colMin (H := H) hU hC (i + j) x
  have := colMin_le_pair hU hC (s := i + j) (x := x) (i := i) (j := j) rfl
  simp only
  omega

include hU hC in
theorem lowD_le (i j x : ℤ) : lowD U H i j ≤ i * x - lowColMin U H (i + j) x :=
  csInf_le (lowDSet_bddBelow hU hC i j) ⟨x, rfl⟩

include hU hC in
/-- `D ≤ D'`. -/
theorem Dfun_le_lowD (i j : ℤ) : Dfun U i j ≤ lowD U H i j := by
  refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
  rintro _ ⟨x, rfl⟩
  have := lowColMin_le_colMin (H := H) hU hC (i + j) x
  have := colMin_le_pair hU hC (s := i + j) (x := x) (i := i) (j := j) rfl
  simp only
  omega

include hU hC in
/-- `D' ≤ D + 1`, tested at an active column of `(i,j)`. -/
theorem lowD_le_Dfun_add_one (i j : ℤ) : lowD U H i j ≤ Dfun U i j + 1 := by
  have ha : Active U i j (lEnd U i j) := ⟨le_rfl, by have := lEnd_antidiag hU hC i j; omega⟩
  have e := colMin_pair hU hC (rfl : i + j = i + j) ha
  have := lowD_le (H := H) hU hC i j (lEnd U i j)
  have := colMin_sub_one_le_lowColMin (H := H) hU hC (i + j) (lEnd U i j)
  omega

include hU hC in
/-- Every column minimum of the lowered field is read from its slope values with a supporting
integer slope: `n_s(x) = i x - D'(i, s-i)` for some `i`. -/
theorem exists_lowColMin_eq_lowD (hH : Forbidden (invField U) H) (s x : ℤ) :
    ∃ i, lowColMin U H s x = i * x - lowD U H i (s - i) := by
  set i := lowColMin U H s (x + 1) - lowColMin U H s x
  refine ⟨i, ?_⟩
  have hsup := concave_le_support (lowColMin_concave hU hC hH s) x
  have : lowD U H i (s - i) = i * x - lowColMin U H s x := by
    refine IsLeast.csInf_eq ⟨⟨x, by simp only [add_sub_cancel]⟩, ?_⟩
    rintro _ ⟨x', rfl⟩
    have := hsup x'
    simp only [add_sub_cancel]
    nlinarith
  omega

end Lowered

end FLatticePaper.Section9.SlopeGrid
