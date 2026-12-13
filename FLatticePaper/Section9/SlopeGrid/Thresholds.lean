import FLatticePaper.Section9.SlopeGrid.Defs

/-! # The slope grid: extrema, active intervals and thresholds

Throughout, `U` satisfies the local grid rules in the physical chart (horizontal unit `1`,
vertical unit `2`) and every mixed difference `C = mixed U` is at least three. Write `p⁺, p⁻`
and `q⁺, q⁻` for the forward and backward differences of `D = Dfun U` in `i` and in `j`, and
`A = p⁺ - p⁻`, `B = q⁺ - q⁻`. Then `0 ≤ A ≤ 4`, `0 ≤ B ≤ 2`, `B ≥ 1` or an even integer lies
strictly between `p⁻` and `p⁺`, and both `C(i-1,j)` and `C(i,j-1)` dominate `A` and `B`.

Along `i + j = s` the second difference of `D` is at most `-1`, so the minimum `m_s(x)` exists
and `(i, j)` attains it exactly on the active interval `[l(i,j), l(i-1,j+1)]`, where
`l(i,j) = D(i+1,j-1) - D(i,j)`. The thresholds `Y_s(x) = m_s(x) - m_{s+1}(x)` drop by zero or one
per step in `x`, are given at an active pair by `Y_{s-1} = min(q⁻, p⁻ - x)` and
`Y_s = max(q⁺, p⁺ - x)`, increase strictly in `s`, and `s` attains the maximum `W(x,y)` exactly
for `Y_{s-1}(x) ≤ y ≤ Y_s(x)`. -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper

/-! ### Strictly convex integer sequences -/

section Convex

variable {φ : ℤ → ℤ}

/-- The forward differences of a strictly convex sequence grow by at least one per step. -/
theorem cvx_diff_mono (hφ : ∀ i, φ i - φ (i - 1) + 1 ≤ φ (i + 1) - φ i) {m n : ℤ}
    (h : m ≤ n) : φ (m + 1) - φ m + (n - m) ≤ φ (n + 1) - φ n := by
  induction n, h using Int.leInduction with
  | base => omega
  | succ n _ ih =>
    have := hφ (n + 1)
    simp only [add_sub_cancel_right] at this
    omega

/-- A point where the backward difference is nonpositive and the forward difference is
nonnegative minimizes a strictly convex sequence. -/
theorem cvx_le_of_local (hφ : ∀ i, φ i - φ (i - 1) + 1 ≤ φ (i + 1) - φ i) {i : ℤ}
    (h1 : φ i - φ (i - 1) ≤ 0) (h2 : 0 ≤ φ (i + 1) - φ i) (k : ℤ) : φ i ≤ φ k := by
  rcases le_total i k with hik | hki
  · induction k, hik using Int.leInduction with
    | base => exact le_rfl
    | succ n hn ih =>
      have := cvx_diff_mono hφ hn
      omega
  · induction k, hki using Int.leInductionDown with
    | base => exact le_rfl
    | pred n hn ih =>
      have := cvx_diff_mono hφ (show n - 1 ≤ i - 1 by omega)
      simp only [sub_add_cancel] at this
      omega

/-- The minimizers of a strictly convex sequence are the points with nonpositive backward and
nonnegative forward difference. -/
theorem cvx_min_iff (hφ : ∀ i, φ i - φ (i - 1) + 1 ≤ φ (i + 1) - φ i) (i : ℤ) :
    (∀ k, φ i ≤ φ k) ↔ φ i - φ (i - 1) ≤ 0 ∧ 0 ≤ φ (i + 1) - φ i := by
  refine ⟨fun h => ⟨by have := h (i - 1); omega, by have := h (i + 1); omega⟩,
    fun h => cvx_le_of_local hφ h.1 h.2⟩

/-- A strictly convex sequence has a point with negative backward and nonnegative forward
difference. -/
theorem cvx_exists (hφ : ∀ i, φ i - φ (i - 1) + 1 ≤ φ (i + 1) - φ i) :
    ∃ i, φ i - φ (i - 1) < 0 ∧ 0 ≤ φ (i + 1) - φ i := by
  classical
  obtain ⟨lb, hlb, hmin⟩ := Int.exists_least_of_bdd (P := fun i => 0 ≤ φ (i + 1) - φ i)
    ⟨-|φ 1 - φ 0|, fun z hz => by
      by_contra hlt
      have := cvx_diff_mono hφ (show z ≤ 0 by have := abs_nonneg (φ 1 - φ 0); omega)
      have := le_abs_self (φ 1 - φ 0)
      rw [zero_add] at *
      omega⟩
    ⟨|φ 1 - φ 0|, by
      have := cvx_diff_mono hφ (abs_nonneg (φ 1 - φ 0))
      have := neg_abs_le (φ 1 - φ 0)
      rw [zero_add] at *
      omega⟩
  refine ⟨lb, ?_, hlb⟩
  by_contra h
  have := hmin (lb - 1) (by simp only [sub_add_cancel]; omega)
  omega

/-- The point with negative backward and nonnegative forward difference is unique. -/
theorem cvx_unique (hφ : ∀ i, φ i - φ (i - 1) + 1 ≤ φ (i + 1) - φ i) {i i' : ℤ}
    (h1 : φ i - φ (i - 1) < 0) (h2 : 0 ≤ φ (i + 1) - φ i)
    (h1' : φ i' - φ (i' - 1) < 0) (h2' : 0 ≤ φ (i' + 1) - φ i') : i = i' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := cvx_diff_mono hφ (show i ≤ i' - 1 by omega)
    simp only [sub_add_cancel] at this
    omega
  · have := cvx_diff_mono hφ (show i' ≤ i - 1 by omega)
    simp only [sub_add_cancel] at this
    omega

end Convex

/-! ### The differences of `D` -/

/-- `p⁺(i,j)`: the forward difference of `D` in `i`. -/
def pFwd (U : ℤ → ℤ → ℤ) (i j : ℤ) : ℤ := Dfun U (i + 1) j - Dfun U i j

/-- `p⁻(i,j)`: the backward difference of `D` in `i`. -/
def pBwd (U : ℤ → ℤ → ℤ) (i j : ℤ) : ℤ := Dfun U i j - Dfun U (i - 1) j

/-- `q⁺(i,j)`: the forward difference of `D` in `j`. -/
def qFwd (U : ℤ → ℤ → ℤ) (i j : ℤ) : ℤ := Dfun U i (j + 1) - Dfun U i j

/-- `q⁻(i,j)`: the backward difference of `D` in `j`. -/
def qBwd (U : ℤ → ℤ → ℤ) (i j : ℤ) : ℤ := Dfun U i j - Dfun U i (j - 1)

/-- `A = p⁺ - p⁻`, the second difference of `D` in `i`. -/
def Agap (U : ℤ → ℤ → ℤ) (i j : ℤ) : ℤ := pFwd U i j - pBwd U i j

/-- `B = q⁺ - q⁻`, the second difference of `D` in `j`. -/
def Bgap (U : ℤ → ℤ → ℤ) (i j : ℤ) : ℤ := qFwd U i j - qBwd U i j

/-- `l(i,j) = D(i+1,j-1) - D(i,j)`, the left end of the active interval of `(i,j)`. -/
def lEnd (U : ℤ → ℤ → ℤ) (i j : ℤ) : ℤ := Dfun U (i + 1) (j - 1) - Dfun U i j

/-- The pair `(i,j)` attains `m_{i+j}(x)`: `l(i,j) ≤ x ≤ l(i-1,j+1)`. -/
def Active (U : ℤ → ℤ → ℤ) (i j x : ℤ) : Prop := lEnd U i j ≤ x ∧ x ≤ lEnd U (i - 1) (j + 1)

/-- The threshold `Y_s(x) = m_s(x) - m_{s+1}(x)`. -/
noncomputable def Ythr (U : ℤ → ℤ → ℤ) (s x : ℤ) : ℤ := colMin U s x - colMin U (s + 1) x

section Local

variable {L : Profile} {U : ℤ → ℤ → ℤ}

theorem Dfun_i_diff (i j : ℤ) :
    Dfun U (i + 1) j - Dfun U i j = 2 * i + 1 + (U j (i + 1) - U j i) := by
  unfold Dfun; ring

theorem Dfun_j_diff (i j : ℤ) : Dfun U i (j + 1) - Dfun U i j = j + (U (j + 1) i - U j i) := by
  unfold Dfun
  have : (j + 1) * (j + 1 - 1) = j * (j - 1) + j * 2 := by ring
  rw [this, Int.add_mul_ediv_right _ _ (by norm_num : (2 : ℤ) ≠ 0)]
  ring

theorem pFwd_eq (i j : ℤ) : pFwd U i j = 2 * i + 1 + (U j (i + 1) - U j i) := Dfun_i_diff i j

theorem pBwd_eq (i j : ℤ) : pBwd U i j = 2 * i - 1 + (U j i - U j (i - 1)) := by
  have := Dfun_i_diff (U := U) (i - 1) j
  simp only [sub_add_cancel] at this
  unfold pBwd; omega

theorem qFwd_eq (i j : ℤ) : qFwd U i j = j + (U (j + 1) i - U j i) := Dfun_j_diff i j

theorem qBwd_eq (i j : ℤ) : qBwd U i j = j - 1 + (U j i - U (j - 1) i) := by
  have := Dfun_j_diff (U := U) i (j - 1)
  simp only [sub_add_cancel] at this
  unfold qBwd; omega

/-- The mixed difference of `D` is the mixed difference of `U`. -/
theorem mixed_eq (i j : ℤ) :
    mixed U i j = U (j + 1) (i + 1) - U (j + 1) i - U j (i + 1) + U j i := by
  unfold mixed Dfun; ring

theorem mixed_pred_i (i j : ℤ) :
    mixed U (i - 1) j =
      Dfun U i (j + 1) - Dfun U i j - Dfun U (i - 1) (j + 1) + Dfun U (i - 1) j := by
  unfold mixed; simp only [sub_add_cancel]

theorem mixed_pred_j (i j : ℤ) :
    mixed U i (j - 1) =
      Dfun U (i + 1) j - Dfun U (i + 1) (j - 1) - Dfun U i j + Dfun U i (j - 1) := by
  unfold mixed; simp only [sub_add_cancel]

/-- Horizontal differences of `U` on a row lie in an interval of length one. -/
theorem hstep_bounds (hU : GridRules 1 2 L U) (i : ℤ) :
    ∃ lo : ℤ, ∀ j, lo ≤ U (j + 1) i - U j i ∧ U (j + 1) i - U j i ≤ lo + 1 := by
  refine ⟨⌊L.hslope i⌋, fun j => ?_⟩
  have h := hU.1.1 j i
  simp only [aFloor, aCeil, Nat.cast_one, div_one, one_mul] at h
  have := Int.ceil_le_floor_add_one (L.hslope i)
  omega

/-- Vertical differences of `U` on a column lie between two consecutive even integers, or are
constant and even. -/
theorem vstep_bounds (hU : GridRules 1 2 L U) (j : ℤ) :
    ∃ lo hi : ℤ, lo ≤ hi ∧ hi ≤ lo + 1 ∧
      ∀ i, 2 * lo ≤ U j (i + 1) - U j i ∧ U j (i + 1) - U j i ≤ 2 * hi := by
  refine ⟨⌊L.vslope j / 2⌋, ⌈L.vslope j / 2⌉, Int.floor_le_ceil _,
    Int.ceil_le_floor_add_one _, fun i => ?_⟩
  have h := hU.1.2 j i
  simp only [aFloor, aCeil, Nat.cast_ofNat] at h
  exact h

/-- `0 ≤ A ≤ 4`. -/
theorem Agap_bounds (hU : GridRules 1 2 L U) (i j : ℤ) : 0 ≤ Agap U i j ∧ Agap U i j ≤ 4 := by
  obtain ⟨lo, hi, h1, h2, hv⟩ := vstep_bounds hU j
  have a := hv i
  have b := hv (i - 1)
  simp only [sub_add_cancel] at b
  unfold Agap; rw [pFwd_eq, pBwd_eq]; omega

/-- `0 ≤ B ≤ 2`. -/
theorem Bgap_bounds (hU : GridRules 1 2 L U) (i j : ℤ) : 0 ≤ Bgap U i j ∧ Bgap U i j ≤ 2 := by
  obtain ⟨lo, hh⟩ := hstep_bounds hU i
  have a := hh j
  have b := hh (j - 1)
  simp only [sub_add_cancel] at b
  unfold Bgap; rw [qFwd_eq, qBwd_eq]; omega

/-- Support: `B ≥ 1`, or an even integer lies strictly between `p⁻` and `p⁺`. -/
theorem Bgap_or_even (hU : GridRules 1 2 L U) (i j : ℤ) :
    1 ≤ Bgap U i j ∨ ∃ k : ℤ, pBwd U i j < 2 * k ∧ 2 * k < pFwd U i j := by
  rcases hU.2 j i with ⟨k, hk1, hk2⟩ | ⟨k, hk1, hk2⟩
  · left
    simp only [Nat.cast_one, one_mul] at hk1 hk2
    unfold Bgap; rw [qFwd_eq, qBwd_eq]; omega
  · right
    simp only [Nat.cast_ofNat] at hk1 hk2
    refine ⟨i + k, ?_, ?_⟩
    · rw [pBwd_eq]; omega
    · rw [pFwd_eq]; omega

variable (hU : GridRules 1 2 L U) (hC : ∀ i j, 3 ≤ mixed U i j)
include hU hC

/-- `A ≤ C(i-1,j)`. -/
theorem Agap_le_mixed_pred_i (i j : ℤ) : Agap U i j ≤ mixed U (i - 1) j := by
  obtain ⟨lo, hi, h1, h2, hv⟩ := vstep_bounds hU j
  obtain ⟨lo', hi', h1', h2', hv'⟩ := vstep_bounds hU (j + 1)
  have a := hv i
  have b := hv (i - 1)
  have a' := hv' i
  have b' := hv' (i - 1)
  have c := hC i j
  have c' := hC (i - 1) j
  rw [mixed_eq] at c c' ⊢
  simp only [sub_add_cancel] at b b' c c' ⊢
  unfold Agap; rw [pFwd_eq, pBwd_eq]; omega

/-- `A ≤ C(i,j-1)`. -/
theorem Agap_le_mixed_pred_j (i j : ℤ) : Agap U i j ≤ mixed U i (j - 1) := by
  obtain ⟨lo, hi, h1, h2, hv⟩ := vstep_bounds hU j
  obtain ⟨lo', hi', h1', h2', hv'⟩ := vstep_bounds hU (j - 1)
  have a := hv i
  have b := hv (i - 1)
  have a' := hv' i
  have b' := hv' (i - 1)
  have c := hC i (j - 1)
  have c' := hC (i - 1) (j - 1)
  rw [mixed_eq] at c c' ⊢
  simp only [sub_add_cancel] at b b' c c' ⊢
  unfold Agap; rw [pFwd_eq, pBwd_eq]; omega

/-- Domination: both `C(i-1,j)` and `C(i,j-1)` are at least `A` and `B`. -/
theorem max_gap_le_min_mixed (i j : ℤ) :
    max (Agap U i j) (Bgap U i j) ≤ min (mixed U (i - 1) j) (mixed U i (j - 1)) := by
  have := Agap_le_mixed_pred_i hU hC i j
  have := Agap_le_mixed_pred_j hU hC i j
  have := (Bgap_bounds hU i j).2
  have := hC (i - 1) j
  have := hC i (j - 1)
  omega

/-- Strict concavity along `i + j = s`: `D(i+1,j-1) - 2 D(i,j) + D(i-1,j+1) ≤ -1`, that is
`l(i,j) + 1 ≤ l(i-1,j+1)`. -/
theorem lEnd_antidiag (i j : ℤ) : lEnd U i j + 1 ≤ lEnd U (i - 1) (j + 1) := by
  have h1 := Agap_le_mixed_pred_i hU hC i j
  have h2 := (Bgap_bounds hU i j).2
  have h3 := hC i (j - 1)
  rw [mixed_pred_i] at h1
  rw [mixed_pred_j] at h3
  unfold Agap pFwd pBwd at h1
  unfold Bgap qFwd qBwd at h2
  unfold lEnd; simp only [sub_add_cancel, add_sub_cancel_right]
  omega

/-- The left end grows weakly under `j ↦ j + 1`, by `C(i,j-1) - B`. -/
theorem lEnd_le_succ_j (i j : ℤ) : lEnd U i j ≤ lEnd U i (j + 1) := by
  have h2 := (Bgap_bounds hU i j).2
  have h3 := hC i (j - 1)
  rw [mixed_pred_j] at h3
  unfold Bgap qFwd qBwd at h2
  unfold lEnd; simp only [add_sub_cancel_right]
  omega

/-- The left end grows weakly under `i ↦ i - 1`, by `C(i,j-1) - A`. -/
theorem lEnd_le_pred_i (i j : ℤ) : lEnd U i j ≤ lEnd U (i - 1) j := by
  have h1 := Agap_le_mixed_pred_j hU hC i j
  rw [mixed_pred_j] at h1
  unfold Agap pFwd pBwd at h1
  unfold lEnd; simp only [sub_add_cancel]
  omega

end Local

/-! ### The column minima -/

/-- The sequence `i ↦ i x - D(i, s-i)` whose minimum is `m_s(x)`. -/
def colPhi (U : ℤ → ℤ → ℤ) (s x i : ℤ) : ℤ := i * x - Dfun U i (s - i)

theorem colPhi_succ_sub (U : ℤ → ℤ → ℤ) (s x i : ℤ) :
    colPhi U s x (i + 1) - colPhi U s x i = x - lEnd U i (s - i) := by
  unfold colPhi lEnd
  rw [show s - (i + 1) = s - i - 1 by ring]
  ring

theorem colPhi_sub_pred (U : ℤ → ℤ → ℤ) (s x i : ℤ) :
    colPhi U s x i - colPhi U s x (i - 1) = x - lEnd U (i - 1) (s - i + 1) := by
  unfold colPhi lEnd
  rw [show s - (i - 1) = s - i + 1 by ring, sub_add_cancel, add_sub_cancel_right]
  ring

section ColMin

variable {L : Profile} {U : ℤ → ℤ → ℤ} (hU : GridRules 1 2 L U) (hC : ∀ i j, 3 ≤ mixed U i j)
include hU hC

theorem colPhi_convex (s x : ℤ) (i : ℤ) :
    colPhi U s x i - colPhi U s x (i - 1) + 1 ≤ colPhi U s x (i + 1) - colPhi U s x i := by
  rw [colPhi_succ_sub, colPhi_sub_pred]
  have := lEnd_antidiag hU hC i (s - i)
  omega

/-- The set defining `m_s(x)` is bounded below. -/
theorem colMinSet_bddBelow (s x : ℤ) : BddBelow (colMinSet U s x) := by
  obtain ⟨i, h1, h2⟩ := cvx_exists (colPhi_convex hU hC s x)
  refine ⟨colPhi U s x i, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact cvx_le_of_local (colPhi_convex hU hC s x) h1.le h2 k

theorem colMin_le (s x i : ℤ) : colMin U s x ≤ i * x - Dfun U i (s - i) :=
  csInf_le (colMinSet_bddBelow hU hC s x) ⟨i, rfl⟩

/-- Attainment: `m_s(x) = i x - D(i, s-i)` exactly when `l(i,s-i) ≤ x ≤ l(i-1,s-i+1)`. -/
theorem colMin_eq_iff (s x i : ℤ) :
    colMin U s x = i * x - Dfun U i (s - i) ↔
      lEnd U i (s - i) ≤ x ∧ x ≤ lEnd U (i - 1) (s - i + 1) := by
  have key := cvx_min_iff (colPhi_convex hU hC s x) i
  rw [colPhi_succ_sub, colPhi_sub_pred] at key
  constructor
  · intro h
    have := key.1 (fun k => by
      have := colMin_le hU hC s x k
      unfold colPhi; omega)
    omega
  · intro h
    have hle := key.2 (by omega)
    refine IsLeast.csInf_eq ⟨⟨i, rfl⟩, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hle k

theorem colMin_le_pair {s x i j : ℤ} (h : i + j = s) : colMin U s x ≤ i * x - Dfun U i j := by
  obtain rfl : j = s - i := by omega
  exact colMin_le hU hC s x i

/-- An active pair attains the minimum. -/
theorem colMin_pair {s x i j : ℤ} (h : i + j = s) (ha : Active U i j x) :
    colMin U s x = i * x - Dfun U i j := by
  obtain rfl : j = s - i := by omega
  exact (colMin_eq_iff hU hC s x i).2 ha

/-- At every `s, x` some pair on `i + j = s` is active at both `x` and `x + 1`. -/
theorem exists_ractive (s x : ℤ) :
    ∃ i j, i + j = s ∧ lEnd U i j ≤ x ∧ x + 1 ≤ lEnd U (i - 1) (j + 1) := by
  obtain ⟨i, h1, h2⟩ := cvx_exists (colPhi_convex hU hC s x)
  rw [colPhi_succ_sub] at h2
  rw [colPhi_sub_pred] at h1
  exact ⟨i, s - i, by ring, by omega, by omega⟩

theorem exists_active (s x : ℤ) : ∃ i j, i + j = s ∧ Active U i j x := by
  obtain ⟨i, j, h, h1, h2⟩ := exists_ractive hU hC s x
  exact ⟨i, j, h, h1, by omega⟩

/-- On a line `i + j = s`, at most one pair satisfies `l(i,j) ≤ x < l(i-1,j+1)`. -/
theorem ractive_unique {x i j i' j' : ℤ} (hs : i + j = i' + j') (h1 : lEnd U i j ≤ x)
    (h2 : x < lEnd U (i - 1) (j + 1)) (h1' : lEnd U i' j' ≤ x)
    (h2' : x < lEnd U (i' - 1) (j' + 1)) : i = i' := by
  generalize hs' : i + j = s at hs
  have hc := colPhi_convex hU hC s x
  obtain rfl : j = s - i := by omega
  obtain rfl : j' = s - i' := by omega
  have e1 := colPhi_succ_sub U s x i
  have e2 := colPhi_sub_pred U s x i
  have e3 := colPhi_succ_sub U s x i'
  have e4 := colPhi_sub_pred U s x i'
  exact cvx_unique hc (by omega) (by omega) (by omega) (by omega)

/-- The right difference of `m_s` at `x` is the index of the pair active at `x` and `x + 1`. -/
theorem colMin_succ_sub {s x i j : ℤ} (h : i + j = s) (h1 : lEnd U i j ≤ x)
    (h2 : x + 1 ≤ lEnd U (i - 1) (j + 1)) : colMin U s (x + 1) - colMin U s x = i := by
  rw [colMin_pair hU hC h ⟨h1, by omega⟩, colMin_pair hU hC h ⟨by omega, h2⟩]
  ring

/-- From a pair active at `x` and `x + 1` on `i + j = s`, one of its two successors is such a
pair on `i + j = s + 1`. -/
theorem ractive_succ {x i j : ℤ} (h1 : lEnd U i j ≤ x) (h2 : x + 1 ≤ lEnd U (i - 1) (j + 1)) :
    (lEnd U (i + 1) j ≤ x ∧ x + 1 ≤ lEnd U i (j + 1)) ∨
      (lEnd U i (j + 1) ≤ x ∧ x + 1 ≤ lEnd U (i - 1) (j + 1 + 1)) := by
  have a := lEnd_le_pred_i hU hC (i + 1) j
  have b := lEnd_le_succ_j hU hC (i - 1) (j + 1)
  simp only [add_sub_cancel_right] at a
  omega

/-- The horizontal second difference of `m_s` is `0` or `-1`; it is `0` exactly when one pair
is active at `x - 1`, `x` and `x + 1`. -/
theorem colMin_hsecond (s x : ℤ) :
    (colMin U s (x + 1) + colMin U s (x - 1) = 2 * colMin U s x ∧
      ∃ i j, i + j = s ∧ lEnd U i j ≤ x - 1 ∧ x + 1 ≤ lEnd U (i - 1) (j + 1)) ∨
    colMin U s (x + 1) + colMin U s (x - 1) + 1 = 2 * colMin U s x := by
  obtain ⟨i, j, h, h1, h2⟩ := exists_ractive hU hC s (x - 1)
  simp only [sub_add_cancel] at h2
  have e1 := colMin_succ_sub hU hC h h1 (by simpa using h2)
  simp only [sub_add_cancel] at e1
  rcases lt_or_eq_of_le h2 with h3 | h3
  · left
    have e2 := colMin_succ_sub hU hC h (by omega) h3
    exact ⟨by omega, i, j, h, h1, h3⟩
  · right
    have a := lEnd_antidiag hU hC (i - 1) (j + 1)
    have e2 := colMin_succ_sub hU hC (s := s) (x := x) (i := i - 1) (j := j + 1) (by omega)
      (by omega) (by omega)
    omega

/-! ### The thresholds -/

/-- `Y_s = max(q⁺, p⁺ - x)` at an active pair `(i,j)` with `i + j = s`. -/
theorem Ythr_active_fwd {x i j : ℤ} (ha : Active U i j x) :
    Ythr U (i + j) x = max (qFwd U i j) (pFwd U i j - x) := by
  have m0 := colMin_pair hU hC rfl ha
  have m1 := colMin_le_pair hU hC (s := i + j + 1) (x := x) (i := i + 1) (j := j) (by ring)
  have m2 := colMin_le_pair hU hC (s := i + j + 1) (x := x) (i := i) (j := j + 1) (by ring)
  have a := lEnd_le_pred_i hU hC (i + 1) j
  have b := lEnd_le_succ_j hU hC (i - 1) (j + 1)
  simp only [add_sub_cancel_right] at a
  have e : (i + 1) * x = i * x + x := by ring
  unfold Ythr pFwd qFwd
  obtain ⟨h1, h2⟩ := ha
  rcases le_or_gt x (lEnd U i (j + 1)) with h | h
  · have := colMin_pair hU hC (s := i + j + 1) (x := x) (i := i + 1) (j := j) (by ring)
      ⟨by omega, by simpa using h⟩
    omega
  · have := colMin_pair hU hC (s := i + j + 1) (x := x) (i := i) (j := j + 1) (by ring)
      ⟨by omega, by omega⟩
    omega

/-- `Y_{s-1} = min(q⁻, p⁻ - x)` at an active pair `(i,j)` with `i + j = s`. -/
theorem Ythr_active_bwd {x i j : ℤ} (ha : Active U i j x) :
    Ythr U (i + j - 1) x = min (qBwd U i j) (pBwd U i j - x) := by
  have m0 := colMin_pair hU hC rfl ha
  have m1 := colMin_le_pair hU hC (s := i + j - 1) (x := x) (i := i - 1) (j := j) (by ring)
  have m2 := colMin_le_pair hU hC (s := i + j - 1) (x := x) (i := i) (j := j - 1) (by ring)
  have a := lEnd_le_succ_j hU hC i (j - 1)
  have b := lEnd_le_pred_i hU hC (i - 1) (j + 1)
  simp only [sub_add_cancel] at a
  have e : (i - 1) * x = i * x - x := by ring
  unfold Ythr pBwd qBwd
  rw [sub_add_cancel]
  obtain ⟨h1, h2⟩ := ha
  rcases le_or_gt x (lEnd U (i - 1) j) with h | h
  · have := colMin_pair hU hC (s := i + j - 1) (x := x) (i := i) (j := j - 1) (by ring)
      ⟨by omega, by simpa using h⟩
    omega
  · have := colMin_pair hU hC (s := i + j - 1) (x := x) (i := i - 1) (j := j) (by ring)
      ⟨by omega, by omega⟩
    omega

/-- The thresholds increase strictly in `s`: `Y_s - Y_{s-1} ≥ max(A,B) ≥ 1`. -/
theorem Ythr_strict (s x : ℤ) : Ythr U (s - 1) x + 1 ≤ Ythr U s x := by
  obtain ⟨i, j, rfl, ha⟩ := exists_active hU hC s x
  rw [Ythr_active_fwd hU hC ha, Ythr_active_bwd hU hC ha]
  have hA := Agap_bounds hU i j
  have hB := Bgap_bounds hU i j
  have hS := Bgap_or_even hU i j
  unfold Agap at hA
  unfold Bgap at hB hS
  omega

/-- The thresholds drop by zero or one per step in `x`. -/
theorem Ythr_step (s x : ℤ) :
    Ythr U s (x + 1) = Ythr U s x ∨ Ythr U s (x + 1) = Ythr U s x - 1 := by
  obtain ⟨i, j, h, h1, h2⟩ := exists_ractive hU hC s x
  have e0 := colMin_succ_sub hU hC h h1 h2
  unfold Ythr
  rcases ractive_succ hU hC h1 h2 with ⟨a, b⟩ | ⟨a, b⟩
  · have := colMin_succ_sub hU hC (s := s + 1) (by omega) a (by simpa using b)
    omega
  · have := colMin_succ_sub hU hC (s := s + 1) (by omega) a b
    omega

/-- The thresholds grow at least linearly in `s`. -/
theorem Ythr_mono {s t : ℤ} (x : ℤ) (h : t ≤ s) : Ythr U t x + (s - t) ≤ Ythr U s x := by
  induction s, h using Int.leInduction with
  | base => omega
  | succ n _ ih =>
    have := Ythr_strict hU hC (n + 1) x
    simp only [add_sub_cancel_right] at this
    omega

/-! ### The maximum over `s` -/

/-- The sequence `s ↦ -(m_s(x) + s y)`, convex since the thresholds increase strictly. -/
noncomputable def wPhi (U : ℤ → ℤ → ℤ) (x y s : ℤ) : ℤ := -(colMin U s x + s * y)

omit hU hC in
theorem wPhi_succ_sub (x y s : ℤ) : wPhi U x y (s + 1) - wPhi U x y s = Ythr U s x - y := by
  unfold wPhi Ythr; ring

omit hU hC in
theorem wPhi_sub_pred (x y s : ℤ) : wPhi U x y s - wPhi U x y (s - 1) = Ythr U (s - 1) x - y := by
  unfold wPhi Ythr; rw [sub_add_cancel]; ring

theorem wPhi_convex (x y s : ℤ) :
    wPhi U x y s - wPhi U x y (s - 1) + 1 ≤ wPhi U x y (s + 1) - wPhi U x y s := by
  rw [wPhi_succ_sub, wPhi_sub_pred]
  have := Ythr_strict hU hC s x
  omega

/-- The set defining `W(x,y)` is bounded above. -/
theorem wSet_bddAbove (x y : ℤ) : BddAbove (wSet U x y) := by
  obtain ⟨s, h1, h2⟩ := cvx_exists (wPhi_convex hU hC x y)
  refine ⟨colMin U s x + s * y, ?_⟩
  rintro _ ⟨k, rfl⟩
  have := cvx_le_of_local (wPhi_convex hU hC x y) h1.le h2 k
  unfold wPhi at this
  simp only
  omega

theorem le_Wfun (x y s : ℤ) : colMin U s x + s * y ≤ Wfun U x y :=
  le_csSup (wSet_bddAbove hU hC x y) ⟨s, rfl⟩

/-- `W(x,y) = m_s(x) + s y` exactly when `Y_{s-1}(x) ≤ y ≤ Y_s(x)`. -/
theorem Wfun_eq_iff (x y s : ℤ) :
    Wfun U x y = colMin U s x + s * y ↔ Ythr U (s - 1) x ≤ y ∧ y ≤ Ythr U s x := by
  have key := cvx_min_iff (wPhi_convex hU hC x y) s
  rw [wPhi_succ_sub, wPhi_sub_pred] at key
  constructor
  · intro h
    have := key.1 (fun k => by
      have := le_Wfun hU hC x y k
      unfold wPhi; omega)
    omega
  · intro h
    have hle := key.2 (by omega)
    refine IsGreatest.csSup_eq ⟨⟨s, rfl⟩, ?_⟩
    rintro _ ⟨k, rfl⟩
    have := hle k
    unfold wPhi at this
    simp only
    omega

theorem Wfun_eq {x y s : ℤ} (h1 : Ythr U (s - 1) x ≤ y) (h2 : y ≤ Ythr U s x) :
    Wfun U x y = colMin U s x + s * y :=
  (Wfun_eq_iff hU hC x y s).2 ⟨h1, h2⟩

/-- Some `s` has `Y_{s-1}(x) < y ≤ Y_s(x)`. -/
theorem exists_Ythr_bracket (x y : ℤ) : ∃ s, Ythr U (s - 1) x < y ∧ y ≤ Ythr U s x := by
  obtain ⟨s, h1, h2⟩ := cvx_exists (wPhi_convex hU hC x y)
  rw [wPhi_succ_sub] at h2
  rw [wPhi_sub_pred] at h1
  exact ⟨s, by omega, by omega⟩

end ColMin

end FLatticePaper.Section9.SlopeGrid
