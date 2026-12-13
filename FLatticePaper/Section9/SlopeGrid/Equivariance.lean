import FLatticePaper.Section9.SlopeGrid.Grid

/-! # Equivariance of the grid function

Translating the profile by `(n, c)` in `(j, i)` and adding an affine function with allowed
coefficients (`α i` with `b ∣ α`, `β j` with `a ∣ β`, integral constant) transports the grid
rules, the axes and the bounded deficit, hence the grid function; likewise the reversal through
`(n, c)`. This gives the periods of the grid function from those of the profile.

The change of chart `(j, i) ↦ (p - i, j + q)` exchanges horizontal and vertical index steps,
hence the units `a` and `b`: it carries the grid function in units `(a, b)` of a profile to
the grid function in units `(b, a)` of the exchanged profile `Profile.swapChart`. With
`(a, b) = (1, 2)` this is the passage from chart one to chart two, `ξ = l - 2 i, η = j + k`, in
the index coordinates `(ξ / 2, η)` of chart two.

The mixed differences of `D` under translation and reversal are `mixed_shiftGrid` and
`mixed_reverseGrid` in `SlopeGrid/Moves.lean`. -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper

/-! ### Allowed floors and ceilings -/

theorem aFloor_add_int {m : ℕ} {t : ℤ} (h : (m : ℤ) ∣ t) (x : ℚ) :
    aFloor m (x + t) = aFloor m x + t := by
  obtain ⟨s, rfl⟩ := h
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp [aFloor]
  have hm' : (m : ℚ) ≠ 0 := by positivity
  unfold aFloor
  rw [show (x + ((m * s : ℤ) : ℚ)) / m = x / m + (s : ℤ) by push_cast; field_simp,
    Int.floor_add_intCast]
  ring

theorem aCeil_add_int {m : ℕ} {t : ℤ} (h : (m : ℤ) ∣ t) (x : ℚ) :
    aCeil m (x + t) = aCeil m x + t := by
  obtain ⟨s, rfl⟩ := h
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp [aCeil]
  have hm' : (m : ℚ) ≠ 0 := by positivity
  unfold aCeil
  rw [show (x + ((m * s : ℤ) : ℚ)) / m = x / m + (s : ℤ) by push_cast; field_simp,
    Int.ceil_add_intCast]
  ring

theorem aFloor_neg (m : ℕ) (x : ℚ) : aFloor m (-x) = -aCeil m x := by
  unfold aFloor aCeil
  rw [neg_div, Int.floor_neg]
  ring

theorem aCeil_neg (m : ℕ) (x : ℚ) : aCeil m (-x) = -aFloor m x := by
  unfold aFloor aCeil
  rw [neg_div, Int.ceil_neg]
  ring

/-- A value is allowed exactly when its translate by an allowed integer is. -/
theorem allowed_add_iff {m : ℕ} {t : ℤ} (h : (m : ℤ) ∣ t) (x : ℚ) :
    (∃ k : ℤ, x + t = (m : ℚ) * k) ↔ ∃ k : ℤ, x = (m : ℚ) * k := by
  obtain ⟨s, rfl⟩ := h
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k - s, by push_cast at hk ⊢; linear_combination hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + s, by push_cast; linear_combination hk⟩

/-- A value is allowed exactly when its opposite is. -/
theorem allowed_neg_iff (m : ℕ) (x : ℚ) :
    (∃ k : ℤ, -x = (m : ℚ) * k) ↔ ∃ k : ℤ, x = (m : ℚ) * k := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨-k, by push_cast; linear_combination -hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨-k, by push_cast; linear_combination -hk⟩

/-- A profile is determined by its values. -/
theorem Profile.ext_eval {L M : Profile} (h : ∀ j i, L.eval j i = M.eval j i) : L = M := by
  have h00 := h 0 0
  have h10 := h 1 0
  have h01 := h 0 1
  have h11 := h 1 1
  cases L
  cases M
  simp only [Profile.eval] at h00 h10 h01 h11
  push_cast at h00 h10 h01 h11
  simp only [Profile.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-! ### Translation -/

section Shift

variable {a b : ℕ} {L : Profile} {n c α β K : ℤ}

theorem hslope_shift (L : Profile) (n c α β K i : ℤ) :
    (L.shift n c α β K).hslope i = L.hslope (i - c) + β := by
  simp only [Profile.shift, Profile.hslope]; push_cast; ring

theorem vslope_shift (L : Profile) (n c α β K j : ℤ) :
    (L.shift n c α β K).vslope j = L.vslope (j - n) + α := by
  simp only [Profile.shift, Profile.vslope]; push_cast; ring

theorem onAxis_shift_iff (hα : (b : ℤ) ∣ α) (hβ : (a : ℤ) ∣ β) (j i : ℤ) :
    OnAxis a b (L.shift n c α β K) j i ↔ OnAxis a b L (j - n) (i - c) := by
  unfold OnAxis IsHAxis IsVAxis
  rw [hslope_shift, vslope_shift, allowed_add_iff hβ, allowed_add_iff hα]

/-- Translation with allowed affine terms preserves admissibility. -/
theorem admissible_shift (h : Admissible a b L) (hα : (b : ℤ) ∣ α) (hβ : (a : ℤ) ∣ β) :
    Admissible a b (L.shift n c α β K) where
  a_pos := h.a_pos
  b_pos := h.b_pos
  exists_axis := by
    obtain ⟨j, i, hji⟩ := h.exists_axis
    refine ⟨j + n, i + c, (onAxis_shift_iff hα hβ _ _).2 ?_⟩
    simpa using hji
  integral := by
    intro j i hji
    obtain ⟨k, hk⟩ := h.integral _ _ ((onAxis_shift_iff hα hβ _ _).1 hji)
    exact ⟨k + α * (i - c) + β * (j - n) + K, by rw [Profile.eval_shift, hk]; push_cast; ring⟩

/-- Translation with allowed affine terms carries grid functions to grid functions. -/
theorem isGridFun_shift {U : ℤ → ℤ → ℤ} (hU : IsGridFun a b L U) (hα : (b : ℤ) ∣ α)
    (hβ : (a : ℤ) ∣ β) :
    IsGridFun a b (L.shift n c α β K) (shiftGrid U n c α β K) := by
  obtain ⟨⟨⟨hh, hv⟩, hs⟩, hax, B, hB⟩ := hU
  refine ⟨⟨⟨fun j i => ?_, fun j i => ?_⟩, fun j i => ?_⟩, fun j i hji => ?_, B, fun j i => ?_⟩
  · have := hh (j - n) (i - c)
    rw [hslope_shift, aFloor_add_int hβ, aCeil_add_int hβ]
    simp only [shiftGrid, show j + 1 - n = j - n + 1 by ring]
    constructor <;> linarith
  · have := hv (j - n) (i - c)
    rw [vslope_shift, aFloor_add_int hα, aCeil_add_int hα]
    simp only [shiftGrid, show i + 1 - c = i - c + 1 by ring]
    constructor <;> linarith
  · simp only [shiftGrid, show j + 1 - n = j - n + 1 by ring, show j - 1 - n = j - n - 1 by ring,
      show i + 1 - c = i - c + 1 by ring, show i - 1 - c = i - c - 1 by ring]
    rcases hs (j - n) (i - c) with ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩
    · obtain ⟨s, rfl⟩ := hβ
      exact Or.inl ⟨k + s, by linarith, by linarith⟩
    · obtain ⟨s, rfl⟩ := hα
      exact Or.inr ⟨k + s, by linarith, by linarith⟩
  · rw [Profile.eval_shift, ← hax _ _ ((onAxis_shift_iff hα hβ _ _).1 hji)]
    simp only [shiftGrid]; push_cast; ring
  · rw [Profile.eval_shift]
    have := hB (j - n) (i - c)
    simp only [shiftGrid]; push_cast
    convert this using 2; ring

/-- The grid function commutes with translation by allowed affine terms. -/
theorem gridFun_shift (h : Admissible a b L) (hα : (b : ℤ) ∣ α) (hβ : (a : ℤ) ∣ β) :
    gridFun a b (L.shift n c α β K) = shiftGrid (gridFun a b L) n c α β K :=
  (eq_gridFun (admissible_shift h hα hβ) (isGridFun_shift (gridFun_spec h) hα hβ)).symm

end Shift

/-! ### Reversal -/

section Reverse

variable {a b : ℕ} {L : Profile} {n c α β K : ℤ}

theorem hslope_reverse (L : Profile) (n c α β K i : ℤ) :
    (L.reverse n c α β K).hslope i = -L.hslope (c - i) + (-β : ℤ) := by
  simp only [Profile.reverse, Profile.hslope]; push_cast; ring

theorem vslope_reverse (L : Profile) (n c α β K j : ℤ) :
    (L.reverse n c α β K).vslope j = -L.vslope (n - j) + (-α : ℤ) := by
  simp only [Profile.reverse, Profile.vslope]; push_cast; ring

theorem onAxis_reverse_iff (hα : (b : ℤ) ∣ α) (hβ : (a : ℤ) ∣ β) (j i : ℤ) :
    OnAxis a b (L.reverse n c α β K) j i ↔ OnAxis a b L (n - j) (c - i) := by
  unfold OnAxis IsHAxis IsVAxis
  rw [hslope_reverse, vslope_reverse, allowed_add_iff (dvd_neg.2 hβ),
    allowed_add_iff (dvd_neg.2 hα), allowed_neg_iff, allowed_neg_iff]

/-- Reversal with allowed affine terms preserves admissibility. -/
theorem admissible_reverse (h : Admissible a b L) (hα : (b : ℤ) ∣ α) (hβ : (a : ℤ) ∣ β) :
    Admissible a b (L.reverse n c α β K) where
  a_pos := h.a_pos
  b_pos := h.b_pos
  exists_axis := by
    obtain ⟨j, i, hji⟩ := h.exists_axis
    refine ⟨n - j, c - i, (onAxis_reverse_iff hα hβ _ _).2 ?_⟩
    simpa using hji
  integral := by
    intro j i hji
    obtain ⟨k, hk⟩ := h.integral _ _ ((onAxis_reverse_iff hα hβ _ _).1 hji)
    exact ⟨k - α * i - β * j + K, by rw [Profile.eval_reverse, hk]; push_cast; ring⟩

/-- Reversal with allowed affine terms carries grid functions to grid functions. -/
theorem isGridFun_reverse {U : ℤ → ℤ → ℤ} (hU : IsGridFun a b L U) (hα : (b : ℤ) ∣ α)
    (hβ : (a : ℤ) ∣ β) :
    IsGridFun a b (L.reverse n c α β K) (reverseGrid U n c α β K) := by
  obtain ⟨⟨⟨hh, hv⟩, hs⟩, hax, B, hB⟩ := hU
  refine ⟨⟨⟨fun j i => ?_, fun j i => ?_⟩, fun j i => ?_⟩, fun j i hji => ?_, B, fun j i => ?_⟩
  · have := hh (n - j - 1) (c - i)
    rw [hslope_reverse, aFloor_add_int (dvd_neg.2 hβ), aCeil_add_int (dvd_neg.2 hβ),
      aFloor_neg, aCeil_neg]
    simp only [reverseGrid, show n - (j + 1) = n - j - 1 by ring,
      show n - j - 1 + 1 = n - j by ring] at this ⊢
    constructor <;> linarith
  · have := hv (n - j) (c - i - 1)
    rw [vslope_reverse, aFloor_add_int (dvd_neg.2 hα), aCeil_add_int (dvd_neg.2 hα),
      aFloor_neg, aCeil_neg]
    simp only [reverseGrid, show c - (i + 1) = c - i - 1 by ring,
      show c - i - 1 + 1 = c - i by ring] at this ⊢
    constructor <;> linarith
  · simp only [reverseGrid, show n - (j + 1) = n - j - 1 by ring,
      show n - (j - 1) = n - j + 1 by ring, show c - (i + 1) = c - i - 1 by ring,
      show c - (i - 1) = c - i + 1 by ring]
    rcases hs (n - j) (c - i) with ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩
    · obtain ⟨s, rfl⟩ := hβ
      exact Or.inl ⟨-k - s, by linarith, by linarith⟩
    · obtain ⟨s, rfl⟩ := hα
      exact Or.inr ⟨-k - s, by linarith, by linarith⟩
  · rw [Profile.eval_reverse, ← hax _ _ ((onAxis_reverse_iff hα hβ _ _).1 hji)]
    simp only [reverseGrid]; push_cast; ring
  · rw [Profile.eval_reverse]
    have := hB (n - j) (c - i)
    simp only [reverseGrid]; push_cast
    convert this using 2; ring

/-- The grid function commutes with reversal by allowed affine terms. -/
theorem gridFun_reverse (h : Admissible a b L) (hα : (b : ℤ) ∣ α) (hβ : (a : ℤ) ∣ β) :
    gridFun a b (L.reverse n c α β K) = reverseGrid (gridFun a b L) n c α β K :=
  (eq_gridFun (admissible_reverse h hα hβ) (isGridFun_reverse (gridFun_spec h) hα hβ)).symm

end Reverse

/-! ### Horizontal reflection -/

/-- Horizontal reflection of a grid function through `n` with an added affine function:
`U'(j, i) = U(n - j, i) + α i + β j + K`. -/
def hReflectGrid (U : ℤ → ℤ → ℤ) (n α β K : ℤ) (j i : ℤ) : ℤ :=
  U (n - j) i + α * i + β * j + K

/-- The profile transformed as `hReflectGrid`: its value at `(j, i)` is
`L(n - j, i) + α i + β j + K`; the mixed coefficient is negated. -/
def Profile.hReflect (L : Profile) (n α β K : ℤ) : Profile where
  lam := -L.lam
  sig := L.lam * n + L.sig + α
  tau := -L.tau + β
  kap := L.tau * n + L.kap + K

namespace Profile

theorem eval_hReflect (L : Profile) (n α β K j i : ℤ) :
    (L.hReflect n α β K).eval j i = L.eval (n - j) i + α * i + β * j + K := by
  simp only [hReflect, eval]; push_cast; ring

theorem hslope_hReflect (L : Profile) (n α β K i : ℤ) :
    (L.hReflect n α β K).hslope i = -L.hslope i + β := by
  simp only [hReflect, hslope]; ring

theorem vslope_hReflect (L : Profile) (n α β K j : ℤ) :
    (L.hReflect n α β K).vslope j = L.vslope (n - j) + α := by
  simp only [hReflect, vslope]; push_cast; ring

end Profile

section HReflect

variable {a b : ℕ} {L : Profile} {n α β K : ℤ}

theorem onAxis_hReflect_iff (hα : (b : ℤ) ∣ α) (hβ : (a : ℤ) ∣ β) (j i : ℤ) :
    OnAxis a b (L.hReflect n α β K) j i ↔ OnAxis a b L (n - j) i := by
  unfold OnAxis IsHAxis IsVAxis
  rw [Profile.hslope_hReflect, Profile.vslope_hReflect, allowed_add_iff hβ,
    allowed_add_iff hα, allowed_neg_iff]

/-- Horizontal reflection with allowed affine terms preserves admissibility. -/
theorem admissible_hReflect (h : Admissible a b L) (hα : (b : ℤ) ∣ α) (hβ : (a : ℤ) ∣ β) :
    Admissible a b (L.hReflect n α β K) where
  a_pos := h.a_pos
  b_pos := h.b_pos
  exists_axis := by
    obtain ⟨j, i, hji⟩ := h.exists_axis
    refine ⟨n - j, i, (onAxis_hReflect_iff hα hβ _ _).2 ?_⟩
    simpa using hji
  integral := by
    intro j i hji
    obtain ⟨k, hk⟩ := h.integral _ _ ((onAxis_hReflect_iff hα hβ _ _).1 hji)
    exact ⟨k + α * i + β * j + K, by rw [Profile.eval_hReflect, hk]; push_cast; ring⟩

/-- Horizontal reflection with allowed affine terms carries grid functions to grid
functions. -/
theorem isGridFun_hReflect {U : ℤ → ℤ → ℤ} (hU : IsGridFun a b L U) (hα : (b : ℤ) ∣ α)
    (hβ : (a : ℤ) ∣ β) :
    IsGridFun a b (L.hReflect n α β K) (hReflectGrid U n α β K) := by
  obtain ⟨⟨⟨hh, hv⟩, hs⟩, hax, B, hB⟩ := hU
  refine ⟨⟨⟨fun j i => ?_, fun j i => ?_⟩, fun j i => ?_⟩, fun j i hji => ?_, B, fun j i => ?_⟩
  · have := hh (n - j - 1) i
    rw [Profile.hslope_hReflect, aFloor_add_int hβ, aCeil_add_int hβ, aFloor_neg, aCeil_neg]
    simp only [hReflectGrid, show n - (j + 1) = n - j - 1 by ring,
      show n - j - 1 + 1 = n - j by ring] at this ⊢
    constructor <;> linarith
  · have := hv (n - j) i
    rw [Profile.vslope_hReflect, aFloor_add_int hα, aCeil_add_int hα]
    simp only [hReflectGrid] at this ⊢
    constructor <;> linarith
  · simp only [hReflectGrid, show n - (j + 1) = n - j - 1 by ring,
      show n - (j - 1) = n - j + 1 by ring]
    rcases hs (n - j) i with ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩
    · obtain ⟨s, rfl⟩ := hβ
      exact Or.inl ⟨-k + s, by linarith, by linarith⟩
    · obtain ⟨s, rfl⟩ := hα
      exact Or.inr ⟨k + s, by linarith, by linarith⟩
  · rw [Profile.eval_hReflect, ← hax _ _ ((onAxis_hReflect_iff hα hβ _ _).1 hji)]
    simp only [hReflectGrid]; push_cast; ring
  · rw [Profile.eval_hReflect]
    have := hB (n - j) i
    simp only [hReflectGrid]; push_cast
    convert this using 2; ring

/-- The grid function commutes with horizontal reflection by allowed affine terms. -/
theorem gridFun_hReflect (h : Admissible a b L) (hα : (b : ℤ) ∣ α) (hβ : (a : ℤ) ∣ β) :
    gridFun a b (L.hReflect n α β K) = hReflectGrid (gridFun a b L) n α β K :=
  (eq_gridFun (admissible_hReflect h hα hβ) (isGridFun_hReflect (gridFun_spec h) hα hβ)).symm

end HReflect

/-! ### Periods -/

section Periods

variable {a b : ℕ} {L : Profile} {n c α β K : ℤ}

/-- If the profile gains an affine function with allowed coefficients and integral constant
under the translation by `(n, c)`, the grid function gains the same function. -/
theorem gridFun_add_period (h : Admissible a b L) (hα : (b : ℤ) ∣ α) (hβ : (a : ℤ) ∣ β)
    (hL : ∀ j i, L.eval (j + n) (i + c) = L.eval j i + α * i + β * j + K) (j i : ℤ) :
    gridFun a b L (j + n) (i + c) = gridFun a b L j i + α * i + β * j + K := by
  have hS : L.shift n c α β K = L := by
    refine Profile.ext_eval fun j i => ?_
    have := hL (j - n) (i - c)
    simp only [sub_add_cancel] at this
    rw [Profile.eval_shift, this]; push_cast; ring
  have := congrFun (congrFun (gridFun_shift (n := n) (c := c) (K := K) h hα hβ) (j + n))
    (i + c)
  rw [hS] at this
  simp only [shiftGrid, add_sub_cancel_right] at this
  exact this

/-- Periods in difference form: the grid function has the increments of the profile along any
translation under which the profile gains an affine function with allowed coefficients and
integral constant. -/
theorem gridFun_sub_period (h : Admissible a b L) (hα : (b : ℤ) ∣ α) (hβ : (a : ℤ) ∣ β)
    (hL : ∀ j i, L.eval (j + n) (i + c) = L.eval j i + α * i + β * j + K) (j i : ℤ) :
    (gridFun a b L (j + n) (i + c) : ℚ) - gridFun a b L j i =
      L.eval (j + n) (i + c) - L.eval j i := by
  rw [gridFun_add_period h hα hβ hL, hL]
  push_cast; ring

/-- If the profile is reversed through `(n, c)` up to an affine function with allowed
coefficients and integral constant, so is the grid function. -/
theorem gridFun_reflect (h : Admissible a b L) (hα : (b : ℤ) ∣ α) (hβ : (a : ℤ) ∣ β)
    (hL : ∀ j i, L.eval (n - j) (c - i) = L.eval j i + α * i + β * j - K) (j i : ℤ) :
    gridFun a b L (n - j) (c - i) = gridFun a b L j i + α * i + β * j - K := by
  have hR : L.reverse n c α β K = L := by
    refine Profile.ext_eval fun j i => ?_
    rw [Profile.eval_reverse, hL j i]; ring
  have := congrFun (congrFun (gridFun_reverse (n := n) (c := c) (K := K) h hα hβ) j) i
  rw [hR] at this
  simp only [reverseGrid] at this
  linarith

end Periods

/-! ### Change of chart -/

/-- The change of chart `(j, i) ↦ (p - i, j + q)` with an added affine function:
`U'(j, i) = U(i - q, p - j) + α j + β i + K`. Horizontal steps of `U'` are vertical steps of
`U` and conversely. -/
def swapGrid (U : ℤ → ℤ → ℤ) (p q α β K : ℤ) (j i : ℤ) : ℤ :=
  U (i - q) (p - j) + α * j + β * i + K

/-- The profile transformed as `swapGrid`: its value at `(j, i)` is
`L(i - q, p - j) + α j + β i + K`. Its mixed coefficient is `-λ`, its coefficients at `i` and
`j` are `λ p + τ + β` and `λ q - σ + α`. -/
def Profile.swapChart (L : Profile) (p q α β K : ℤ) : Profile where
  lam := -L.lam
  sig := L.lam * p + L.tau + β
  tau := L.lam * q - L.sig + α
  kap := -(L.lam * p * q) + L.sig * p - L.tau * q + L.kap + K

namespace Profile

theorem eval_swapChart (L : Profile) (p q α β K j i : ℤ) :
    (L.swapChart p q α β K).eval j i = L.eval (i - q) (p - j) + α * j + β * i + K := by
  simp only [swapChart, eval]; push_cast; ring

theorem hslope_swapChart (L : Profile) (p q α β K i : ℤ) :
    (L.swapChart p q α β K).hslope i = -L.vslope (i - q) + α := by
  simp only [swapChart, hslope, vslope]; push_cast; ring

theorem vslope_swapChart (L : Profile) (p q α β K j : ℤ) :
    (L.swapChart p q α β K).vslope j = L.hslope (p - j) + β := by
  simp only [swapChart, hslope, vslope]; push_cast; ring

end Profile

section Swap

variable {a b : ℕ} {L : Profile} {p q α β K : ℤ}

theorem onAxis_swapChart_iff (hα : (b : ℤ) ∣ α) (hβ : (a : ℤ) ∣ β) (j i : ℤ) :
    OnAxis b a (L.swapChart p q α β K) j i ↔ OnAxis a b L (i - q) (p - j) := by
  unfold OnAxis IsHAxis IsVAxis
  rw [Profile.hslope_swapChart, Profile.vslope_swapChart, allowed_add_iff hβ,
    allowed_add_iff hα, allowed_neg_iff, or_comm]

/-- The change of chart exchanges the units and preserves admissibility. -/
theorem admissible_swapChart (h : Admissible a b L) (hα : (b : ℤ) ∣ α) (hβ : (a : ℤ) ∣ β) :
    Admissible b a (L.swapChart p q α β K) where
  a_pos := h.b_pos
  b_pos := h.a_pos
  exists_axis := by
    obtain ⟨j, i, hji⟩ := h.exists_axis
    refine ⟨p - i, j + q, (onAxis_swapChart_iff hα hβ _ _).2 ?_⟩
    simpa using hji
  integral := by
    intro j i hji
    obtain ⟨k, hk⟩ := h.integral _ _ ((onAxis_swapChart_iff hα hβ _ _).1 hji)
    exact ⟨k + α * j + β * i + K, by rw [Profile.eval_swapChart, hk]; push_cast; ring⟩

/-- The change of chart carries the grid rules in units `(a, b)` of a profile to those in units
`(b, a)` of the exchanged profile. -/
theorem gridRules_swapChart {U : ℤ → ℤ → ℤ} (hU : GridRules a b L U) (hα : (b : ℤ) ∣ α)
    (hβ : (a : ℤ) ∣ β) :
    GridRules b a (L.swapChart p q α β K) (swapGrid U p q α β K) := by
  obtain ⟨⟨hh, hv⟩, hs⟩ := hU
  refine ⟨⟨fun j i => ?_, fun j i => ?_⟩, fun j i => ?_⟩
  · have := hv (i - q) (p - j - 1)
    rw [Profile.hslope_swapChart, aFloor_add_int hα, aCeil_add_int hα, aFloor_neg, aCeil_neg]
    simp only [swapGrid, show p - (j + 1) = p - j - 1 by ring,
      show p - j - 1 + 1 = p - j by ring] at this ⊢
    constructor <;> linarith
  · have := hh (i - q) (p - j)
    rw [Profile.vslope_swapChart, aFloor_add_int hβ, aCeil_add_int hβ]
    simp only [swapGrid, show i + 1 - q = i - q + 1 by ring] at this ⊢
    constructor <;> linarith
  · simp only [swapGrid, show p - (j + 1) = p - j - 1 by ring,
      show p - (j - 1) = p - j + 1 by ring, show i + 1 - q = i - q + 1 by ring,
      show i - 1 - q = i - q - 1 by ring]
    rcases hs (i - q) (p - j) with ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩
    · obtain ⟨s, rfl⟩ := hβ
      exact Or.inr ⟨k + s, by linarith, by linarith⟩
    · obtain ⟨s, rfl⟩ := hα
      exact Or.inl ⟨-k + s, by linarith, by linarith⟩

/-- The change of chart carries the grid function in units `(a, b)` of a profile to the grid
function in units `(b, a)` of the exchanged profile. -/
theorem isGridFun_swapChart {U : ℤ → ℤ → ℤ} (hU : IsGridFun a b L U) (hα : (b : ℤ) ∣ α)
    (hβ : (a : ℤ) ∣ β) :
    IsGridFun b a (L.swapChart p q α β K) (swapGrid U p q α β K) := by
  obtain ⟨hR, hax, B, hB⟩ := hU
  refine ⟨gridRules_swapChart hR hα hβ, fun j i hji => ?_, B, fun j i => ?_⟩
  · rw [Profile.eval_swapChart, ← hax _ _ ((onAxis_swapChart_iff hα hβ _ _).1 hji)]
    simp only [swapGrid]; push_cast; ring
  · rw [Profile.eval_swapChart]
    have := hB (i - q) (p - j)
    simp only [swapGrid]; push_cast
    convert this using 2; ring

/-- The grid function commutes with the change of chart. -/
theorem gridFun_swapChart (h : Admissible a b L) (hα : (b : ℤ) ∣ α) (hβ : (a : ℤ) ∣ β) :
    gridFun b a (L.swapChart p q α β K) = swapGrid (gridFun a b L) p q α β K :=
  (eq_gridFun (admissible_swapChart h hα hβ) (isGridFun_swapChart (gridFun_spec h) hα hβ)).symm

/-- From chart one to chart two: the units `(1, 2)` become `(2, 1)`. -/
theorem gridFun_chartTwo (h : Admissible 1 2 L) (hα : (2 : ℤ) ∣ α) :
    gridFun 2 1 (L.swapChart p q α β K) = swapGrid (gridFun 1 2 L) p q α β K :=
  gridFun_swapChart h (by exact_mod_cast hα) (one_dvd _)

end Swap

end FLatticePaper.Section9.SlopeGrid
