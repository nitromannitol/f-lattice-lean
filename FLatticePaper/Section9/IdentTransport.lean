import FLatticePaper.Section9.IdentStatements
import FLatticePaper.Section9.SlopeGrid.Equivariance
import FLatticePaper.Section9.SlopeGrid.Inverse
import FLatticePaper.Section9.SlopeGrid.Moves

/-! # Determination passes to placed grids (fl-a 735–741)

A placement (translation or reversal with an even vertical coefficient) is undone by another
placement of the same kind. An ambient grid that agrees with a placed grid `P.grid V` on the
placed cells is therefore the placement of an ambient grid that agrees with `V` on the cells
themselves, and Lemma "Changes of coordinates" (`invField_shiftGrid`, `invField_reverseGrid`)
moves the readings. -/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid

/-- Translation with an even vertical coefficient keeps the grid rules of the physical chart. -/
private theorem gridRules_shift_dt {L : Profile} {U : ℤ → ℤ → ℤ} (hU : GridRules 1 2 L U)
    {n c α β K : ℤ} (hα : (2 : ℤ) ∣ α) :
    GridRules 1 2 (L.shift n c α β K) (shiftGrid U n c α β K) := by
  have hβ : ((1 : ℕ) : ℤ) ∣ β := by simp
  have hα' : ((2 : ℕ) : ℤ) ∣ α := by exact_mod_cast hα
  obtain ⟨⟨hh, hv⟩, hs⟩ := hU
  refine ⟨⟨fun j i => ?_, fun j i => ?_⟩, fun j i => ?_⟩
  · have := hh (j - n) (i - c)
    rw [hslope_shift, aFloor_add_int hβ, aCeil_add_int hβ]
    simp only [shiftGrid, show j + 1 - n = j - n + 1 by ring]
    constructor <;> linarith
  · have := hv (j - n) (i - c)
    rw [vslope_shift, aFloor_add_int hα', aCeil_add_int hα']
    simp only [shiftGrid, show i + 1 - c = i - c + 1 by ring]
    constructor <;> linarith
  · simp only [shiftGrid, show j + 1 - n = j - n + 1 by ring, show j - 1 - n = j - n - 1 by ring,
      show i + 1 - c = i - c + 1 by ring, show i - 1 - c = i - c - 1 by ring]
    rcases hs (j - n) (i - c) with ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩
    · exact Or.inl ⟨k + β, by push_cast at h1 h2 ⊢; linarith, by push_cast at h1 h2 ⊢; linarith⟩
    · obtain ⟨s, rfl⟩ := hα
      exact Or.inr ⟨k + s, by push_cast at h1 h2 ⊢; linarith,
        by push_cast at h1 h2 ⊢; linarith⟩

/-- Reversal with an even vertical coefficient keeps the grid rules of the physical chart. -/
private theorem gridRules_reverse_dt {L : Profile} {U : ℤ → ℤ → ℤ} (hU : GridRules 1 2 L U)
    {n c α β K : ℤ} (hα : (2 : ℤ) ∣ α) :
    GridRules 1 2 (L.reverse n c α β K) (reverseGrid U n c α β K) := by
  have hβ : ((1 : ℕ) : ℤ) ∣ β := by simp
  have hα' : ((2 : ℕ) : ℤ) ∣ α := by exact_mod_cast hα
  obtain ⟨⟨hh, hv⟩, hs⟩ := hU
  refine ⟨⟨fun j i => ?_, fun j i => ?_⟩, fun j i => ?_⟩
  · have := hh (n - j - 1) (c - i)
    rw [hslope_reverse, aFloor_add_int (dvd_neg.2 hβ), aCeil_add_int (dvd_neg.2 hβ),
      aFloor_neg, aCeil_neg]
    simp only [reverseGrid, show n - (j + 1) = n - j - 1 by ring,
      show n - j - 1 + 1 = n - j by ring] at this ⊢
    constructor <;> linarith
  · have := hv (n - j) (c - i - 1)
    rw [vslope_reverse, aFloor_add_int (dvd_neg.2 hα'), aCeil_add_int (dvd_neg.2 hα'),
      aFloor_neg, aCeil_neg]
    simp only [reverseGrid, show c - (i + 1) = c - i - 1 by ring,
      show c - i - 1 + 1 = c - i by ring] at this ⊢
    constructor <;> linarith
  · simp only [reverseGrid, show n - (j + 1) = n - j - 1 by ring,
      show n - (j - 1) = n - j + 1 by ring, show c - (i + 1) = c - i - 1 by ring,
      show c - (i - 1) = c - i + 1 by ring]
    rcases hs (n - j) (c - i) with ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩
    · exact Or.inl ⟨-k - β, by push_cast at h1 h2 ⊢; linarith,
        by push_cast at h1 h2 ⊢; linarith⟩
    · obtain ⟨s, rfl⟩ := hα
      exact Or.inr ⟨-k - s, by push_cast at h1 h2 ⊢; linarith,
        by push_cast at h1 h2 ⊢; linarith⟩

/-- The grid placed back by the inverse of the placement `P`. -/
private def Placement.unplace (P : Placement) (U : ℤ → ℤ → ℤ) : ℤ → ℤ → ℤ :=
  if P.rev then reverseGrid U P.n P.b P.α P.β (P.α * P.b + P.β * P.n - P.K)
  else shiftGrid U (-P.n) (-P.b) (-P.α) (-P.β) (P.α * P.b + P.β * P.n - P.K)

/-- Placing the grid placed back gives the grid itself. -/
private theorem Placement.grid_unplace (P : Placement) (U : ℤ → ℤ → ℤ) :
    P.grid (P.unplace U) = U := by
  funext j i
  unfold Placement.grid Placement.unplace
  cases P.rev <;> simp only [Bool.false_eq_true, if_false, if_true, shiftGrid, reverseGrid,
    sub_neg_eq_add, sub_add_cancel, sub_sub_cancel] <;> ring

/-- The grid placed back by an even placement is ambient. -/
private theorem Placement.ambient_unplace (P : Placement) (hα : Even P.α) {U : ℤ → ℤ → ℤ}
    (hU : Ambient U) : Ambient (P.unplace U) := by
  obtain ⟨⟨L, hL⟩, hC⟩ := hU
  have h2 : (2 : ℤ) ∣ P.α := even_iff_two_dvd.1 hα
  unfold Placement.unplace
  cases P.rev
  · simp only [Bool.false_eq_true, if_false]
    refine ⟨⟨_, gridRules_shift_dt hL (dvd_neg.2 h2)⟩, fun i j => ?_⟩
    have := mixed_shiftGrid U (-P.n) (-P.b) (-P.α) (-P.β) (P.α * P.b + P.β * P.n - P.K)
      (i + P.b) (j + P.n)
    simp only [add_neg_cancel_right] at this
    rw [this]
    exact hC _ _
  · simp only [if_true]
    refine ⟨⟨_, gridRules_reverse_dt hL h2⟩, fun i j => ?_⟩
    rw [mixed_reverseGrid]
    exact hC _ _

/-- Two grids whose placements agree at the placed cell of `c` agree at `c`. -/
private theorem Placement.eq_of_grid_cell (P : Placement) {V W : ℤ → ℤ → ℤ} (c : ℤ × ℤ)
    (h : P.grid W (P.cell c).1 (P.cell c).2 = P.grid V (P.cell c).1 (P.cell c).2) :
    W c.1 c.2 = V c.1 c.2 := by
  unfold Placement.grid Placement.cell at h
  cases hr : P.rev <;> simp only [hr, Bool.false_eq_true, if_false, if_true, shiftGrid,
    reverseGrid, add_sub_cancel_right, sub_sub_cancel] at h <;> linarith

/-- The change of coordinates of a placement on the inverse field. -/
private theorem Placement.invField_grid (P : Placement) (hα : Even P.α) {W : ℤ → ℤ → ℤ}
    (hW : ExtremaExist W) (z : Site) :
    invField (P.grid W) (P.site z) = invField W z + dotS P.slope z + P.const := by
  unfold Placement.grid Placement.site Placement.vec Placement.slope Placement.const
  cases P.rev
  · simp only [Bool.false_eq_true, if_false, dotS]
    rw [invField_shiftGrid W P.n P.b P.α P.β P.K hW hα z]
    ring
  · simp only [if_true, dotS]
    rw [invField_reverseGrid W P.n P.b P.α P.β P.K hW hα z]
    ring

/-- **Determination passes to placed grids** (fl-a 735–741): if `V` on `R` determines `g` on
`S`, then every ambient grid that agrees with the placed `V` on the placed cells reads, at the
placed site of `z ∈ S`, `g z` plus the gradient and the constant of the placement. -/
theorem transportStatement : TransportStatement := by
  intro P R V S g hα hD U hU hR z hz
  set W := P.unplace U with hWdef
  have hWa : Ambient W := P.ambient_unplace hα hU
  have hPW : P.grid W = U := P.grid_unplace U
  have hWR : ∀ p ∈ R, W p.1 p.2 = V p.1 p.2 := by
    intro p hp
    refine P.eq_of_grid_cell p ?_
    rw [hPW]
    exact hR p hp
  have hE : ExtremaExist W := extremaExist_of_mixed hWa.1.choose_spec hWa.2
  rw [← hPW, P.invField_grid hα hE z, hD W hWa hWR z hz]

end FLatticePaper.Section9.Ident
