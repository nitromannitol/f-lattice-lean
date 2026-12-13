import Mathlib.Tactic.Linarith

/-! # The facing-path comparison gives an empty overlap (E29, Step 3, the empty pairs)

Two copies of tiles, `X` with lower boundary `lo` and `Y` with upper boundary `hi` over the columns `1, …, M`. If `hi ≤ lo` on
these columns and `lo` is nondecreasing there, then no point of `Y` lies in `X + v` for a shift `v` with `v₁ ≤ -1` and `v₂ ≥ 1`
(the shift moves `X` to the left and strictly up). This is the chain of the revised Step 3 of `lemma:standard_tile_properties`:
`x₂ ≤ d(x₁) ≤ b(x₁) ≤ b(x₁ - v₁) ≤ x₂ - v₂ < x₂`. -/

namespace FLatticePaper.Tiles.EmptyFacing

/-- **The column comparison.** If the points of `X` lie above the lower boundary `lo` and in the columns `1, …, M`, the points of `Y`
lie below the upper boundary `hi` in the columns `≥ 1`, `hi ≤ lo` on the columns `1, …, M`, and `lo` is nondecreasing there, then
`x ∈ Y` and `x - v ∈ X` (that is, `x ∈ X + v`) are incompatible. -/
theorem not_mem_shift_of_columns (X Y : Set (ℤ × ℤ)) (M : ℤ) (lo hi : ℤ → ℤ) (v : ℤ × ℤ)
    (hv1 : v.1 ≤ -1) (hv2 : 1 ≤ v.2)
    (hX : ∀ x ∈ X, 1 ≤ x.1 ∧ x.1 ≤ M ∧ lo x.1 ≤ x.2)
    (hY : ∀ y ∈ Y, 1 ≤ y.1 ∧ y.2 ≤ hi y.1)
    (hmono : ∀ s t, 1 ≤ s → s ≤ t → t ≤ M → lo s ≤ lo t)
    (hcmp : ∀ t, 1 ≤ t → t ≤ M → hi t ≤ lo t) :
    ∀ x ∈ Y, x - v ∉ X := by
  intro x hxY hxX
  obtain ⟨hx1, hx2⟩ := hY x hxY
  obtain ⟨h1, h2, h3⟩ := hX (x - v) hxX
  have hxa : x.1 ≤ M := by
    simp only [Prod.fst_sub] at h1 h2 h3
    omega
  have hc := hcmp x.1 hx1 hxa
  have hm := hmono x.1 (x.1 - v.1) hx1 (by simp only [Prod.fst_sub] at h1; omega) (by simp only [Prod.fst_sub] at h2; omega)
  simp only [Prod.fst_sub, Prod.snd_sub] at h3
  omega

end FLatticePaper.Tiles.EmptyFacing
