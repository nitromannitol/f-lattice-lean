import FLatticePaper.Tiles.Even113TightTriple
import FLatticePaper.Tiles.Even113RowFillSafety

/-! Exact row-convexity failure and added-cell safety at the literal even word 113. -/
namespace FLatticePaper.Tiles.Even113RowFillDecision
open FLatticePaper FLatticePaper.Tiles
open Even113TightReconstruction Even113TightTriple

/-- Any occupied-gap-occupied triple witnesses failure of row convexity. -/
theorem gap_implies_not_row_convex (C : CellTile) (x₁ x₂ x₃ y : ℤ)
    (h₁ : (x₁,y) ∈ C) (h₂ : (x₂,y) ∉ C) (h₃ : (x₃,y) ∈ C)
    (h₁₂ : x₁ ≤ x₂) (h₂₃ : x₂ ≤ x₃) : ¬ CellRowConvex C := by
  intro h
  exact h₂ (h y x₁ x₂ x₃ h₁ h₃ h₁₂ h₂₃)

set_option maxRecDepth 8192 in
/-- The tight candidate fails the precise row-convexity premise. -/
theorem tight_not_row_convex : ¬ CellRowConvex tight :=
  gap_implies_not_row_convex tight (-19) (-10) 0 0
    row_zero_gap.1 row_zero_gap.2.1 row_zero_gap.2.2 (by norm_num) (by norm_num)

end FLatticePaper.Tiles.Even113RowFillDecision
