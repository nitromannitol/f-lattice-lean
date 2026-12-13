import FLatticePaper.MainTheorems
import FLatticePaper.Section9.OdometersFinal

/-!
# The main theorems with no hypotheses

Theorems 1.1 and 1.2 of the paper, obtained by applying `circlePacking_of_odometersTheorem` and
`hyperbola_of_odometersTheorem` to `Section9.odometersTheorem`, which is Theorem 1.3.
-/

namespace FLatticePaper

/-- **Theorem 1.1** (`theorem:circle_packing`). -/
theorem circlePackingTheorem (matrix : Matrix (Fin 2) (Fin 2) ℝ) :
    matrix ∈ integerSuperharmonicMatrices ↔ ∃ s t : ℤ, (harmonicPeak s t - matrix).PosSemidef :=
  circlePacking_of_odometersTheorem Section9.odometersTheorem matrix

/-- **Theorem 1.2** (`theorem:hyperbola`). -/
theorem hyperbolaTheorem (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    symmetricCircleMatrix t (1 - t) (-Real.sqrt (t ^ 2 + (1 - t) ^ 2)) ∈ frontier symmetricGrowthSet :=
  hyperbola_of_odometersTheorem Section9.odometersTheorem t ht hu

end FLatticePaper
