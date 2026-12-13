import Mathlib.Data.Rat.Floor
import Mathlib.Data.Int.ConditionallyCompleteOrder
import FLatticePaper.Graph

/-! # The slope grid: shared definitions

The grid of integer slopes carries an integer function `U j i` (horizontal index `j`, vertical
index `i`) close to a rational bilinear profile `L`. Allowed differences per index step are the
multiples of `a` horizontally and of `b` vertically: `(a, b) = (1, 2)` in the physical chart and
`(2, 1)` in the turned chart. The grid function of `L` is characterized by the difference bounds,
support, agreement on the axes and a bounded deficit.

From `U` the plane field is read back by two extrema: `D(i,j) = i² + C(j,2) + U(j,i)`,
`m_s(x) = min_{i+j=s} (i x - D(i,j))`, `W(x,y) = max_s (m_s(x) + s y)`; then `F = W` at odd
sites, the ceiling of the mean of the two horizontal values of `W` at even sites, and
`f = F - C(y+1,2)`. -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper

/-- A bilinear profile `L(j,i) = λ i j + σ i + τ j + κ` with rational coefficients. -/
structure Profile where
  lam : ℚ
  sig : ℚ
  tau : ℚ
  kap : ℚ

namespace Profile

/-- The value of the profile at `(j, i)`. -/
def eval (L : Profile) (j i : ℤ) : ℚ := L.lam * i * j + L.sig * i + L.tau * j + L.kap

/-- The difference of the profile along a horizontal unit step on row `i`. -/
def hslope (L : Profile) (i : ℤ) : ℚ := L.lam * i + L.tau

/-- The difference of the profile along a vertical unit step on column `j`. -/
def vslope (L : Profile) (j : ℤ) : ℚ := L.lam * j + L.sig

end Profile

/-- The allowed floor: the greatest multiple of `m` at most `x`. -/
def aFloor (m : ℕ) (x : ℚ) : ℤ := m * ⌊x / m⌋

/-- The allowed ceiling: the least multiple of `m` at least `x`. -/
def aCeil (m : ℕ) (x : ℚ) : ℤ := m * ⌈x / m⌉

/-- Row `i` is an axis when its slope is allowed. -/
def IsHAxis (a : ℕ) (L : Profile) (i : ℤ) : Prop := ∃ k : ℤ, L.hslope i = (a : ℚ) * k

/-- Column `j` is an axis when its slope is allowed. -/
def IsVAxis (b : ℕ) (L : Profile) (j : ℤ) : Prop := ∃ k : ℤ, L.vslope j = (b : ℚ) * k

/-- The point `(j, i)` lies on an axis. -/
def OnAxis (a b : ℕ) (L : Profile) (j i : ℤ) : Prop := IsHAxis a L i ∨ IsVAxis b L j

/-- The hypotheses of the grid lemma: positive units, an axis, and integrality on every
axis. -/
structure Admissible (a b : ℕ) (L : Profile) : Prop where
  a_pos : 0 < a
  b_pos : 0 < b
  exists_axis : ∃ j i, OnAxis a b L j i
  integral : ∀ j i, OnAxis a b L j i → ∃ k : ℤ, L.eval j i = k

/-- Each difference lies between the allowed floor and ceiling of the corresponding slope of `L`. -/
def DiffBounds (a b : ℕ) (L : Profile) (U : ℤ → ℤ → ℤ) : Prop :=
  (∀ j i, aFloor a (L.hslope i) ≤ U (j + 1) i - U j i ∧
    U (j + 1) i - U j i ≤ aCeil a (L.hslope i)) ∧
  (∀ j i, aFloor b (L.vslope j) ≤ U j (i + 1) - U j i ∧
    U j (i + 1) - U j i ≤ aCeil b (L.vslope j))

/-- Support: at every point, in at least one direction the backward and forward differences
bracket an allowed value, in that order. -/
def Support (a b : ℕ) (U : ℤ → ℤ → ℤ) : Prop :=
  ∀ j i, (∃ k : ℤ, U j i - U (j - 1) i ≤ (a : ℤ) * k ∧ (a : ℤ) * k ≤ U (j + 1) i - U j i) ∨
    (∃ k : ℤ, U j i - U j (i - 1) ≤ (b : ℤ) * k ∧ (b : ℤ) * k ≤ U j (i + 1) - U j i)

/-- The local grid rules: difference bounds and support. -/
def GridRules (a b : ℕ) (L : Profile) (U : ℤ → ℤ → ℤ) : Prop := DiffBounds a b L U ∧ Support a b U

/-- The grid function of `L`: the grid rules, agreement with `L` on the axes and a bounded
deficit. -/
def IsGridFun (a b : ℕ) (L : Profile) (U : ℤ → ℤ → ℤ) : Prop :=
  GridRules a b L U ∧ (∀ j i, OnAxis a b L j i → (U j i : ℚ) = L.eval j i) ∧
    ∃ B : ℚ, ∀ j i, |L.eval j i - U j i| ≤ B

/-- `D(i,j) = i² + C(j,2) + U(j,i)`. -/
def Dfun (U : ℤ → ℤ → ℤ) (i j : ℤ) : ℤ := i ^ 2 + j * (j - 1) / 2 + U j i

/-- The forward mixed difference `C(i,j)` of `D`. -/
def mixed (U : ℤ → ℤ → ℤ) (i j : ℤ) : ℤ :=
  Dfun U (i + 1) (j + 1) - Dfun U (i + 1) j - Dfun U i (j + 1) + Dfun U i j

/-- The set whose infimum is `m_s(x)`. -/
def colMinSet (U : ℤ → ℤ → ℤ) (s x : ℤ) : Set ℤ := Set.range fun i : ℤ => i * x - Dfun U i (s - i)

/-- `m_s(x) = min_{i+j=s} (i x - D(i,j))`. -/
noncomputable def colMin (U : ℤ → ℤ → ℤ) (s x : ℤ) : ℤ := sInf (colMinSet U s x)

/-- The set whose supremum is `W(x,y)`. -/
def wSet (U : ℤ → ℤ → ℤ) (x y : ℤ) : Set ℤ := Set.range fun s : ℤ => colMin U s x + s * y

/-- `W(x,y) = max_s (m_s(x) + s y)`. -/
noncomputable def Wfun (U : ℤ → ℤ → ℤ) (x y : ℤ) : ℤ := sSup (wSet U x y)

/-- `F = W` at odd sites; at even sites the ceiling of the mean of the two horizontal values
of `W`. -/
noncomputable def Ffun (U : ℤ → ℤ → ℤ) (z : Site) : ℤ :=
  if EvenSite z then (Wfun U (z.1 - 1) z.2 + Wfun U (z.1 + 1) z.2 + 1) / 2 else Wfun U z.1 z.2

/-- The plane field `f = F - C(y+1,2)` read from the grid function `U`. -/
noncomputable def invField (U : ℤ → ℤ → ℤ) : Field := fun z => Ffun U z - z.2 * (z.2 + 1) / 2

/-- Both extrema are over sets bounded on the relevant side. -/
def ExtremaExist (U : ℤ → ℤ → ℤ) : Prop :=
  (∀ s x, BddBelow (colMinSet U s x)) ∧ ∀ x y, BddAbove (wSet U x y)

/-- Translation of a grid function by `(n, b)` in `(j, i)` with the added affine function
`α i + β j + K` in the old coordinates: `U'(j, i) = U(j - n, i - b) + α (i - b) + β (j - n) + K`. -/
def shiftGrid (U : ℤ → ℤ → ℤ) (n b α β K : ℤ) (j i : ℤ) : ℤ :=
  U (j - n) (i - b) + α * (i - b) + β * (j - n) + K

/-- Reversal of a grid function through `(n, b)` with an added affine function:
`U'(j, i) = U(n - j, b - i) - α i - β j + K`. -/
def reverseGrid (U : ℤ → ℤ → ℤ) (n b α β K : ℤ) (j i : ℤ) : ℤ :=
  U (n - j) (b - i) - α * i - β * j + K

namespace Profile

/-- The profile transformed as `shiftGrid`: its value at `(j, i)` is
`L(j - n, i - b) + α (i - b) + β (j - n) + K`. -/
def shift (L : Profile) (n b α β K : ℤ) : Profile where
  lam := L.lam
  sig := L.sig - L.lam * n + α
  tau := L.tau - L.lam * b + β
  kap := L.lam * n * b - L.sig * b - L.tau * n + L.kap - α * b - β * n + K

/-- The profile transformed as `reverseGrid`: its value at `(j, i)` is
`L(n - j, b - i) - α i - β j + K`. -/
def reverse (L : Profile) (n b α β K : ℤ) : Profile where
  lam := L.lam
  sig := -(L.lam * n) - L.sig - α
  tau := -(L.lam * b) - L.tau - β
  kap := L.lam * n * b + L.sig * b + L.tau * n + L.kap + K

theorem eval_shift (L : Profile) (n b α β K j i : ℤ) :
    (L.shift n b α β K).eval j i =
      L.eval (j - n) (i - b) + α * (i - b) + β * (j - n) + K := by
  simp only [shift, eval]; push_cast; ring

theorem eval_reverse (L : Profile) (n b α β K j i : ℤ) :
    (L.reverse n b α β K).eval j i = L.eval (n - j) (b - i) - α * i - β * j + K := by
  simp only [reverse, eval]; push_cast; ring

end Profile

end FLatticePaper.Section9.SlopeGrid
