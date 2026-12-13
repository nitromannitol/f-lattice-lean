import FLatticePaper.Section9.SlopeGrid.Equivariance
import FLatticePaper.Farey.EarlierChain
import FLatticePaper.Tiles.StandardTiles

/-! # Charts for the four tiles: coordinates, chart pairs and profiles

Two charts describe the same tiles: chart one (`r = 1`) at a physical word, chart two (`r = 2`)
at its turn. The chart grid has coordinates `(ξ, η) ∈ rℤ × ℤ` and allowed slopes `ℤ`
horizontally (per unit of `ξ`) and `sℤ`, `s = 2 / r`, vertically.

**Index convention.** Every grid is a function `U j i` of index coordinates with `ξ = r j`,
`η = i`, so the units of `Defs` are `(a, b) = (r, s)`: `(1, 2)` in chart one and `(2, 1)` in chart
two. A profile written in the chart's own coordinates `(x, y)` is converted by `xyProfile`, whose
value at `(j, i)` is the paper's value at `(r j, i)`. Abscissae `x` of the paper are kept in
`x`-units; regions are sets of index points `(j, i)` with `r j` in the stated range.

The chart pair of a fraction `(d, n)` (paper order, Lean `⟨n, d⟩`) is `(u, w) = (n, d + n)` in
chart one and `(d - n, -d)` in chart two (`(k(Y), p(Y))` of the placement table); `u` is the size.
The sign of a word is `e = (-1)^{#1}`, the negative of Lean's `Fraction.det` of the parents.

Tile letters follow the paper's macros: `P` odd standard, `Q` even standard, `J` odd alternate,
`H` even alternate. -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper FLatticePaper.Farey

/-! ### Units, profiles in chart coordinates, chart grids -/

/-- The vertical unit `s = 2 / r` of chart `r`. -/
def vUnit (r : ℕ) : ℕ := 2 / r

/-- The profile `λ x y + σ y + τ x + κ` of chart `r`, written in index coordinates `x = r j`,
`y = i`. -/
def xyProfile (r : ℕ) (lam sig tau kap : ℚ) : Profile where
  lam := r * lam
  sig := sig
  tau := r * tau
  kap := kap

theorem xyProfile_eval (r : ℕ) (lam sig tau kap : ℚ) (j i : ℤ) :
    (xyProfile r lam sig tau kap).eval j i =
      lam * ((r : ℚ) * j) * i + sig * i + tau * ((r : ℚ) * j) + kap := by
  simp only [xyProfile, Profile.eval]; ring

/-- The grid function of a profile in chart `r` (units `(r, 2 / r)`). -/
noncomputable def chartGrid (r : ℕ) (L : Profile) : ℤ → ℤ → ℤ := gridFun r (vUnit r) L

/-- The index points `(j, i)` with `x0 ≤ r j ≤ x1` and `y0 ≤ i ≤ y1`: the closed rectangle
`[x0, x1] × [y0, y1]` of the paper on the grid of chart `r`. -/
def xyBox (r : ℕ) (x0 x1 y0 y1 : ℤ) : Set (ℤ × ℤ) :=
  {p | x0 ≤ (r : ℤ) * p.1 ∧ (r : ℤ) * p.1 ≤ x1 ∧ y0 ≤ p.2 ∧ p.2 ≤ y1}

/-- The forward mixed difference of a grid on the index square with lower left corner
`(j, i)` (horizontal `j`). -/
def sqMixed (V : ℤ → ℤ → ℤ) (j i : ℤ) : ℤ := V (j + 1) (i + 1) - V j (i + 1) - V (j + 1) i + V j i

/-- The mixed difference `C` of `D` is the mixed difference of `U`. -/
theorem mixed_eq_sqMixed (U : ℤ → ℤ → ℤ) (i j : ℤ) : mixed U i j = sqMixed U j i := by
  simp only [mixed, Dfun, sqMixed]; ring

/-- The index square with lower left corner `(j, i)`. -/
def square (j i : ℤ) : Set (ℤ × ℤ) := {(j, i), (j + 1, i), (j, i + 1), (j + 1, i + 1)}

/-- Every mixed difference of `V`, multiplied by the orientation `σ = ±1`, is at least three. -/
def MixedGood (σ : ℤ) (V : ℤ → ℤ → ℤ) : Prop := ∀ j i, 3 ≤ σ * sqMixed V j i

/-! ### Chart pairs, signs, chart words -/

/-- The chart pair `(u, w)` of a fraction `(d, n)`: `(n, d + n)` in chart one, `(d - n, -d)` in
chart two. -/
def chartPair (r : ℕ) (F : Fraction) : ℤ × ℤ :=
  if r = 1 then (F.num, F.den + F.num) else (F.den - F.num, -F.den)

/-- The sign `e = (-1)^{#1}` of a word: the negative of the determinant of its parents. -/
def chartSign (w : Word) : ℤ := -((parentsAt w).odd.det (parentsAt w).even)

/-- The chart words: in chart one the physical words (empty or beginning with `1` or `3`), in
chart two their turns (empty or beginning with `1` or `2`). -/
def IsChartWord (r : ℕ) (w : Word) : Prop :=
  (r = 1 ∧ (w = [] ∨ w.head? = some Digit.one ∨ w.head? = some Digit.three)) ∨
    (r = 2 ∧ (w = [] ∨ w.head? = some Digit.one ∨ w.head? = some Digit.two))

/-- The orientation of chart `r`: the sign of the native mixed coefficients (`w > 0` in chart
one, `w < 0` in chart two). Physical `C ≥ 3` is `MixedGood (chartOrient r)` of the native grid. -/
def chartOrient (r : ℕ) : ℤ := if r = 1 then 1 else -1

/-! ### Grid placements (fl-a 288–301)

Placement by plane vectors `D` (horizontal part) and `V` (vertical part) translates the grid by
`(l(D), k(V))` and adds `p(V) ξ + m(D) η` up to a constant. -/

/-- `l(D)`, in `x`-units. -/
def partL (r : ℕ) (D : Site) : ℤ := if r = 1 then D.2 else D.1 - D.2

/-- `m(D)`. -/
def partM (r : ℕ) (D : Site) : ℤ := if r = 1 then D.1 + D.2 else -D.1

/-- `k(V)`. -/
def partK (r : ℕ) (V : Site) : ℤ := if r = 1 then (V.1 + V.2) / 2 else -V.1

/-- `p(V)`. -/
def partP (r : ℕ) (V : Site) : ℤ := if r = 1 then V.2 else (V.1 - V.2) / 2

/-- The grid placed by `(D, V)` in chart `r`: translation by `(l(D), k(V))` and the added
function `p(V) ξ + m(D) η + K` in the new coordinates. -/
def placeGrid (r : ℕ) (U : ℤ → ℤ → ℤ) (D V : Site) (K : ℤ) (j i : ℤ) : ℤ :=
  U (j - partL r D / r) (i - partK r V) + partP r V * ((r : ℤ) * j) + partM r D * i + K

/-! ### The numbers of a chart word -/

/-- At a chart word: the sizes `z, q` of the odd and even parents, their (unsigned) chart slopes
`wz, wq`, and the sign `e`. Then `a = z + q`, `h = 2 z + q` are the sizes of the odd and even
child with slopes `wa = wz + wq`, `wh = 2 wz + wq`. -/
structure TileNums where
  z : ℤ
  q : ℤ
  wz : ℤ
  wq : ℤ
  e : ℤ

/-- The numbers of the chart word `w` in chart `r`. -/
def tileNums (r : ℕ) (w : Word) : TileNums where
  z := (chartPair r (parentsAt w).odd).1
  q := (chartPair r (parentsAt w).even).1
  wz := (chartPair r (parentsAt w).odd).2
  wq := (chartPair r (parentsAt w).even).2
  e := chartSign w

namespace TileNums

variable (T : TileNums)

/-- The size of the odd child. -/
def a : ℤ := T.z + T.q

/-- The size of the even child. -/
def h : ℤ := 2 * T.z + T.q

/-- The chart slope of the odd child. -/
def wa : ℤ := T.wz + T.wq

/-- The chart slope of the even child. -/
def wh : ℤ := 2 * T.wz + T.wq

end TileNums

/-! ### Native profiles (fl-a 309–321), in either chart

`L = (w/u) ξ η + σ η + τ ξ + κ` with the chart pair `(u, w)` of the child. In chart one these
are the physical profiles. -/

/-- Native profile of the odd standard `P`. -/
def nativeP (r : ℕ) (T : TileNums) : Profile := xyProfile r ((T.wa : ℚ) / T.a) 0 0 0

/-- Native profile of the even standard `Q`. -/
def nativeQ (r : ℕ) (T : TileNums) : Profile := xyProfile r ((T.wh : ℚ) / T.h) 0 0 0

/-- Native profile of the even alternate `H`: `σ = 1/u`. -/
def nativeH (r : ℕ) (T : TileNums) : Profile :=
  xyProfile r ((T.wh : ℚ) / T.h) (1 / (T.h : ℚ)) 0 0

/-- Native profile of the odd alternate `J`: `τ = 1/(2u)` for `e = 1`;
`σ = -1/u`, `τ = -1/(2u)`, `κ = 1 - q/(2u)` for `e = -1`. -/
def nativeJ (r : ℕ) (T : TileNums) : Profile :=
  if T.e = 1 then xyProfile r ((T.wa : ℚ) / T.a) 0 (1 / (2 * (T.a : ℚ))) 0
  else xyProfile r ((T.wa : ℚ) / T.a) (-1 / (T.a : ℚ)) (-1 / (2 * (T.a : ℚ)))
    (1 - (T.q : ℚ) / (2 * T.a))

/-! ### Normalized profiles and parts (fl-a 406–425, "the part used")

`y = η`; `x = ξ` for `e = 1`, `x = L₀ - ξ` for `e = -1`; then a constant and the allowed multiple
`M y` coming from the reflection are removed. The signed slope is `β = e w`. -/

/-- `L₀` of `P`. -/
def lZeroP (T : TileNums) : ℤ := 2 * T.a

/-- `L₀` of `Q` and `H`. -/
def lZeroQ (T : TileNums) : ℤ := T.h

/-- `L₀` of `J`. -/
def lZeroJ (T : TileNums) : ℤ := 2 * T.a - T.q

/-- The multiple `M` of `y` removed after reflecting `P` (`μ w`, `μ = 2`). -/
def reflP (T : TileNums) : ℤ := 2 * T.wa

/-- The multiple `M` of `y` removed after reflecting `Q` and `H` (`μ w`, `μ = 1`). -/
def reflQ (T : TileNums) : ℤ := T.wh

/-- The multiple `M` of `y` removed after reflecting `J` (`2 w - f`). -/
def reflJ (T : TileNums) : ℤ := 2 * T.wa - T.wq

/-- Normalized profile of `P`: `β x y / a`. -/
def normP (r : ℕ) (T : TileNums) : Profile := xyProfile r ((T.e * T.wa : ℚ) / T.a) 0 0 0

/-- Normalized profile of `Q`: `β x y / h`. -/
def normQ (r : ℕ) (T : TileNums) : Profile := xyProfile r ((T.e * T.wh : ℚ) / T.h) 0 0 0

/-- Normalized profile of `H`: `β x y / h + y / h`. -/
def normH (r : ℕ) (T : TileNums) : Profile :=
  xyProfile r ((T.e * T.wh : ℚ) / T.h) (1 / (T.h : ℚ)) 0 0

/-- Normalized profile of `J`: `β x y / a + x / (2a)`. -/
def normJ (r : ℕ) (T : TileNums) : Profile :=
  xyProfile r ((T.e * T.wa : ℚ) / T.a) 0 (1 / (2 * (T.a : ℚ))) 0

/-- The closed part of `P`: `[0, 2a] × [0, a]`. -/
def partRegionP (r : ℕ) (T : TileNums) : Set (ℤ × ℤ) := xyBox r 0 (2 * T.a) 0 T.a

/-- The closed part of `Q`: `[0, h]²`. -/
def partRegionQ (r : ℕ) (T : TileNums) : Set (ℤ × ℤ) := xyBox r 0 T.h 0 T.h

/-- The closed part of `H`: `[0, h] × [0, a] ∪ [-q, 2z] × [z, h]`. -/
def partRegionH (r : ℕ) (T : TileNums) : Set (ℤ × ℤ) :=
  xyBox r 0 T.h 0 T.a ∪ xyBox r (-T.q) (2 * T.z) T.z T.h

/-- The closed part of `J`: `[0, 2a - q] × [0, a] ∪ [q, 2a] × [z, a + z]`. -/
def partRegionJ (r : ℕ) (T : TileNums) : Set (ℤ × ℤ) :=
  xyBox r 0 (2 * T.a - T.q) 0 T.a ∪ xyBox r T.q (2 * T.a) T.z (T.a + T.z)

/-! ### Statements linking the profiles (card B1)

All are consequences of the equivariance of `gridFun` (`gridFun_hReflect`, `gridFun_swapChart`,
`gridFun_shift`) once the profiles are compared; the arithmetic comes from the word identities. -/

/-- Normalization of `P` (likewise `Q`, `H`, `J` below): equal to the native grid for `e = 1`;
for `e = -1` the native grid reflected through `L₀` minus `M y`. -/
def NormLinkP (r : ℕ) (w : Word) : Prop :=
  let T := tileNums r w
  chartGrid r (normP r T) =
    if T.e = 1 then chartGrid r (nativeP r T)
    else hReflectGrid (chartGrid r (nativeP r T)) (lZeroP T / r) (-reflP T) 0 0

/-- Normalization of `Q`. -/
def NormLinkQ (r : ℕ) (w : Word) : Prop :=
  let T := tileNums r w
  chartGrid r (normQ r T) =
    if T.e = 1 then chartGrid r (nativeQ r T)
    else hReflectGrid (chartGrid r (nativeQ r T)) (lZeroQ T / r) (-reflQ T) 0 0

/-- Normalization of `H`. -/
def NormLinkH (r : ℕ) (w : Word) : Prop :=
  let T := tileNums r w
  chartGrid r (normH r T) =
    if T.e = 1 then chartGrid r (nativeH r T)
    else hReflectGrid (chartGrid r (nativeH r T)) (lZeroQ T / r) (-reflQ T) 0 0

/-- Normalization of `J`. -/
def NormLinkJ (r : ℕ) (w : Word) : Prop :=
  let T := tileNums r w
  chartGrid r (normJ r T) =
    if T.e = 1 then chartGrid r (nativeJ r T)
    else hReflectGrid (chartGrid r (nativeJ r T)) (lZeroJ T / r) (-reflJ T) 0 0

/-- The period vector `X = μ (d, n)` of a fraction. -/
def perX (F : Fraction) : Site := F.modifiedDeck.kernel

/-- The period vector `Y = (n - d, n + d)` of a fraction. -/
def perY (F : Fraction) : Site := F.modifiedDeck.transverse

/-- The parts `(D_T, V_T)` of the chart-two table (fl-a 380–388) for the odd standard at the
chart-two word `w'`: `(X, 0)` with `X` of the odd child. -/
def chartTwoPartsP (w' : Word) : Site × Site := (perX ((parentsAt w').current .odd), 0)

/-- `(D_T, V_T)` for the even standard: `(X, 0)` with `X` of the even child. -/
def chartTwoPartsQ (w' : Word) : Site × Site := (perX ((parentsAt w').current .even), 0)

/-- `(D_T, V_T)` for the even alternate: `(A + R, 0)` if `e = 1`, `(A + 2R, B)` if `e = -1`, with
`A, B` the periods of the odd parent and `R` the first period of the even parent. -/
def chartTwoPartsH (w' : Word) : Site × Site :=
  let A := perX (parentsAt w').odd
  let B := perY (parentsAt w').odd
  let R := perX (parentsAt w').even
  if chartSign w' = 1 then (A + R, 0) else (A + 2 • R, B)

/-- `(D_T, V_T)` for the odd alternate: `(A + R, 0)` if `e = -1`, `(A + 2R, B)` if `e = 1`. -/
def chartTwoPartsJ (w' : Word) : Site × Site :=
  let A := perX (parentsAt w').odd
  let B := perY (parentsAt w').odd
  let R := perX (parentsAt w').even
  if chartSign w' = -1 then (A + R, 0) else (A + 2 • R, B)

/-- The chart-two grid of a tile from the physical grid of the turned tile (fl-a 380–388):
`ξ = l(D_T) - 2 i`, `η = j + k(V_T)`, adding `p(V_T) ξ + m(D_T) η` and a constant. In index
coordinates `(ξ / 2, η)` this is `swapGrid U (l / 2) k (2 p) m K`. -/
def chartTwoOf (U : ℤ → ℤ → ℤ) (DV : Site × Site) (K : ℤ) : ℤ → ℤ → ℤ :=
  swapGrid U (partL 2 DV.1 / 2) (partK 2 DV.2) (2 * partP 2 DV.2) (partM 2 DV.1) K

/-- Change of charts for the standards (Lemma "Changes of coordinates"): at a physical word `w`
the chart-two odd standard of `swapW w` is the physical even standard of `w` transported. -/
def ChartTwoLinkP (w : Word) : Prop :=
  ∃ K : ℤ, chartGrid 2 (nativeP 2 (tileNums 2 (Tiles.Standard.swapW w))) =
    chartTwoOf (chartGrid 1 (nativeQ 1 (tileNums 1 w)))
      (chartTwoPartsP (Tiles.Standard.swapW w)) K

/-- The chart-two even standard of `swapW w` is the physical odd standard of `w` transported. -/
def ChartTwoLinkQ (w : Word) : Prop :=
  ∃ K : ℤ, chartGrid 2 (nativeQ 2 (tileNums 2 (Tiles.Standard.swapW w))) =
    chartTwoOf (chartGrid 1 (nativeP 1 (tileNums 1 w)))
      (chartTwoPartsQ (Tiles.Standard.swapW w)) K

/-- The chart-two even alternate of `swapW w` is the physical odd alternate of `w` transported. -/
def ChartTwoLinkH (w : Word) : Prop :=
  ∃ K : ℤ, chartGrid 2 (nativeH 2 (tileNums 2 (Tiles.Standard.swapW w))) =
    chartTwoOf (chartGrid 1 (nativeJ 1 (tileNums 1 w)))
      (chartTwoPartsH (Tiles.Standard.swapW w)) K

/-- The chart-two odd alternate of `swapW w` is the physical even alternate of `w` transported. -/
def ChartTwoLinkJ (w : Word) : Prop :=
  ∃ K : ℤ, chartGrid 2 (nativeJ 2 (tileNums 2 (Tiles.Standard.swapW w))) =
    chartTwoOf (chartGrid 1 (nativeH 1 (tileNums 1 w)))
      (chartTwoPartsJ (Tiles.Standard.swapW w)) K

/-- The other chart of a chart word: `swapW` exchanges chart one and chart two. -/
def otherChart (r : ℕ) : ℕ := 3 - r

/-- Passing from `Q` to `P` at the other chart (fl-a 427–437), in index coordinates: for
`(r, e) ∈ {(1, +), (2, -)}` the point `(j, i)` of normalized `Q` is `(h - i, j)` of normalized
`P` at `swapW w`, otherwise `(i, h / r - j)`; values agree up to allowed affine terms. -/
def OtherChartQ (r : ℕ) (w : Word) : Prop :=
  let T := tileNums r w
  let V := chartGrid (otherChart r) (normP (otherChart r) (tileNums (otherChart r)
    (Tiles.Standard.swapW w)))
  ∃ α β K : ℤ, ∀ j i, chartGrid r (normQ r T) j i =
    (if (r = 1 ↔ T.e = 1) then V (T.h - i) j else V i (T.h / r - j)) +
      α * ((r : ℤ) * j) + β * i + K

/-- Passing from `J` to `H` at the other chart: `(a - i, j)` or `(i - z, 2a / r - j)`. -/
def OtherChartJ (r : ℕ) (w : Word) : Prop :=
  let T := tileNums r w
  let V := chartGrid (otherChart r) (normH (otherChart r) (tileNums (otherChart r)
    (Tiles.Standard.swapW w)))
  ∃ α β K : ℤ, ∀ j i, chartGrid r (normJ r T) j i =
    (if (r = 1 ↔ T.e = 1) then V (T.a - i) j else V (i - T.z) (2 * T.a / r - j)) +
      α * ((r : ℤ) * j) + β * i + K

end FLatticePaper.Section9.SlopeGrid
