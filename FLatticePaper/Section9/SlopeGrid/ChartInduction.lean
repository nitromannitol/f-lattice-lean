import FLatticePaper.Section9.SlopeGrid.ChartRect

/-! # The rectangle induction on words (fl-a 452–465, 523–537, 712–731)

The numbers of `RectData` at a chart word `v δ 3^N = donorWord v one N` (`one` is `δ = 1`), the
statements that link the child's grid and the pieces to the tiles of earlier words, and the
claim proved by strong induction on the length, in both charts at once: at a physical word `w`
and at its turn `swapW w`, the rectangle rule (nonbase words) and `C ≥ 3` for the four tiles. -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper FLatticePaper.Farey

/-- The numbers of the rectangle induction at the chart word `donorWord v one N` in chart `r`:
the chart pairs of the parents at `v`, second entries multiplied by the sign of the chart
word. -/
def rectData (r : ℕ) (v : Word) (one : Bool) (N eps : ℕ) : RectData where
  r := r
  one := one
  N := N
  eps := eps
  z := (chartPair r (parentsAt v).odd).1
  q := (chartPair r (parentsAt v).even).1
  γ := chartSign (donorWord v one N) * (chartPair r (parentsAt v).odd).2
  φ := chartSign (donorWord v one N) * (chartPair r (parentsAt v).even).2

/-- The rectangle rule at a chart word, for `P` (`ε = 0`) and `H` (`ε = 1`). -/
def RectRuleAt (r : ℕ) (w : Word) : Prop :=
  ∀ v one N, w = donorWord v one N → ∀ eps ≤ 1, (rectData r v one N eps).RectRule

/-- `C ≥ 3` of the child's grid at a chart word, for `P` and `H`. -/
def ChildMixedAt (r : ℕ) (w : Word) : Prop :=
  ∀ v one N, w = donorWord v one N → ∀ eps ≤ 1, (rectData r v one N eps).ChildMixed

/-- `C ≥ 3` for the four native grids of a chart word, in the orientation of the chart. In
chart one this is the physical `C ≥ 3`. -/
def ChartMixedAt (r : ℕ) (w : Word) : Prop :=
  MixedGood (chartOrient r) (chartGrid r (nativeP r (tileNums r w))) ∧
    MixedGood (chartOrient r) (chartGrid r (nativeQ r (tileNums r w))) ∧
      MixedGood (chartOrient r) (chartGrid r (nativeJ r (tileNums r w))) ∧
        MixedGood (chartOrient r) (chartGrid r (nativeH r (tileNums r w)))

/-- What the induction proves at a chart word. -/
def InductionClaim (r : ℕ) (w : Word) : Prop :=
  (¬ Tiles.Standard.IsBase w → RectRuleAt r w) ∧ ChartMixedAt r w

/-- The induction hypothesis below length `n`, in both charts. -/
def ClaimBelow (n : ℕ) : Prop := ∀ r u, IsChartWord r u → u.length < n → InductionClaim r u

/-! ### Links between the child, the pieces and the tiles (card B1) -/

/-- The child's grid of `RectData` is the normalized `P` read at `(x + c, y)` minus `d y`. -/
def ChildLinkP (r : ℕ) (v : Word) (one : Bool) (N : ℕ) : Prop :=
  let D := rectData r v one N 0
  ∀ j i, D.childGrid j i =
    chartGrid r (normP r (tileNums r (donorWord v one N))) (j + D.ix D.c) i - D.d * i

/-- The child's grid of `RectData` is the normalized `H`. -/
def ChildLinkH (r : ℕ) (v : Word) (one : Bool) (N : ℕ) : Prop :=
  (rectData r v one N 1).childGrid = chartGrid r (normH r (tileNums r (donorWord v one N)))

/-- `J_*` is the normalized `J` of `v` at the arguments of (args) (fl-a 504–511):
`(2a - x, y - a)` adding `b x + 2b (y - a) - 1` for `δ = 1`, `(x, y - q)` adding `f x` for
`δ = 2`; normalized with the sign at `v`. -/
def ArgsLink (r : ℕ) (v : Word) (one : Bool) (N eps : ℕ) : Prop :=
  let D := rectData r v one N eps
  let V := chartGrid r (normJ r (tileNums r v))
  ∀ j i, D.starGrid j i =
    if one then V (D.ix (2 * D.a) - j) (i - D.a) + D.b * ((r : ℤ) * j) + 2 * D.b * (i - D.a) - 1
    else V j (i - D.q) + D.f * ((r : ℤ) * j)

/-- Horizontal reflection of a standard on its width `μ u` negates the slope and adds
`μ w y` (fl-a 479–482). -/
def StdReflect (r : ℕ) (u w μ : ℤ) : Prop :=
  ∀ j i, stdGrid r u (-w) j i = stdGrid r u w (μ * u / r - j) i - μ * w * i

/-- The links at a chart word of chart `r`: normalization of the four tiles, the other chart,
the child and the strip. -/
def LinksAt (r : ℕ) (w : Word) : Prop :=
  NormLinkP r w ∧ NormLinkQ r w ∧ NormLinkH r w ∧ NormLinkJ r w ∧
    OtherChartQ r w ∧ OtherChartJ r w ∧
      ∀ v one N, w = donorWord v one N →
        ChildLinkP r v one N ∧ ChildLinkH r v one N ∧ ∀ eps ≤ 1, ArgsLink r v one N eps

/-- The links of both charts and the change of chart at every physical word. -/
def LinksStatement : Prop :=
  ∀ w, IsChartWord 1 w →
    LinksAt 1 w ∧ LinksAt 2 (Tiles.Standard.swapW w) ∧
      ChartTwoLinkP w ∧ ChartTwoLinkQ w ∧ ChartTwoLinkH w ∧ ChartTwoLinkJ w

/-- The numbers of every nonbase chart word satisfy `RectData.Valid` (card B-W). At the chart-two
words `2^(k+1)` (base, `g = 0`, `N = 0`) the field `g_zero` fails. -/
def ValidStatement : Prop :=
  ∀ r v one N, IsChartWord r (donorWord v one N) → ¬ Tiles.Standard.IsBase (donorWord v one N) →
    ∀ eps ≤ 1, (rectData r v one N eps).Valid

/-! ### The base words (fl-a 523–537) -/

/-- The rows (bases) at the physical base word `3^k`: `n = 1`, `m = d + 1` of the child. -/
def BaseRows (k : ℕ) : Prop :=
  let w := List.replicate k Digit.three
  let T := tileNums 1 w
  let mo := ((parentsAt w).current .odd).den + 1
  let me := ((parentsAt w).current .even).den + 1
  let UP := chartGrid 1 (nativeP 1 T)
  let UQ := chartGrid 1 (nativeQ 1 T)
  let UJ := chartGrid 1 (nativeJ 1 T)
  let UH := chartGrid 1 (nativeH 1 T)
  (UQ 0 0 = 0 ∧ UQ 1 0 = 0 ∧ UQ 0 1 = 0 ∧ UQ 1 1 = me) ∧
    (UP 0 0 = 0 ∧ UP 1 0 = 0 ∧ UP 2 0 = 0 ∧ UP 0 1 = 0 ∧ UP 1 1 = mo ∧ UP 2 1 = 2 * mo) ∧
      (UJ 0 0 = 0 ∧ UJ 1 0 = 0 ∧ UJ 2 0 = 1 ∧ UJ 0 1 = 0 ∧ UJ 1 1 = mo ∧ UJ 2 1 = 2 * mo + 1) ∧
        (UH (-1) 0 = 0 ∧ UH 0 0 = 0 ∧ UH 1 0 = 0 ∧
          UH (-1) 1 = 1 - me ∧ UH 0 1 = 1 ∧ UH 1 1 = 1 + me)

/-- The base case: the rows, and `C ≥ 3` at `3^k` and its turn `2^k`. -/
def BaseStatement : Prop :=
  ∀ k : ℕ, BaseRows k ∧ ChartMixedAt 1 (List.replicate k Digit.three) ∧
    ChartMixedAt 2 (List.replicate k Digit.two)

/-! ### The induction step -/

/-- The overlap clause from the induction hypothesis at `v` (fl-a 562–586). -/
def OverlapStatement : Prop :=
  ∀ r v one N, IsChartWord r (donorWord v one N) → ¬ Tiles.Standard.IsBase (donorWord v one N) →
    ClaimBelow (v.length + 1) → ∀ eps ≤ 1, (rectData r v one N eps).OverlapAffine

/-- `C ≥ 3` on every piece from the induction hypothesis (fl-a 712–731). -/
def PieceMixedStatement : Prop :=
  ∀ r v one N, IsChartWord r (donorWord v one N) → ¬ Tiles.Standard.IsBase (donorWord v one N) →
    ClaimBelow (donorWord v one N).length →
      ∀ eps ≤ 1, (rectData r v one N eps).PieceMixed

/-- From the children's `C ≥ 3` in both charts to the four tiles at a nonbase physical word
(`P`, `H` in chart one; `Q`, `J` from `P`, `H` in chart two). -/
def ChartMixedStatement : Prop :=
  ∀ w, IsChartWord 1 w → ¬ Tiles.Standard.IsBase w → ChildMixedAt 1 w →
    ChildMixedAt 2 (Tiles.Standard.swapW w) →
      ChartMixedAt 1 w ∧ ChartMixedAt 2 (Tiles.Standard.swapW w)

/-- **The rectangle induction** (Lemma "Rectangle rule"): at every physical word and its turn,
the rectangle rule and `C ≥ 3` for the four tiles. -/
def RectangleInduction : Prop :=
  ∀ w, IsChartWord 1 w → InductionClaim 1 w ∧ InductionClaim 2 (Tiles.Standard.swapW w)

/-- The output used by inversion: physical `C ≥ 3` for the four tiles at every physical word,
in the form of `Defs.mixed`. -/
def PhysicalC : Prop :=
  ∀ w, IsChartWord 1 w → ∀ i j : ℤ,
    3 ≤ mixed (gridFun 1 2 (nativeP 1 (tileNums 1 w))) i j ∧
      3 ≤ mixed (gridFun 1 2 (nativeQ 1 (tileNums 1 w))) i j ∧
        3 ≤ mixed (gridFun 1 2 (nativeJ 1 (tileNums 1 w))) i j ∧
          3 ≤ mixed (gridFun 1 2 (nativeH 1 (tileNums 1 w))) i j

end FLatticePaper.Section9.SlopeGrid
