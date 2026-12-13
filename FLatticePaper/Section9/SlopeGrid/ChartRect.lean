import FLatticePaper.Section9.SlopeGrid.ChartDefs

/-! # The rectangle rule: data, pieces and the clauses of its proof (Section 9.5)

At a nonbase chart word `v δ 3^N` (`δ = 1, 2`) and `ε = 0, 1` (`P`, `H`), the child's normalized
grid is the grid of `L = Λ x y + y / h`, `Λ = ℓ / h`, on `0 ≤ y ≤ h`. It is assembled from
earlier standards `R_{u,w}` (grid of `w x y / u`) placed on rectangles, the strip grid `J_*` of
`L_* = (b/a) x y - x/(2a)` on the parts `J_i`, and the opposites `(x, y) ↦ (2a - x, h - y)`.

All numbers are those of `RectData`: the parent pairs `(z, γ)`, `(q, φ)` at `v`, second entries
multiplied by the sign `e` of the chart word. Everything is in index coordinates of chart `r`
(`x = r j`); see `ChartDefs`.

The statement `RectRule` says that the child's grid equals every piece on its region. The clause
definitions below follow the paragraphs of the proof (agreement, slope bounds, support,
coverage, `C ≥ 3`); `AssemblyStatement` is the final application of `isGridFun_unique`. -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper

noncomputable section

/-- The numbers of the rectangle induction at the chart word `v δ 3^N` in chart `r`, for the
type `ε` (`0`: odd standard, `1`: even alternate). `one` is `δ = 1`. `z, q` are the parent sizes
at `v` and `γ, φ` their chart slopes, multiplied by the sign of the chart word. -/
structure RectData where
  r : ℕ
  one : Bool
  N : ℕ
  eps : ℕ
  z : ℤ
  q : ℤ
  γ : ℤ
  φ : ℤ

namespace RectData

variable (D : RectData)

/-- The vertical unit `s = 2 / r`. -/
def s : ℕ := vUnit D.r

/-- `a = z + q`: the size of the odd parent at `v δ`. -/
def a : ℤ := D.z + D.q

/-- `b`: the signed slope of the odd parent at `v δ`. -/
def b : ℤ := D.γ + D.φ

/-- `g`: the size of the even parent at `v δ` (`a + z` for `δ = 1`, `q` for `δ = 2`). -/
def g : ℤ := if D.one then D.a + D.z else D.q

/-- `f`: the signed slope of the even parent at `v δ`. -/
def f : ℤ := if D.one then 2 * D.γ + D.φ else D.φ

/-- `c = g + 2 N a`: the size of the even parent at the chart word. -/
def c : ℤ := D.g + 2 * D.N * D.a

/-- `d = f + 2 N b`. -/
def d : ℤ := D.f + 2 * D.N * D.b

/-- `t = 2 N + ε`: the number of strip parts. -/
def t : ℕ := 2 * D.N + D.eps

/-- `h = (t + 1) a + g`: the size of the child. -/
def h : ℤ := (D.t + 1) * D.a + D.g

/-- `ℓ = (t + 1) b + f`: the signed slope of the child. -/
def ell : ℤ := (D.t + 1) * D.b + D.f

/-- The index of the abscissa `x` (exact when `r ∣ x`). -/
def ix (x : ℤ) : ℤ := x / (D.r : ℤ)

/-- The arithmetic facts used by the proof (all follow from the word; card B-W). -/
structure Valid : Prop where
  r_cases : D.r = 1 ∨ D.r = 2
  eps_le : D.eps ≤ 1
  z_nonneg : 0 ≤ D.z
  q_nonneg : 0 ≤ D.q
  det : D.b * D.g - D.a * D.f = 1
  g_zero : D.g = 0 → 1 ≤ D.N
  chart_one : D.r = 1 → Odd D.b ∧ Even D.f ∧ 0 < D.q
  chart_two : D.r = 2 → Odd D.a ∧ Even D.q ∧ 0 < D.z
  z_zero : D.z = 0 → D.r = 1 ∧ D.q = 1
  q_zero : D.q = 0 → D.r = 2 ∧ D.z = 1

/-- In a valid rectangle the vertical unit `s` divides `f` (`f` is even in chart one). -/
theorem Valid.s_dvd_f {D : RectData} (hD : D.Valid) : (D.s : ℤ) ∣ D.f := by
  unfold s vUnit; rcases hD.r_cases with hr | hr
  · obtain ⟨-, hf, -⟩ := hD.chart_one hr
    rw [hr]; exact even_iff_two_dvd.1 hf
  · rw [hr]; exact one_dvd _

/-! ### Profiles and grids -/

/-- The child's profile `L = Λ x y + y / h`, `Λ = ℓ / h`. -/
def childProfile : Profile := xyProfile D.r ((D.ell : ℚ) / D.h) (1 / (D.h : ℚ)) 0 0

/-- The child's grid (normalized; for `P` read at `(x + c, y)` minus `d y`). -/
noncomputable def childGrid : ℤ → ℤ → ℤ := chartGrid D.r D.childProfile

/-- The strip profile `L_* = (b/a) x y - x / (2a)`. -/
def starProfile : Profile := xyProfile D.r ((D.b : ℚ) / D.a) 0 (-1 / (2 * (D.a : ℚ))) 0

/-- The strip grid `J_*`. -/
noncomputable def starGrid : ℤ → ℤ → ℤ := chartGrid D.r D.starProfile

end RectData

/-- The standard profile `w x y / u` of `R_{u,w}` in chart `r`. -/
def stdProfile (r : ℕ) (u w : ℤ) : Profile := xyProfile r ((w : ℚ) / u) 0 0 0

/-- The standard grid `R_{u,w}`. -/
noncomputable def stdGrid (r : ℕ) (u w : ℤ) : ℤ → ℤ → ℤ := chartGrid r (stdProfile r u w)

/-- A piece of the rectangle rule: a set of index points and the reading proposed there. -/
structure Piece where
  region : Set (ℤ × ℤ)
  val : ℤ → ℤ → ℤ

/-- `1` at the point `p₀`, else `0`. -/
def bump (p₀ : ℤ × ℤ) (j i : ℤ) : ℤ := if (j, i) = p₀ then 1 else 0

namespace RectData

variable (D : RectData)

/-! ### The pieces (Section 9.5 and the adjustments of Lemma 9.4) -/

/-- `q = 0` and `δ = 1`: the top right corner `(g, g)` of `F_*` is raised. -/
def adjF (j i : ℤ) : ℤ := if D.q = 0 ∧ D.one = true then bump (D.ix D.g, D.g) j i else 0

/-- `q = 0` and `δ = 2`: the top left corner `(g, a)` of `P_0` is raised. -/
def adjP (j i : ℤ) : ℤ := if D.q = 0 ∧ ¬ D.one then bump (D.ix D.g, D.a) j i else 0

/-- `q = 0` and `δ = 2`: the corner `(2, 0)` of `J_0` is raised, and its opposite `(0, h)`. -/
def adjJ (j i : ℤ) : ℤ :=
  if D.q = 0 ∧ ¬ D.one then bump (D.ix 2, 0) j i + bump (0, D.h) j i else 0

/-- `F_* = [0, g]²` with `R_{g,f}`. Omitted when `g = 0`. -/
def pieceF : Piece where
  region := xyBox D.r 0 D.g 0 D.g
  val j i := stdGrid D.r D.g D.f j i + D.adjF j i

/-- The left end `u_k = g + 2 k a` of `P_k`. -/
def uP (k : ℕ) : ℤ := D.g + 2 * k * D.a

/-- `P_k = [u_k, u_k + 2a] × [0, a]` with `R_{a,b}` and the addition `(f + 2 k b) y`. -/
def pieceP (k : ℕ) : Piece where
  region := xyBox D.r (D.uP k) (D.uP k + 2 * D.a) 0 D.a
  val j i := stdGrid D.r D.a D.b (j - D.ix (D.uP k)) i + (D.f + 2 * k * D.b) * i +
    if k = 0 then D.adjP j i else 0

/-- `S_* = [2a, 2a + c] × [a, a + c]` with `R_{c,d}` and the addition `b x + 2b (y - a) - 1`
(in the child's coordinates). -/
def pieceS : Piece where
  region := xyBox D.r (2 * D.a) (2 * D.a + D.c) D.a (D.a + D.c)
  val j i := stdGrid D.r D.c D.d (j - D.ix (2 * D.a)) (i - D.a) + D.b * ((D.r : ℤ) * j) +
    2 * D.b * (i - D.a) - 1

/-- The region of `J_k`: `J_0 = [0, 2a - q] × [g, g + a] ∪ [q, 2a] × [a, 2a]` shifted up by
`k a`. -/
def regionJ (k : ℕ) : Set (ℤ × ℤ) :=
  xyBox D.r 0 (2 * D.a - D.q) (D.g + k * D.a) (D.g + D.a + k * D.a) ∪
    xyBox D.r D.q (2 * D.a) (D.a + k * D.a) (2 * D.a + k * D.a)

/-- The strip reading: `J_*` with the `q = 0` corner changes. -/
def stripVal (j i : ℤ) : ℤ := D.starGrid j i + D.adjJ j i

/-- `J_k`, `0 ≤ k < t`, all read from the one grid `J_*`. -/
def pieceJ (k : ℕ) : Piece where
  region := D.regionJ k
  val := D.stripVal

/-- The opposite point `(2a - x, h - y)`. -/
def oppPt (p : ℤ × ℤ) : ℤ × ℤ := (D.ix (2 * D.a) - p.1, D.h - p.2)

/-- The opposite of a piece by `U(2a - x, h - y) = U(x, y) - ℓ x - 2 b y + 2 a ℓ + 1`. -/
def oppPiece (P : Piece) : Piece where
  region := {p | D.oppPt p ∈ P.region}
  val j i := P.val (D.ix (2 * D.a) - j) (D.h - i) -
    D.ell * (2 * D.a - (D.r : ℤ) * j) - 2 * D.b * (D.h - i) + 2 * D.a * D.ell + 1

/-- The lower pieces `F_*` (if `g ≠ 0`), `P_0, …, P_N`, `S_*`. -/
def lowerPieces : List Piece :=
  (if D.g = 0 then [] else [D.pieceF]) ++ (List.range (D.N + 1)).map D.pieceP ++ [D.pieceS]

/-- The strip pieces `J_0, …, J_{t-1}` (the family is closed under opposites). -/
def stripPieces : List Piece := (List.range D.t).map D.pieceJ

/-- All pieces: lower pieces, their opposites, and the strip. -/
def pieces : List Piece := D.lowerPieces ++ D.lowerPieces.map D.oppPiece ++ D.stripPieces

/-- The horizontal period in index units: `2h` for `P`, `h` for `H` (in `x`-units). -/
def perJ : ℤ := D.ix (if D.eps = 0 then 2 * D.h else D.h)

/-- The vertical period `h`. -/
def perI : ℤ := D.h

/-! ### The statement -/

/-- **Rectangle rule** (Section 9.5): the child's grid equals every piece on its region. -/
def RectRule : Prop := ∀ P ∈ D.pieces, ∀ p ∈ P.region, D.childGrid p.1 p.2 = P.val p.1 p.2

/-! ### Clauses of the proof -/

/-- `V` has the increments of the child's profile along both periods. -/
def HasIncrements (V : ℤ → ℤ → ℤ) : Prop :=
  ∀ j i, ((V (j + D.perJ) i : ℚ) - V j i =
      D.childProfile.eval (j + D.perJ) i - D.childProfile.eval j i) ∧
    ((V j (i + D.perI) : ℚ) - V j i = D.childProfile.eval j (i + D.perI) - D.childProfile.eval j i)

/-- A candidate: a function equal to every piece on its region, with the increments of `L`. -/
def Candidate (V : ℤ → ℤ → ℤ) : Prop :=
  (∀ P ∈ D.pieces, ∀ p ∈ P.region, V p.1 p.2 = P.val p.1 p.2) ∧ D.HasIncrements V

/-- **Agreement** (Section 9.5): pieces agree where they meet, modulo the periods with the
increments of `L`. -/
def PieceAgree : Prop :=
  ∀ P ∈ D.pieces, ∀ Q ∈ D.pieces, ∀ p ∈ P.region, ∀ k l : ℤ,
    (p.1 + k * D.perJ, p.2 + l * D.perI) ∈ Q.region →
      (Q.val (p.1 + k * D.perJ) (p.2 + l * D.perI) : ℚ) - P.val p.1 p.2 =
        D.childProfile.eval (p.1 + k * D.perJ) (p.2 + l * D.perI) -
          D.childProfile.eval p.1 p.2

/-- **Coverage** (the proof of Lemma 9.4): modulo the periods every elementary square lies in a piece. -/
def Coverage : Prop :=
  ∀ j i, ∃ k l : ℤ, ∃ P ∈ D.pieces, square (j + k * D.perJ) (i + l * D.perI) ⊆ P.region

/-- The difference bounds of the child's profile hold for the reading of `P` along every unit
step inside its region. -/
def PieceBounds (P : Piece) : Prop :=
  (∀ j i, (j, i) ∈ P.region → (j + 1, i) ∈ P.region →
      aFloor D.r (D.childProfile.hslope i) ≤ P.val (j + 1) i - P.val j i ∧
        P.val (j + 1) i - P.val j i ≤ aCeil D.r (D.childProfile.hslope i)) ∧
    ∀ j i, (j, i) ∈ P.region → (j, i + 1) ∈ P.region →
      aFloor D.s (D.childProfile.vslope j) ≤ P.val j (i + 1) - P.val j i ∧
        P.val j (i + 1) - P.val j i ≤ aCeil D.s (D.childProfile.vslope j)

/-- **Slope bounds** (the proof of Lemma 9.4) for every piece. -/
def PieceSlope : Prop := ∀ P ∈ D.pieces, D.PieceBounds P

/-- **Support** (the proof of Lemma 9.4): every candidate has support everywhere. -/
def CandSupport : Prop := ∀ V, D.Candidate V → Support D.r D.s V

/-- **Axes** (the proof of Lemma 9.4): every candidate equals `L` on the axes of `L`. -/
def CandAxis : Prop :=
  ∀ V, D.Candidate V → ∀ j i, OnAxis D.r D.s D.childProfile j i → (V j i : ℚ) =
    D.childProfile.eval j i

/-- Admissibility of the child, strip and standard profiles. -/
def ProfilesAdmissible : Prop :=
  Admissible D.r D.s D.childProfile ∧ Admissible D.r D.s D.starProfile ∧
    Admissible D.r D.s (stdProfile D.r D.a D.b) ∧ Admissible D.r D.s (stdProfile D.r D.c D.d) ∧
      (D.g ≠ 0 → Admissible D.r D.s (stdProfile D.r D.g D.f))

/-! ### Sub-clauses of the agreement paragraph -/

/-- The rows `y = g, a` of `J_*` on `0 ≤ x ≤ 2a` (`q > 0`):
`J_*(x, g) = f x + ⌊x / 2a⌋`, `J_*(x, a) = b x - ⌈x / 2a⌉`, and `J_*(g, y) = f y` between the
two heights. -/
def StripRows : Prop :=
  0 < D.q →
    (∀ j, 0 ≤ (D.r : ℤ) * j → (D.r : ℤ) * j ≤ 2 * D.a →
      D.starGrid j D.g = D.f * ((D.r : ℤ) * j) + (if (D.r : ℤ) * j = 2 * D.a then 1 else 0) ∧
        D.starGrid j D.a = D.b * ((D.r : ℤ) * j) - (if 0 < (D.r : ℤ) * j then 1 else 0)) ∧
    ∀ i, min D.g D.a ≤ i → i ≤ max D.g D.a → D.starGrid (D.ix D.g) i = D.f * i

/-- The overlap `[q, 2a - q] × [min(g, a), max(g, a)]` of `J_0` with the longer lower
standard. -/
def overlapRect : Set (ℤ × ℤ) :=
  xyBox D.r D.q (2 * D.a - D.q) (min D.g D.a) (max D.g D.a)

/-- The lower standard meeting `J_0`: `F_*` for `δ = 1`, `P_0` for `δ = 2`. -/
def lowerStd : Piece := if D.one then D.pieceF else D.pieceP 0

/-- On the overlap the lower standard and `J_*` differ by an affine function (the proof of Lemma 9.4;
this is where the rectangle rule at `v` is used). -/
def OverlapAffine : Prop :=
  0 < D.z → 0 < D.q → ∃ α β κ : ℤ, ∀ p ∈ D.overlapRect,
    D.lowerStd.val p.1 p.2 - D.starGrid p.1 p.2 = α * ((D.r : ℤ) * p.1) + β * p.2 + κ

/-- The readings of the two columns `x = 0, 2` when `q = 0` (the proof of Lemma 9.4): rows
`(0, 0)`, `(0, 2 b y - 1)` for `1 ≤ y < h`, `(1, 2 b h - 1)`. -/
def twoCol (j i : ℤ) : ℤ :=
  if j = 0 then (if i = D.h then 1 else 0) else (if i = 0 then 0 else 2 * D.b * i - 1)

/-- For `q = 0` every piece reads `twoCol` on the two columns. -/
def StripTwoCol : Prop :=
  D.q = 0 → ∀ P ∈ D.pieces, ∀ p ∈ P.region, 0 ≤ p.1 → p.1 ≤ 1 → P.val p.1 p.2 = D.twoCol p.1 p.2

/-- `J_*` obeys the opposite relation (Section 9.5, the proof of Lemma 9.4). -/
def StarOpp : Prop :=
  ∀ j i, D.starGrid (D.ix (2 * D.a) - j) (D.h - i) =
    D.starGrid j i - D.ell * ((D.r : ℤ) * j) - 2 * D.b * i + 2 * D.a * D.ell + 1

/-- The child's grid obeys the opposite relation (Section 9.5). -/
def ChildOpp : Prop :=
  ∀ j i, D.childGrid (D.ix (2 * D.a) - j) (D.h - i) =
    D.childGrid j i - D.ell * ((D.r : ℤ) * j) - 2 * D.b * i + 2 * D.a * D.ell + 1

end RectData

/-- The frame of a standard: `R_{u,w}` equals its profile on the boundary of `[0, W] × [0, u]`
(all four sides are axes). -/
def StdFrame (r : ℕ) (u w W : ℤ) : Prop :=
  ∀ j i, ((r : ℤ) * j = 0 ∨ (r : ℤ) * j = W ∨ i = 0 ∨ i = u) →
    (stdGrid r u w j i : ℚ) = (w : ℚ) / u * ((r : ℚ) * j) * i

namespace RectData

variable (D : RectData)

/-- The frames of the three lower standards: `F_*` on `[0, g]²`, `P_k` on `[0, 2a] × [0, a]`,
`S_*` on `[0, c]²`. -/
def Frames : Prop :=
  (D.g ≠ 0 → StdFrame D.r D.g D.f D.g) ∧ StdFrame D.r D.a D.b (2 * D.a) ∧
    StdFrame D.r D.c D.d D.c

/-- `R_{a,b}` has the period `2a` with increment `2 b y`: all `P_k` are one reading. -/
def StdPeriodic : Prop :=
  ∀ j i, stdGrid D.r D.a D.b (j + D.ix (2 * D.a)) i = stdGrid D.r D.a D.b j i + 2 * D.b * i

/-! ### `C ≥ 3` -/

/-- Every elementary square inside a piece has mixed difference at least three in the
orientation `sign b` of the child (the proof of Lemma 9.4; from the induction hypothesis). -/
def PieceMixed : Prop :=
  ∀ P ∈ D.pieces, ∀ j i, square j i ⊆ P.region → 3 ≤ Int.sign D.b * sqMixed P.val j i

/-- `C ≥ 3` for the child's grid, in the orientation `sign b`. -/
def ChildMixed : Prop := MixedGood (Int.sign D.b) D.childGrid

end RectData

/-! ### The statements of the cards (each a `Prop`, to be proved) -/

/-- Final assembly by `isGridFun_unique` (the proof of Lemma 9.4, "Apply Lemma grid"). -/
def AssemblyStatement : Prop :=
  ∀ D : RectData, D.Valid → D.ProfilesAdmissible → D.PieceAgree → D.Coverage → D.PieceSlope →
    D.CandSupport → D.CandAxis → D.RectRule

/-- Agreement from its sub-clauses (Section 9.5). -/
def AgreementStatement : Prop :=
  ∀ D : RectData, D.Valid → D.ProfilesAdmissible → D.Frames → D.StdPeriodic → D.StripRows →
    D.OverlapAffine → D.StripTwoCol → D.StarOpp → D.PieceAgree

/-- The explicit readings: frames, periodicity, the strip rows, the `q = 0` columns and the
opposite relations. -/
def ReadingsStatement : Prop :=
  ∀ D : RectData, D.Valid →
    D.ProfilesAdmissible ∧ D.Frames ∧ D.StdPeriodic ∧ D.StripRows ∧ D.StripTwoCol ∧
      D.StarOpp ∧ D.ChildOpp

/-- Coverage is geometry of the pieces. -/
def CoverageStatement : Prop := ∀ D : RectData, D.Valid → D.Coverage

/-- Slope bounds (the proof of Lemma 9.4). -/
def SlopeStatement : Prop := ∀ D : RectData, D.Valid → D.StripTwoCol → D.PieceSlope

/-- Support and axes (the proof of Lemma 9.4). -/
def SupportStatement : Prop :=
  ∀ D : RectData, D.Valid → D.ProfilesAdmissible → D.Frames → D.StripRows → D.StripTwoCol →
    D.PieceAgree → D.Coverage → D.CandSupport ∧ D.CandAxis

/-- `C ≥ 3` for the child from the pieces (the proof of Lemma 9.4). -/
def MixedStatement : Prop :=
  ∀ D : RectData, D.Valid → D.RectRule → D.Coverage → D.PieceMixed → D.ChildMixed

end

end FLatticePaper.Section9.SlopeGrid
