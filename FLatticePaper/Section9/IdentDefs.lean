import FLatticePaper.Section9.Swap
import FLatticePaper.Section9.SlopeGrid.Periods
import FLatticePaper.Section9.SlopeGrid.ChartInduction

/-! # Identification with the tile odometers: the notions (fl-a 733–1069)

The physical inverse fields `invField (physGrid w t)` are compared with the tile odometers of a
joint family through the following notions.

* `Ambient U`: a grid as in Lemma "Inversion": the grid rules of some profile and `C ≥ 3`.
* `Determines R V S g`: every ambient grid equal to `V` on the cells `R` has the inverse `g` on
  the sites `S` (fl-a 735–741, "a grid part determines a reading").
* `physPart w t`: the closed part of the tile type `t` at the physical word `w`, in the native
  index coordinates of chart one (the table of fl-a 428–436, reflected for `e = -1`).
* `bump`, `baseCorners`, `PartVariant`: the unit increase at the lower left or upper right corner
  of a base part (fl-a 788, 515–518).
* `baseOmit`: the omitted sites of Lemma "Base readings" and their half-turns (fl-a 790–797).
* `Placement`: translation or reversal of a grid with an added affine function (Lemma
  "Changes of coordinates", `shiftGrid`, `reverseGrid`), with its action on cells and sites.
* `Leaf`, `leaves f w t`: the pieces of the tile decomposition of the family at `w`
  (`tileOddPieces` and its siblings), the L-corrected copies replaced by the pieces of their
  own decompositions (`evenLPieces`, `oddLPieces`), each with the word and type of its source
  tile (`none` for the initial letters `T_{0/1}`, `T_{1/1}`, `T^d_{1/1}`).

Index conventions are those of `SlopeGrid.Defs`: a grid is read `U j i`, cells are `(j, i)`,
sites are `(x, y)`. -/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SurgicalWeak (regsAt)
open FLatticePaper.Tiles.SurgicalAlt (altTypeOf altQ1Coeff altP1Coeff)

/-! ### Ambient grids and determination -/

/-- An ambient grid as in Lemma "Inversion": it obeys the grid rules of some profile in the
physical chart and every mixed difference is at least three. -/
def Ambient (U : ℤ → ℤ → ℤ) : Prop :=
  (∃ L : Profile, GridRules 1 2 L U) ∧ ∀ i j, 3 ≤ mixed U i j

/-- The values of `V` on the cells `R` determine the readings `g` on the sites `S`: every
ambient grid that equals `V` on `R` has inverse field `g` on `S`. -/
def Determines (R : Set (ℤ × ℤ)) (V : ℤ → ℤ → ℤ) (S : Set Site) (g : Site → ℤ) : Prop :=
  ∀ U : ℤ → ℤ → ℤ, Ambient U → (∀ p ∈ R, U p.1 p.2 = V p.1 p.2) → ∀ z ∈ S, invField U z = g z

/-! ### Parts of the physical tiles -/

/-- The part of a tile type in normalized chart coordinates (the table of fl-a 428–436). -/
def normPart (T : TileNums) : TileType → Set (ℤ × ℤ)
  | .P => partRegionP 1 T
  | .Q => partRegionQ 1 T
  | .H => partRegionH 1 T
  | .J => partRegionJ 1 T

/-- The width `L₀` of the normalizing reflection of a tile type. -/
def lZero (T : TileNums) : TileType → ℤ
  | .P => lZeroP T
  | .Q => lZeroQ T
  | .H => lZeroQ T
  | .J => lZeroJ T

/-- The closed part of the tile type `t` at the physical word `w` in the native index
coordinates `(j, i)` of chart one: the normalized part with `x = j` for `e = 1` and
`x = L₀ - j` for `e = -1` (fl-a 420–436). At the base words `3^k` it is the set of cells of the
rows (bases) (fl-a 562–570). -/
def physPart (w : Word) (t : TileType) : Set (ℤ × ℤ) :=
  {p | (if (tileNums 1 w).e = 1 then p else (lZero (tileNums 1 w) t - p.1, p.2)) ∈
    normPart (tileNums 1 w) t}

/-! ### Corner increases and omissions at the base words -/

/-- The grid `V` with a unit increase at the cell `c`. -/
def bump (c : ℤ × ℤ) (V : ℤ → ℤ → ℤ) : ℤ → ℤ → ℤ :=
  fun j i => V j i + if (j, i) = c then 1 else 0

/-- The lower left and upper right cells of the base part of a standard or of `H`, where
Lemma "Base readings" allows a unit increase (fl-a 788): `(0,0), (2,1)` for `P`, `(0,0), (1,1)`
for `Q`, `(-1,0), (1,1)` for `H`, none for `J`. -/
def baseCorners : TileType → List (ℤ × ℤ)
  | .P => [(0, 0), (2, 1)]
  | .Q => [(0, 0), (1, 1)]
  | .H => [(-1, 0), (1, 1)]
  | .J => []

/-- The grids that may stand on the part of the tile `(u, t)` inside a later grid: the physical
grid itself, or at a base word the physical grid with a unit increase at a corner of the part
(the adjustments for `q = 0` of Lemma "Rectangle rule", fl-a 515–518, read physically,
fl-a 1001–1009). -/
def PartVariant (u : Word) (t : TileType) (V : ℤ → ℤ → ℤ) : Prop :=
  V = physGrid u t ∨ (Standard.IsBase u ∧ ∃ c ∈ baseCorners t, V = bump c (physGrid u t))

/-- The listed omissions of Lemma "Base readings" (fl-a 790–797), before the half-turns:
`(3, d), (3, d + 1)` for `H` at a base word (`d` the denominator of the even child) and
`(3,0), (3,1), (4,0), (4,1), (4,2)` for `J` at the empty word. -/
def baseOmitListed (u : Word) : TileType → Set Site
  | .H => {z | Standard.IsBase u ∧ (z = (3, (fracEven u).den) ∨ z = (3, (fracEven u).den + 1))}
  | .J => {z | u = [] ∧ (z = (3, 0) ∨ z = (3, 1) ∨ z = (4, 0) ∨ z = (4, 1) ∨ z = (4, 2))}
  | .P => ∅
  | .Q => ∅

/-- The omitted sites of Lemma "Base readings" together with their half-turns about the centre
`physCentre u t` of the tile. Empty except for `H` at the base words and `J` at the empty
word. -/
def baseOmit (u : Word) (t : TileType) : Set Site :=
  baseOmitListed u t ∪ {z | physCentre u t - z ∈ baseOmitListed u t}

/-! ### Placements of grids (Lemma "Changes of coordinates") -/

/-- A placement of a grid: the translation `shiftGrid U n b α β K`, or the reversal
`reverseGrid U n b α β K` when `rev` is set. -/
structure Placement where
  rev : Bool
  n : ℤ
  b : ℤ
  α : ℤ
  β : ℤ
  K : ℤ

namespace Placement

/-- The placed grid. -/
def grid (P : Placement) (U : ℤ → ℤ → ℤ) : ℤ → ℤ → ℤ :=
  if P.rev then reverseGrid U P.n P.b P.α P.β P.K else shiftGrid U P.n P.b P.α P.β P.K

/-- The cell where the placed grid reads the old cell `c`: `c + (n, b)`, or `(n, b) - c` for a
reversal. -/
def cell (P : Placement) (c : ℤ × ℤ) : ℤ × ℤ :=
  if P.rev then (P.n - c.1, P.b - c.2) else (c.1 + P.n, c.2 + P.b)

/-- The plane vector of the placement: the translation `(α + 2b - β - n, β + n)`
(`invField_shiftGrid`), or the centre `(2b + β - n + 1 - α, n - 1 - β)` of a reversal
(`invField_reverseGrid`). -/
def vec (P : Placement) : Site :=
  if P.rev then (2 * P.b + P.β - P.n + 1 - P.α, P.n - 1 - P.β)
  else (P.α + 2 * P.b - P.β - P.n, P.β + P.n)

/-- The site where the placed inverse reads the old site `z`: `z + vec` or `vec - z`. -/
def site (P : Placement) (z : Site) : Site :=
  if P.rev then P.vec - z else z + P.vec

/-- The gradient added to the inverse: `(b, b - β)`, or `-(b, b + β)` for a reversal. -/
def slope (P : Placement) : Site :=
  if P.rev then (-P.b, -(P.b + P.β)) else (P.b, P.b - P.β)

/-- The constant added to the inverse (`invField_shiftGrid`, `invField_reverseGrid`). -/
def const (P : Placement) : ℤ :=
  if P.rev then P.b ^ 2 + P.n * (P.n - 1) / 2 - (P.n - 1 - P.β) * (P.n - P.β) / 2 - P.K
  else P.b * P.α + P.b ^ 2 - P.β * (P.β + 1) / 2 - P.K

end Placement

/-! ### The leaves of a tile decomposition -/

/-- A leaf of the decomposition of a tile odometer: a placed piece and its source, the word and
type of the tile odometer it copies (`none` for an initial letter odometer). -/
structure Leaf where
  piece : JointFamily.Piece
  src : Option (Word × TileType)

/-- The omitted sites of the source of a leaf, in the coordinates of the source. -/
def Leaf.omit (l : Leaf) : Set Site :=
  match l.src with
  | some (u, t) => baseOmit u t
  | none => ∅

/-- The sites of a leaf: its placed domain, off the exceptional points of the piece and off the
placed omissions of its source. -/
def Leaf.sites (l : Leaf) : Set Site :=
  {x | x ∈ l.piece.placed ∧ x ∉ l.piece.exc ∧ x - l.piece.off ∉ l.omit}

/-- A piece of an L-corrected odometer read in the frame of the tile that contains the
L-corrected copy at `off` with affine factor `aff`. -/
def composePiece (off aff : Site) (p : JointFamily.Piece) : JointFamily.Piece :=
  { odo := p.odo, off := off + p.off, aff := aff + p.aff, exc := (· + off) '' p.exc }

/-- The source of a register piece of type `t`. -/
def regSrc (r : Option Word) (t : TileType) : Option (Word × TileType) :=
  r.map fun u => (u, t)

/-- The sources of `oddLPieces S _ _ _ _ w plus elong`, in order: the stems (`Q` of the even
register of `pre`), the bridge (`P` of the odd register), the heads (`H` of the even
register). -/
def oddLSrcs (w : Word) (elong : Bool) : List (Option (Word × TileType)) :=
  let pre := stripTrailing Digit.two w
  let k := trailingCount Digit.two w
  let nh := 2 * (k + 1) - (if elong then 0 else 1)
  List.replicate (k + 1) (regSrc (regsAt pre).2 .Q) ++ [regSrc (regsAt pre).1 .P] ++
    List.replicate nh (regSrc (regsAt pre).2 .H)

/-- The sources of `evenLPieces S _ _ _ _ w plus elong`, in order: the stems (`P` of the odd
register of `pre`), the bridge (`Q` of the even register, absent in case `01` after `2^j`), the
copy of `T^d_{1/1}` after `2^j`, the heads (`J` of the odd register). -/
def evenLSrcs (w : Word) (plus elong : Bool) : List (Option (Word × TileType)) :=
  let pre := stripTrailing Digit.three w
  let k := trailingCount Digit.three w
  let double : Bool := !pre.isEmpty && pre.all (fun d => decide (d = Digit.two))
  let case01 : Bool := !W1Odd w && !plus
  let nh := 2 * (k + 1) - (if elong then 0 else 1)
  List.replicate (k + 1) (regSrc (regsAt pre).1 .P) ++
    (if double && case01 then [] else [regSrc (regsAt pre).2 .Q]) ++
    (if double then [none] else []) ++ List.replicate nh (regSrc (regsAt pre).1 .J)

/-- A slot of a tile decomposition: a plain copy of a source, or an L-corrected copy given by
the leaves of its own decomposition. -/
inductive Slot
  | plain (s : Option (Word × TileType))
  | corr (ls : List Leaf)

/-- Pair the pieces with their slots and replace each L-corrected copy by its leaves, read in
the frame of the tile. -/
def expand (ps : List JointFamily.Piece) (slots : List Slot) : List Leaf :=
  (List.zipWith (fun p s => match s with
    | .plain src => [Leaf.mk p src]
    | .corr ls => ls.map fun l => Leaf.mk (composePiece p.off p.aff l.piece) l.src)
    ps slots).flatten

/-- The leaves of the odd L-corrected odometer `lOdd plus elong` of the family at `u`. -/
def oddLLeaves (f : Word → JSlice) (u : Word) (plus elong : Bool) : List Leaf :=
  let g := below f u
  List.zipWith Leaf.mk
    (oddLPieces JointFamilyPaper.paperJointData.S (fun v => (g v).tOdd) (fun v => (g v).tEven)
      (fun v => (g v).aOdd) (fun v => (g v).aEven) u plus elong)
    (oddLSrcs u elong)

/-- The leaves of the even L-corrected odometer `lEven plus elong` of the family at `u`. -/
def evenLLeaves (f : Word → JSlice) (u : Word) (plus elong : Bool) : List Leaf :=
  let g := below f u
  List.zipWith Leaf.mk
    (evenLPieces JointFamilyPaper.paperJointData.S (fun v => (g v).tOdd) (fun v => (g v).tEven)
      (fun v => (g v).aOdd) (fun v => (g v).aEven) u plus elong)
    (evenLSrcs u plus elong)

/-- The leaves of the tile decomposition of the tile odometer of type `t` at `w` in the family
`f` (definition of tile odometers, `TilePart`): the decomposition of `TilePart` with each
L-corrected copy (`CorrectedAfterThree`, `CorrectedAfterTwo`) replaced by the pieces of its
decomposition (`LPart` at `w.dropLast`). Meaningful at the words that are not base words. -/
def leaves (f : Word → JSlice) (w : Word) : TileType → List Leaf
  | .P =>
    let g := below f w
    let c3 : Bool := decide (w.getLast? = some Digit.three)
    let o := W1Odd w
    let sP := regSrc (regsAt w).1 .P
    let sQ := regSrc (regsAt w).2 .Q
    let Lp := evenLLeaves f w.dropLast true false
    let Lm := evenLLeaves f w.dropLast false false
    expand (tileOddPieces JointFamilyPaper.paperJointData.S (fun u => (g u).tOdd)
        (fun u => (g u).tEven) (fun u => (g u).lEven) w)
      [.plain sP, .plain sP,
        if c3 && o then .corr Lp else .plain sQ, if c3 && !o then .corr Lp else .plain sQ,
        if c3 && !o then .corr Lm else .plain sQ, if c3 && o then .corr Lm else .plain sQ]
  | .Q =>
    let g := below f w
    let c2 : Bool := decide (w.getLast? = some Digit.two)
    let sP := regSrc (regsAt w).1 .P
    let sQ := regSrc (regsAt w).2 .Q
    let Lp := oddLLeaves f w.dropLast true false
    let Lm := oddLLeaves f w.dropLast false false
    expand (tileEvenPieces JointFamilyPaper.paperJointData.S (fun u => (g u).tOdd)
        (fun u => (g u).tEven) (fun u => (g u).lOdd) w)
      [.plain sP, if c2 then .corr Lm else .plain sP, if c2 then .corr Lp else .plain sP,
        .plain sP, .plain sQ, .plain sQ]
  | .J =>
    let g := below f w
    let c2 : Bool := decide (w.getLast? = some Digit.two)
    let sP := regSrc (regsAt w).1 .P
    let sQ := regSrc (regsAt w).2 .Q
    let Lp := oddLLeaves f w.dropLast true true
    let Lm := oddLLeaves f w.dropLast false true
    expand (tileAltOddPieces JointFamilyPaper.paperJointData.S (fun u => (g u).tOdd)
        (fun u => (g u).tEven) (fun u => (g u).aOdd) (fun u => (g u).aEven)
        (fun u => (g u).lOdd) w)
      ([.plain sP, if c2 then .corr Lm else .plain sP, if c2 then .corr Lp else .plain sP,
        .plain sP, .plain sQ, .plain sQ] ++
        (match (altTypeOf w).bind (fun ty => altQ1Coeff (W1Odd w) ty) with
          | none => []
          | some _ => [.plain (regSrc (regsAt w).2 .H)]))
  | .H =>
    let g := below f w
    let c3 : Bool := decide (w.getLast? = some Digit.three)
    let sP := regSrc (regsAt w).1 .P
    let sQ := regSrc (regsAt w).2 .Q
    let Lp := evenLLeaves f w.dropLast true true
    let Lm := evenLLeaves f w.dropLast false true
    expand (tileAltEvenPieces JointFamilyPaper.paperJointData.S (fun u => (g u).tOdd)
        (fun u => (g u).tEven) (fun u => (g u).aOdd) (fun u => (g u).aEven)
        (fun u => (g u).lEven) w)
      ([if c3 then .corr Lp else .plain sQ, .plain sQ, .plain sQ,
        if c3 then .corr Lm else .plain sQ, .plain sP, .plain sP] ++
        (match (altTypeOf w).bind (fun ty => altP1Coeff (W1Odd w) ty) with
          | none => []
          | some _ => [.plain (regSrc (regsAt w).1 .J)]))

end FLatticePaper.Section9.Ident
