import FLatticePaper.Tiles.LSidesOddH

/-! # Two base facts for the horizontal sides of the odd L-corrections

Statements only, proved elsewhere (base cases).

* `BaseAltBottomInput`: at a base word `u` the forward horizontal string of `w_h(q₀)` at the origin lies in the even alternate
  tile of `u` (the base analogue of `lemma:alternate_tile_properties` (3), which `AltItem3.alt_item3_even` gives at the other
  words). Numerically true for `u = ()`, `3^j`, `2^j`, `j ≤ 6` (`tmp-w5/lsides/basefacts.py`).
* `TripleBottomBaseInput`: at `3^j` (`j ≥ 1`) the bottom string of the odd base tile is covered by the bottom strings of two
  copies of the even base tile of `3^{j-1}`, at `0` and at `v_{q,1}`, and by the copy of `T_{0/1}` at the shifted bridge of the
  `-` odd L-correction; the odd base odometer agrees with the even base odometer of `3^{j-1}` up to a constant on the bottom
  string of each copy and with `o_{0/1}` on the whole bridge (affine factors `0`). Numerically true for `j ≤ 6` (constants `0`;
  on the whole second copy the difference takes two values, so the agreement is stated on its bottom string only).
* `BaseAltLeftInput`: at a base word `u` the reversed vertical string of `w_v(p₀)` at the origin lies in the odd alternate tile
  of `u` (the base analogue of `lemma:alternate_tile_properties` (3) for the left string, which `AltItem3.alt_item3_odd` gives at
  the other words; the alternate shift `altOffsetS u` is `0` at a base word). Numerically true for `u = ()`, `3^j`, `2^j`,
  `j ≤ 7` (`tmp-w5/lsides/baseleft.py`).
* `DoubleLeftBaseInput`: at `2^j` (`j ≥ 1`) the left string of the even base tile is covered by the left strings of two copies
  of the odd base tile of `2^{j-1}`, at `v_{q,2}` and `v_{q,2} + v_{p,2}` (affine factors `a_{q,2}` and `a_{q,2} + a_{p,2}`), and by
  `T_{1/1}` at `0`; the even base odometer agrees with each copy up to a constant there; the left string of `2^{j-1}` moved by
  `(0, 1)` avoids the stair `A` of the exceptional points of the first head of the `+` even L-correction; and the even base
  odometer at `(1, 2)` and `(1, 1)` differs from the odd base odometer of `2^{j-1}` at `(0, 1)` and `(0, 0)` by the same amount
  (the last stem of the L-correction sits at `(1, 1)`). Numerically true for `j ≤ 7` (`tmp-w5/lsides/doubleleft.py`). -/

namespace FLatticePaper.Tiles.LSidesBaseFacts

open FLatticePaper.Farey
open FLatticePaper.Construction (texV1Even texV2 paperNearStairAltA)
open FLatticePaper.Tiles
open FLatticePaper.Tiles.Standard (IsBase)
open FLatticePaper.Tiles.SiteStrings (hWordOf vWordOf)
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.WeakStepPaper (paperS)
open FLatticePaper.Tiles.LSidesOddV (PlacedEqA)
open FLatticePaper.Tiles.LSidesOddH (StrEq)
open FLatticePaper.Tiles.TileHalfTurnL (oBridgePos)

/-- **The forward horizontal string at the origin lies in the even alternate tile, at a base word.** Stated, not proved here. -/
def BaseAltBottomInput : Prop :=
  ∀ u : Word, IsBase u → ∀ x ∈ placedSites (hStringAt (hWordOf u true) 0),
    x ∈ SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles u

/-- **The bottom string of the odd base tile of `3^j`** (`j ≥ 1`), for the horizontal side of the `-` odd L-correction. Stated, not
proved here. -/
def TripleBottomBaseInput : Prop :=
  ∀ (j : ℕ), 1 ≤ j → ∀ (O E O' E' : PartialOdometer), SurgicalWeak.PaperBaseCond (List.replicate j Digit.three) O E →
    SurgicalWeak.PaperBaseCond (List.replicate (j - 1) Digit.three) O' E' →
      StrEq O E' (hStringAt (hWordOf (List.replicate (j - 1) Digit.three) true) 0) 0 0 ∧
      StrEq O E' (hStringAt (hWordOf (List.replicate (j - 1) Digit.three) true) 0)
        (texV1Even (parentsAt (List.replicate j Digit.three)).even) 0 ∧
      PlacedEqA O paperS.zeroO
        (oBridgePos (List.replicate j Digit.three) false + LCorrections.oddBridgeShift true false false) 0 ∧
      ∀ x ∈ placedSites (hStringAt (hWordOf (List.replicate j Digit.three) false) 0),
        x ∈ placedSites (hStringAt (hWordOf (List.replicate (j - 1) Digit.three) true) 0) ∨
          x - texV1Even (parentsAt (List.replicate j Digit.three)).even ∈
            placedSites (hStringAt (hWordOf (List.replicate (j - 1) Digit.three) true) 0) ∨
          x - (oBridgePos (List.replicate j Digit.three) false + LCorrections.oddBridgeShift true false false) ∈
            paperS.zeroO.dom

/-- **The left string at the origin lies in the odd alternate tile, at a base word.** Stated, not proved here. -/
def BaseAltLeftInput : Prop :=
  ∀ u : Word, IsBase u → ∀ y ∈ placedSites (vRevStringAt (vWordOf u false).reverse 0),
    y ∈ SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles u

/-- **The left string of the even base tile of `2^j`** (`j ≥ 1`), for the vertical side of the `+` even L-correction in the double
case. Stated, not proved here. -/
def DoubleLeftBaseInput : Prop :=
  ∀ (j : ℕ), 1 ≤ j →
    (∀ y ∈ placedSites (vRevStringAt (vWordOf (List.replicate (j - 1) Digit.two) false).reverse 0),
      y + ((0 : ℤ), (1 : ℤ)) ∉ paperNearStairAltA (2 * (j : ℤ) + 1)) ∧
    ∀ (O E O' E' : PartialOdometer), SurgicalWeak.PaperBaseCond (List.replicate j Digit.two) O E →
    SurgicalWeak.PaperBaseCond (List.replicate (j - 1) Digit.two) O' E' →
    StrEq E O' (vRevStringAt (vWordOf (List.replicate (j - 1) Digit.two) false).reverse 0)
      (texV2 (parentsAt (List.replicate j Digit.two)).even) (aQ2 (List.replicate j Digit.two)) ∧
    StrEq E O' (vRevStringAt (vWordOf (List.replicate (j - 1) Digit.two) false).reverse 0)
      (texV2 (parentsAt (List.replicate j Digit.two)).even + texV2 (parentsAt (List.replicate j Digit.two)).odd)
      (aQ2 (List.replicate j Digit.two) + aP2 (List.replicate j Digit.two)) ∧
    PlacedEqA E paperS.oneO 0 0 ∧
    (∀ z ∈ placedSites (vRevStringAt (vWordOf (List.replicate j Digit.two) true).reverse 0),
      z - texV2 (parentsAt (List.replicate j Digit.two)).even ∈
          placedSites (vRevStringAt (vWordOf (List.replicate (j - 1) Digit.two) false).reverse 0) ∨
        z - (texV2 (parentsAt (List.replicate j Digit.two)).even + texV2 (parentsAt (List.replicate j Digit.two)).odd) ∈
          placedSites (vRevStringAt (vWordOf (List.replicate (j - 1) Digit.two) false).reverse 0) ∨
        z ∈ paperS.oneO.dom) ∧
    E.val ((1 : ℤ), (2 : ℤ)) - O'.val ((0 : ℤ), (1 : ℤ)) = E.val ((1 : ℤ), (1 : ℤ)) - O'.val ((0 : ℤ), (0 : ℤ))

end FLatticePaper.Tiles.LSidesBaseFacts
