import FLatticePaper.Section9.IdentDefs

/-! # Identification with the tile odometers: the statements (Sections 9.6 to 9.8)

The cards of the identification, as `Prop` statements over the notions of `IdentDefs`.

* `BaseReadingsStatement` (Lemma 9.7): at the base words `3^k` the base part
  determines the tile odometer up to one constant off the omissions, also with a corner
  increase; the physical inverse is the tile odometer up to a constant on the whole tile; and
  the extra rectangle of `H` with the upper right increase.
* `LeafStatement`: the tile odometer of a nonbase physical word respects its leaves,
  and each leaf copies the tile odometer of its source, a shorter physical word.
* `PlacementStatement` (Section 9.7): each leaf with a source is the placed part
  of the physical grid of its source, carried into the part of the child, where it agrees with
  the physical grid of the child.
* `LetterStatement` (the proof of Proposition 9.2): the part of the child determines the readings
  of the initial letters.
* `TransportStatement` (Lemma 9.5): determination passes to placed grids.
* `LeafReadingsStatement`: by induction, the part of the child determines the
  readings of each leaf up to a constant.
* `CoverStatement`, `MeetStatement` (the proof of Proposition 9.2): the sites of the leaves cover
  the tile and are connected by common sites.
* `IdentificationStatement` (Proposition 9.2, the proof of Lemma 9.8).
* `WordTargetPhysical` (Theorem 9.10): the per-word target at the physical nonbase
  words, whence `OdometersTheorem` by `odometersTheorem_of_physical`. -/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.StandardClause

/-! ### Identification -/

/-- The physical inverse of the tile type `t` at `w` agrees with the tile odometer of `t` at `w`
up to a constant on the tile. -/
def IdentAt (f : Word → JSlice) (w : Word) (t : TileType) : Prop :=
  ∃ c : ℤ, ∀ x ∈ t.tile w, invField (physGrid w t) x = (t.odometer f w).val x + c

/-- The part of the tile type `t` at `w` determines the tile odometer up to one constant on the
whole tile. -/
def DetAt (f : Word → JSlice) (w : Word) (t : TileType) : Prop :=
  ∃ c : ℤ, Determines (physPart w t) (physGrid w t) (t.tile w)
    (fun x => (t.odometer f w).val x + c)

/-- The identification at the physical words shorter than `n`. -/
def IdentBelow (f : Word → JSlice) (n : ℕ) : Prop :=
  ∀ u : Word, Physical u → u.length < n → ∀ t : TileType,
    IdentAt f u t ∧ (¬ Standard.IsBase u → DetAt f u t)

/-- **Proposition 9.2** (the proof of Lemma 9.8): at every physical word the physical
inverse agrees up to a constant with each tile odometer of a paper joint family, and at the
nonbase words the part of the tile determines its readings on the entire tile. -/
def IdentificationStatement : Prop :=
  ∀ f : Word → JSlice, IsJointFamily JointFamilyPaper.paperJointData f →
    ∀ w : Word, Physical w → ∀ t : TileType,
      IdentAt f w t ∧ (¬ Standard.IsBase w → DetAt f w t)

/-! ### Base readings -/

/-- Lemma 9.7 at a base word `u`: one constant such that the base part, also with a
unit increase at a corner (`PartVariant`), determines the tile odometer plus that constant off
the omitted sites. -/
def BaseDetAt (f : Word → JSlice) (u : Word) (t : TileType) : Prop :=
  ∃ c : ℤ, ∀ V : ℤ → ℤ → ℤ, PartVariant u t V →
    Determines (physPart u t) V (t.tile u \ baseOmit u t) (fun x => (t.odometer f u).val x + c)

/-- The extra rectangle of `H` (Lemma 9.7): with the upper right increase the base part of
`H` at `u` determines `F = y`, that is `f = y - C(y+1, 2)`, on `[d, d+2] × [0, 2]`, `d` the
denominator of the even child. -/
def BaseExtraH (u : Word) : Prop :=
  Determines (physPart u .H) (bump (1, 1) (physGrid u .H))
    {z | (fracEven u).den ≤ z.1 ∧ z.1 ≤ (fracEven u).den + 2 ∧ 0 ≤ z.2 ∧ z.2 ≤ 2}
    (fun z => z.2 - z.2 * (z.2 + 1) / 2)

/-- **Lemma 9.7** and the base case of the identification (Lemma 9.7,
966–975): at every base word `3^k` and tile type, the determination off the omissions, the
agreement of the physical inverse with the tile odometer on the whole tile, and the extra
rectangle of `H`. -/
def BaseReadingsStatement : Prop :=
  ∀ f : Word → JSlice, IsJointFamily JointFamilyPaper.paperJointData f → ∀ (k : ℕ) (t : TileType),
    BaseDetAt f (List.replicate k Digit.three) t ∧ IdentAt f (List.replicate k Digit.three) t ∧
      BaseExtraH (List.replicate k Digit.three)

/-! ### The leaves -/

/-- The tile odometer of a nonbase physical word lives on its tile, respects its leaves, and
each leaf with a source copies the tile odometer of a shorter physical word. -/
def LeafStatement : Prop :=
  ∀ f : Word → JSlice, IsJointFamily JointFamilyPaper.paperJointData f →
    ∀ w : Word, Physical w → ¬ Standard.IsBase w → ∀ t : TileType,
      ((t.odometer f w).dom : Set Site) = t.tile w ∧
        RespectsPieces (t.odometer f w) ((leaves f w t).map Leaf.piece) ∧
          ∀ l ∈ leaves f w t, ∀ (u : Word) (t' : TileType), l.src = some (u, t') →
            l.piece.odo = t'.odometer f u ∧ Physical u ∧ u.length < w.length

/-! ### Placements -/

/-- The placement `P` carries the source `(u, t')` to the leaf at offset `off` with affine
factor `aff`: a translation by `off` with gradient `aff`; or a reversal through
`off + physCentre u t'` whose gradient, composed with the half-turn of the source (gradient
`-physSlope u t'`), is `aff`. -/
def Placement.Matches (P : Placement) (u : Word) (t' : TileType) (off aff : Site) : Prop :=
  if P.rev then P.vec = off + physCentre u t' ∧ P.slope = -aff - physSlope u t'
  else P.vec = off ∧ P.slope = aff

/-- The leaf `(off, aff)` of the tile `(w, t)` with source `(u, t')` is a placed grid part inside
the part of `(w, t)`: some placement `P` (with even `α`) of a variant `V` of the source grid
carries the part of `(u, t')` into the part of `(w, t)`, agrees there with the physical grid of
`(w, t)`, and matches the offset and the affine factor (Lemma 9.8, Lemma 9.8). -/
def GridPlaced (w : Word) (t : TileType) (u : Word) (t' : TileType) (off aff : Site) : Prop :=
  ∃ (P : Placement) (V : ℤ → ℤ → ℤ), Even P.α ∧ PartVariant u t' V ∧
    (∀ c ∈ physPart u t', P.cell c ∈ physPart w t ∧
      physGrid w t (P.cell c).1 (P.cell c).2 = P.grid V (P.cell c).1 (P.cell c).2) ∧
    P.Matches u t' off aff

/-- The placements for the tile types satisfying `ts` and the sources of types satisfying
`ss`. -/
def PlacementPart (ts ss : TileType → Prop) : Prop :=
  ∀ f : Word → JSlice, IsJointFamily JointFamilyPaper.paperJointData f →
    ∀ w : Word, Physical w → ¬ Standard.IsBase w → ∀ t : TileType, ts t →
      ∀ l ∈ leaves f w t, ∀ (u : Word) (t' : TileType), l.src = some (u, t') → ss t' →
        GridPlaced w t u t' l.piece.off l.piece.aff

/-- The tile types read in chart one (`P`, `H`); `Q`, `J` are read in chart two at `swapW w`. -/
def ChartOneType (t : TileType) : Prop := t = .P ∨ t = .H

/-- The standard tile types. -/
def StdType (t : TileType) : Prop := t = .P ∨ t = .Q

/-- **Lemma 9.8**: every leaf with a source is a placed grid part inside the part of its
tile. -/
def PlacementStatement : Prop := PlacementPart (fun _ => True) (fun _ => True)

/-! ### Letters, transport and the readings of the leaves -/

/-- The part of `(w, t)` determines the readings of the leaf `l` on its sites up to a
constant. -/
def LeafDetermined (w : Word) (t : TileType) (l : Leaf) : Prop :=
  ∃ c : ℤ, Determines (physPart w t) (physGrid w t) l.sites
    (fun x => l.piece.odo.val (x - l.piece.off) + dotS l.piece.aff x + c)

/-- The end letters (the proof of Proposition 9.2): the part of the child determines the readings of every
leaf without a source. -/
def LetterStatement : Prop :=
  ∀ f : Word → JSlice, IsJointFamily JointFamilyPaper.paperJointData f →
    ∀ w : Word, Physical w → ¬ Standard.IsBase w → ∀ t : TileType,
      ∀ l ∈ leaves f w t, l.src = none → LeafDetermined w t l

/-- Determination passes to placed grids (Lemma 9.5): if `V` on `R` determines `g` on `S`,
then every ambient grid that agrees with the placed `V` on the placed cells reads, at the placed
site of `z ∈ S`, `g z` plus the gradient and the constant of the placement. -/
def TransportStatement : Prop :=
  ∀ (P : Placement) (R : Set (ℤ × ℤ)) (V : ℤ → ℤ → ℤ) (S : Set Site) (g : Site → ℤ),
    Even P.α → Determines R V S g → ∀ U : ℤ → ℤ → ℤ, Ambient U →
      (∀ c ∈ R, U (P.cell c).1 (P.cell c).2 = P.grid V (P.cell c).1 (P.cell c).2) →
        ∀ z ∈ S, invField U (P.site z) = g z + dotS P.slope z + P.const

/-- The readings of the leaves with a source (the proof of Proposition 9.2), given the identification at the
shorter physical words: the part of the child determines each leaf up to a constant. -/
def LeafReadingsStatement : Prop :=
  ∀ f : Word → JSlice, IsJointFamily JointFamilyPaper.paperJointData f →
    ∀ w : Word, Physical w → ¬ Standard.IsBase w → IdentBelow f w.length → ∀ t : TileType,
      ∀ l ∈ leaves f w t, l.src ≠ none → LeafDetermined w t l

/-! ### Coverage and constants -/

/-- The sites of the leaves cover the tile (omissions and exceptional points are supplied by
other leaves, the proof of Proposition 9.2). -/
def CoverStatement : Prop :=
  ∀ f : Word → JSlice, IsJointFamily JointFamilyPaper.paperJointData f →
    ∀ w : Word, Physical w → ¬ Standard.IsBase w → ∀ t : TileType,
      ∀ x ∈ t.tile w, ∃ l ∈ leaves f w t, x ∈ l.sites

/-- Two leaves of `(w, t)` meet: they share a site. -/
def LeavesMeet (f : Word → JSlice) (w : Word) (t : TileType) (l l' : Leaf) : Prop :=
  l ∈ leaves f w t ∧ l' ∈ leaves f w t ∧ (l.sites ∩ l'.sites).Nonempty

/-- Any two leaves are joined by a chain of leaves meeting at common sites, so one constant
serves all of them (the proof of Proposition 9.2). -/
def MeetStatement : Prop :=
  ∀ f : Word → JSlice, IsJointFamily JointFamilyPaper.paperJointData f →
    ∀ w : Word, Physical w → ¬ Standard.IsBase w → ∀ t : TileType,
      ∀ l ∈ leaves f w t, ∀ l' ∈ leaves f w t, Relation.ReflTransGen (LeavesMeet f w t) l l'

/-! ### The final assembly -/

/-- **The per-word target at the physical nonbase words** (proof of the theorem,
Theorem 9.10), the hypothesis of `odometersTheorem_of_physical`. -/
def WordTargetPhysical : Prop :=
  ∀ f : Word → JSlice, IsJointFamily JointFamilyPaper.paperJointData f →
    ∀ w : Word, Physical w → ¬ Standard.IsBase w → WordTarget f w

end FLatticePaper.Section9.Ident
