import FLatticePaper.Tiles.SurgicalWeakOdometers

/-! # Definition 1, second paragraph: a partial odometer respects `(w_h, w_v)`

The first paragraph of Definition 1 (`def:tile_boundary_strings`) is `IsPseudoSquareAnchoredPt`:
some lower-left point `c = c(T)` of `T` anchors the four strings `T_{h,v}` as printed, the strings
lie in `T`, and they cover `∂⁻T`.

The second paragraph says that a partial odometer `o : T → ℤ` respects `(w_h, w_v)` when its
restrictions to the four strings respect the `w_h`-horizontal, `rev(w_h)`-reversed-horizontal,
`w_v`-vertical and `rev(w_v)`-reversed-vertical zero-one boundary strings. It presupposes the
decomposition of the first paragraph, so `RespectsPseudoSquare` asks for both at the same anchor
`c`. Respecting a placed string is `RespectsTiles`, as in Definition 2.

The lower-left point of a set is unique (`IsLowerLeftPt.unique`), so the anchor is `c(T)` and the
existential form agrees with the form "at `c(T)`" (`respectsPseudoSquare_iff`). For a tile with
`c(T) = 0`, `RespectsAnchored` together with the covering clause is the same as
`RespectsPseudoSquare` (`respectsPseudoSquare_iff_respectsAnchored`). -/

namespace FLatticePaper.Tiles

open FLatticePaper.Tiles.SurgicalWeak

/-- The restrictions of `S` to the four strings anchored at `c` (the order and anchors of
`anchoredStrings`) respect the forward horizontal, reversed horizontal, reversed vertical and
forward vertical zero-one strings. -/
def RespectsAnchoredStrings (wh wv : BinaryWord) (c : GInt) (S : GInt → ℤ) : Prop :=
  RespectsTiles .horizontal false (hStringAt wh c) S ∧
    RespectsTiles .horizontal true
      (hRevStringAt wh.reverse (lastPosOf (vRevStringAt wv.reverse c))) S ∧
    RespectsTiles .vertical true (vRevStringAt wv.reverse c) S ∧
    RespectsTiles .vertical false (vStringAt wv (lastPosOf (hStringAt wh c))) S

/-- Definition 1, second paragraph: the partial odometer `S` on the `(w_h, w_v)`-pseudo-square `T`
respects `(w_h, w_v)`. The anchor `c` is the lower-left point of `T`, the four strings decompose `T`
as in the first paragraph, and the restrictions of `S` to them respect the four zero-one strings. -/
def RespectsPseudoSquare (T : Set GInt) (wh wv : BinaryWord) (S : GInt → ℤ) : Prop :=
  ∃ c : GInt, IsLowerLeftPt T c ∧ InsideTile T (anchoredStrings wh wv c) ∧
    innerBoundaryPt T ⊆ placedSet (anchoredStrings wh wv c) ∧ RespectsAnchoredStrings wh wv c S

/-- The lower-left point of a set is unique. -/
theorem IsLowerLeftPt.unique {T : Set GInt} {c c' : GInt} (h : IsLowerLeftPt T c)
    (h' : IsLowerLeftPt T c') : c = c' := by
  have h1 := h.2 c' h'.1
  have h2 := h'.2 c h.1
  unfold lowerLexLe at h1 h2
  exact Prod.ext (by omega) (by omega)

/-- An odometer that respects `(w_h, w_v)` lives on a `(w_h, w_v)`-pseudo-square. -/
theorem RespectsPseudoSquare.isPseudoSquare {T : Set GInt} {wh wv : BinaryWord} {S : GInt → ℤ}
    (h : RespectsPseudoSquare T wh wv S) : IsPseudoSquareAnchoredPt T wh wv := by
  obtain ⟨c, hc, hin, hcov, -⟩ := h
  exact ⟨c, hc, hin, hcov⟩

/-- `S` respects `(w_h, w_v)` on `T` exactly when `T` is a `(w_h, w_v)`-pseudo-square and the
restrictions of `S` to the strings anchored at `c(T)` respect them. -/
theorem respectsPseudoSquare_iff {T : Set GInt} {wh wv : BinaryWord} {S : GInt → ℤ} :
    RespectsPseudoSquare T wh wv S ↔
      IsPseudoSquareAnchoredPt T wh wv ∧
        ∀ c, IsLowerLeftPt T c → RespectsAnchoredStrings wh wv c S := by
  constructor
  · intro h
    refine ⟨h.isPseudoSquare, fun c hc => ?_⟩
    obtain ⟨c', hc', -, -, hr⟩ := h
    rw [hc.unique hc']
    exact hr
  · rintro ⟨⟨c, hc, hin, hcov⟩, hr⟩
    exact ⟨c, hc, hin, hcov, hr c hc⟩

/-- For a tile with lower-left point `0`, `RespectsAnchored` (the form used by the tile odometer
families) together with the covering clause of Definition 1 is the printed relation
`RespectsPseudoSquare`. -/
theorem respectsPseudoSquare_iff_respectsAnchored (T : Finset Site) (wh wv : BinaryWord)
    (S : GInt → ℤ) (h0 : IsLowerLeftPt (↑T : Set GInt) 0) :
    RespectsPseudoSquare (↑T : Set GInt) wh wv S ↔
      RespectsAnchored T wh wv S ∧
        innerBoundaryPt (↑T : Set GInt) ⊆ placedSet (anchoredStrings wh wv 0) := by
  rw [respectsPseudoSquare_iff]
  constructor
  · rintro ⟨⟨c, hc, hin, hcov⟩, hr⟩
    have e : c = 0 := hc.unique h0
    subst e
    exact ⟨⟨hin, hr 0 hc⟩, hcov⟩
  · rintro ⟨⟨hin, hr⟩, hcov⟩
    refine ⟨⟨0, h0, hin, hcov⟩, fun c hc => ?_⟩
    rw [hc.unique h0]
    exact hr

/-- `RespectsAnchored` on a `(w_h, w_v)`-pseudo-square with lower-left point `0` gives the printed
relation. -/
theorem respectsPseudoSquare_of_respectsAnchored {T : Finset Site} {wh wv : BinaryWord}
    {S : GInt → ℤ}
    (hT : IsPseudoSquareAnchoredPt (↑T : Set GInt) wh wv) (h0 : IsLowerLeftPt (↑T : Set GInt) 0)
    (hS : RespectsAnchored T wh wv S) : RespectsPseudoSquare (↑T : Set GInt) wh wv S := by
  obtain ⟨c, hc, -, hcov⟩ := hT
  have e : c = 0 := hc.unique h0
  subst e
  exact (respectsPseudoSquare_iff_respectsAnchored T wh wv S h0).2 ⟨hS, hcov⟩

end FLatticePaper.Tiles
