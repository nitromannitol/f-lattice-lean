import FLatticePaper.Tiles.SharedBoundaryStacked
import FLatticePaper.Tiles.DoubledOffsets
import FLatticePaper.Tiles.SameParentFirstExit

/-! # Lemma 7.2 (d): the copies of one parent

In the standard decomposition of Definition 3, the doubled tiles are
`T^d(p₁) = T(p₁) ∪ (T(p₁) + v_{p₁,2})` in the even child and
`T^d(q₁) = T(q₁) ∪ (T(q₁) + v_{q₁,1})` in the odd child. The proof of Lemma 7.2 (d) treats the
interface of the two copies of a doubled tile by part (c): it is a stacked horizontal string for
`T^d(p₁)` and a stacked vertical string for `T^d(q₁)`. Here this is stated at every word that is not
a base word, from `DoubledOffsets`: the two copies share no cell, and every vertex of a shared edge
lies on the two strands of the stacked string. `standardTile_sharedBoundary` joins it with the pairs
of different parents of `SharedBoundaryStacked`.

The other pairs of copies of one parent, `T(p₁)^+` and `T(p₁)^-` in the odd child, and one copy of
`T^d(q₁)^+` with one copy of `T^d(q₁)^-` (and likewise in the even child), can have cells in common,
as the overlap of `T(q₁)^{-,1}` and `T(q₁)^{+,2}` drawn in `fig:standard_tile_overlaps` shows. For
them the printed statement of Lemma 7.2 (d) does not hold; `sameParent_subtiles_share_cell` gives
such a common cell of the subtiles `T^d(p₁)^+` and `T^d(p₁)^-` of the even child at every word
`3^(k+1) 1`. -/

namespace FLatticePaper.Tiles.SharedBoundaryDoubled

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SurgicalWeak

/-- The two copies of `T(p₁) = oddTile u` at `a` and `a' = a + v_{p₁,2}` share no cell, and every
vertex of a shared edge lies on the forward horizontal string of the upper copy and on the reversed
horizontal string of the lower copy, which together form a stacked horizontal zero-one string. -/
def DoubledHorizontal (u : Word) (a a' : Site) : Prop :=
  a' = a + texV2 (fracOdd u) ∧
    Disjoint (shift (cellTileOf (oddTile u)) a) (shift (cellTileOf (oddTile u)) a') ∧
    ∀ z ∈ AltItem5.sharedVerts (shift (cellTileOf (oddTile u)) a)
        (shift (cellTileOf (oddTile u)) a'),
      z - a' ∈ placedSites (hStringAt (hWordOf u false) 0) ∧
        z - a ∈ placedSites (hRevStringAt (hWordOf u false).reverse
          (lastPosOf (vRevStringAt (vWordOf u false).reverse 0)))

/-- The two copies of `T(q₁) = evenTile v` at `b` and `b' = b + v_{q₁,1}` share no cell, and every
vertex of a shared edge lies on the reversed vertical string of the right copy and on the forward
vertical string of the left copy, which together form a stacked vertical zero-one string. -/
def DoubledVertical (v : Word) (b b' : Site) : Prop :=
  b' = b + texV1Even (fracEven v) ∧
    Disjoint (shift (cellTileOf (evenTile v)) b) (shift (cellTileOf (evenTile v)) b') ∧
    ∀ z ∈ AltItem5.sharedVerts (shift (cellTileOf (evenTile v)) b)
        (shift (cellTileOf (evenTile v)) b'),
      z - b' ∈ placedSites (vRevStringAt (vWordOf v true).reverse 0) ∧
        z - b ∈ placedSites (vStringAt (vWordOf v true) (lastPosOf (hStringAt (hWordOf v true) 0)))

/-- **Lemma 7.2 (d), doubled parents.** At a word `w` that is not a base word, with registers
`u`, `v` (`T(p₁) = oddTile u`, `T(q₁) = evenTile v`): in the odd child the copies `2 i` and
`2 i + 1` of `T(q₁)` form the doubled tile `T^d(q₁)^±` and meet on a stacked vertical string; in the
even child the copies `2 i` and `2 i + 1` of `T(p₁)` form `T^d(p₁)^±` and meet on a stacked
horizontal string. -/
theorem standardTile_doubled_stacked (w : Word) (hw : ¬ IsBase w) :
    ∃ u v : Word, regsAt w = (some u, some v) ∧
      (∀ i : Fin 2, DoubledVertical v
        ((MixedPieces.qOffsetsOdd (phase w == 1) (parentsAt w).odd (parentsAt w).even).getD
          (2 * i.val) 0)
        ((MixedPieces.qOffsetsOdd (phase w == 1) (parentsAt w).odd (parentsAt w).even).getD
          (2 * i.val + 1) 0)) ∧
      (∀ i : Fin 2, DoubledHorizontal u
        ((MixedPieces.pOffsetsEven (phase w == 1) (parentsAt w).odd (parentsAt w).even).getD
          (2 * i.val) 0)
        ((MixedPieces.pOffsetsEven (phase w == 1) (parentsAt w).odd (parentsAt w).even).getD
          (2 * i.val + 1) 0)) := by
  obtain ⟨u, v, hr, hp, hq, -, -⟩ := SharedBoundaryStacked.registers w hw
  refine ⟨u, v, hr, fun i => ⟨?_, DoubledOffsets.odd_child_cells_disjoint w u v hr i,
    DoubledOffsets.odd_child_doubled w u v hr i⟩, fun i => ⟨?_,
    DoubledOffsets.even_child_cells_disjoint w u v hr i,
    DoubledOffsets.even_child_doubled w u v hr i⟩⟩
  · rw [← hq]
    exact DoubledOffsets.odd_pair w i
  · rw [← hp]
    exact DoubledOffsets.even_pair w i

/-- **Lemma 7.2 (d), every pair of different parents and every doubled pair.** At a word `w` that is
not a base word, with registers `u`, `v` (`T(p₁) = oddTile u`, `T(q₁) = evenTile v`): in both
children any copy of `T(p₁)` and any copy of `T(q₁)` share no cell and meet only on one stacked
string (`SharedBoundaryStacked.StackedInterface`), and the two copies of each doubled tile share no
cell and meet only on one stacked string. -/
theorem standardTile_sharedBoundary (w : Word) (hw : ¬ IsBase w) :
    ∃ u v : Word, regsAt w = (some u, some v) ∧
      (∀ a ∈ MixedPieces.pOffsetsOdd (phase w == 1) (parentsAt w).odd (parentsAt w).even,
        ∀ b ∈ MixedPieces.qOffsetsOdd (phase w == 1) (parentsAt w).odd (parentsAt w).even,
          SharedBoundaryStacked.StackedInterface u v a b) ∧
      (∀ a ∈ MixedPieces.pOffsetsEven (phase w == 1) (parentsAt w).odd (parentsAt w).even,
        ∀ b ∈ MixedPieces.qOffsetsEven (phase w == 1) (parentsAt w).odd (parentsAt w).even,
          SharedBoundaryStacked.StackedInterface u v a b) ∧
      (∀ i : Fin 2, DoubledVertical v
        ((MixedPieces.qOffsetsOdd (phase w == 1) (parentsAt w).odd (parentsAt w).even).getD
          (2 * i.val) 0)
        ((MixedPieces.qOffsetsOdd (phase w == 1) (parentsAt w).odd (parentsAt w).even).getD
          (2 * i.val + 1) 0)) ∧
      (∀ i : Fin 2, DoubledHorizontal u
        ((MixedPieces.pOffsetsEven (phase w == 1) (parentsAt w).odd (parentsAt w).even).getD
          (2 * i.val) 0)
        ((MixedPieces.pOffsetsEven (phase w == 1) (parentsAt w).odd (parentsAt w).even).getD
          (2 * i.val + 1) 0)) := by
  obtain ⟨u, v, hr, -, -, -, -, -, -, ho, he⟩ :=
    SharedBoundaryStacked.standardTile_sharedBoundary_stacked w hw
  obtain ⟨u', v', hr', hdo, hde⟩ := standardTile_doubled_stacked w hw
  rw [hr] at hr'
  obtain ⟨rfl, rfl⟩ : u = u' ∧ v = v' := by simpa using hr'
  exact ⟨u, v, hr, ho, he, hdo, hde⟩

private theorem exitWord_not_base (k : ℕ) : ¬ IsBase (ThreeOneHorizontal.exitWord k) := by
  have h1 : Digit.one ∈ ThreeOneHorizontal.exitWord k := by simp [ThreeOneHorizontal.exitWord]
  rintro (h | h | h)
  · simp [h] at h1
  · exact absurd (h _ h1) (by decide)
  · exact absurd (h _ h1) (by decide)

/-- **Lemma 7.2 (d) does not hold as printed for copies of one parent that are not a doubled pair.**
At the word `w = 3^(k+1) 1`, which is not a base word, the register of `T(p₁)` is `3^(k+1)`; in the
even child the copy `1` of `T(p₁)` (the second copy of the doubled subtile `T^d(p₁)^+`) and the copy
`2` (the first copy of `T^d(p₁)^-`) have a cell in common, so the two neighboring subtiles
`T^d(p₁)^+` and `T^d(p₁)^-` overlap in more than a boundary. -/
theorem sameParent_subtiles_share_cell (k : ℕ) :
    ¬ IsBase (ThreeOneHorizontal.exitWord k) ∧
      regsAt (ThreeOneHorizontal.exitWord k) =
        (some (ThreeOneHorizontal.run k), some (ThreeOneHorizontal.run k)) ∧
      ∃ c : Site,
        c ∈ shift (cellTileOf (oddTile (ThreeOneHorizontal.run k)))
          ((MixedPieces.pOffsetsEven (phase (ThreeOneHorizontal.exitWord k) == 1)
            (parentsAt (ThreeOneHorizontal.exitWord k)).odd
            (parentsAt (ThreeOneHorizontal.exitWord k)).even).getD 1 0) ∧
        c ∈ shift (cellTileOf (oddTile (ThreeOneHorizontal.run k)))
          ((MixedPieces.pOffsetsEven (phase (ThreeOneHorizontal.exitWord k) == 1)
            (parentsAt (ThreeOneHorizontal.exitWord k)).odd
            (parentsAt (ThreeOneHorizontal.exitWord k)).even).getD 2 0) :=
  ⟨exitWord_not_base k, ThreeOneHorizontal.registers_exit k, _,
    SameParentFirstExit.even_child_middle_cell k⟩

end FLatticePaper.Tiles.SharedBoundaryDoubled
