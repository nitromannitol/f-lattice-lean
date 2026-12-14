import FLatticePaper.Tiles.SharedBoundaryStacked
import FLatticePaper.Tiles.DoubledOffsets
import FLatticePaper.Tiles.SameParentFirstExit

/-! # Lemma 7.2 (d): the copies of one parent

In the standard decomposition of Definition 3, the doubled tiles are
`T^d(p₁) = T(p₁) ∪ (T(p₁) + v_{p₁,2})` in the even child and
`T^d(q₁) = T(q₁) ∪ (T(q₁) + v_{q₁,1})` in the odd child. The proof of Lemma 7.2 (d) treats the
interface of the two copies of a doubled tile by part (c): it is a stacked horizontal string for
`T^d(p₁)` and a stacked vertical string for `T^d(q₁)`. Here this is stated at every word that is not
a base word: the two copies share no cell, and every common site lies on the two strands of the
stacked string (`WeakCorrectedLatticeV2.horizontal_overlap_in_strings`,
`WeakEvenSideFields.even_first_overlap_in_strings`, `DoubledOffsets`).
`standardTile_sharedBoundary` joins it with the pairs of different parents of
`SharedBoundaryStacked`.

The other pairs of copies of one parent, `T(p₁)^+` and `T(p₁)^-` in the odd child, and one copy of
`T^d(q₁)^+` with one copy of `T^d(q₁)^-` (and likewise in the even child), can share a whole cell,
so their shared part is not only boundary, as the overlap of `T(q₁)^{-,1}` and `T(q₁)^{+,2}` drawn
in `fig:standard_tile_overlaps` shows. `sameParent_subtiles_share_cell` gives such a common cell of
the subtiles `T^d(p₁)^+` and `T^d(p₁)^-` of the even child at every word `3^(k+1) 1`. -/

namespace FLatticePaper.Tiles.SharedBoundaryDoubled

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SurgicalWeak

/-- The two copies of `T(p₁) = oddTile u` at `a` and `a' = a + v_{p₁,2}` share no cell, and every
common site lies on the forward horizontal string of the upper copy and on the reversed horizontal
string of the lower copy, the two strands of a stacked horizontal zero-one string. -/
def DoubledHorizontal (u : Word) (a a' : Site) : Prop :=
  a' = a + texV2 (fracOdd u) ∧
    Disjoint (shift (cellTileOf (oddTile u)) a) (shift (cellTileOf (oddTile u)) a') ∧
    ∀ z, z ∈ shift (oddTile u) a → z ∈ shift (oddTile u) a' →
      z - a' ∈ placedSites (hStringAt (hWordOf u false) 0) ∧
        z - a ∈ placedSites (hRevStringAt (hWordOf u false).reverse
          (lastPosOf (vRevStringAt (vWordOf u false).reverse 0)))

/-- The two copies of `T(q₁) = evenTile v` at `b` and `b' = b + v_{q₁,1}` share no cell, and every
common site lies on the reversed vertical string of the right copy and on the forward vertical
string of the left copy, the two strands of a stacked vertical zero-one string. -/
def DoubledVertical (v : Word) (b b' : Site) : Prop :=
  b' = b + texV1Even (fracEven v) ∧
    Disjoint (shift (cellTileOf (evenTile v)) b) (shift (cellTileOf (evenTile v)) b') ∧
    ∀ z, z ∈ shift (evenTile v) b → z ∈ shift (evenTile v) b' →
      z - b' ∈ placedSites (vRevStringAt (vWordOf v true).reverse 0) ∧
        z - b ∈ placedSites (vStringAt (vWordOf v true) (lastPosOf (hStringAt (hWordOf v true) 0)))

private theorem horizontal_sites (u : Word) (a : Site) (z : Site)
    (h1 : z ∈ shift (oddTile u) a) (h2 : z ∈ shift (oddTile u) (a + texV2 (fracOdd u))) :
    z - (a + texV2 (fracOdd u)) ∈ placedSites (hStringAt (hWordOf u false) 0) ∧
      z - a ∈ placedSites (hRevStringAt (hWordOf u false).reverse
        (lastPosOf (vRevStringAt (vWordOf u false).reverse 0))) := by
  rw [mem_shift] at h1 h2
  have e : z - (a + texV2 (fracOdd u)) + texV2 (fracOdd u) = z - a := by abel
  have h := WeakCorrectedLatticeV2.horizontal_overlap_in_strings u _ h2 (by rw [e]; exact h1)
  rw [e] at h
  exact h

private theorem vertical_sites (v : Word) (b : Site) (z : Site)
    (h1 : z ∈ shift (evenTile v) b) (h2 : z ∈ shift (evenTile v) (b + texV1Even (fracEven v))) :
    z - (b + texV1Even (fracEven v)) ∈ placedSites (vRevStringAt (vWordOf v true).reverse 0) ∧
      z - b ∈ placedSites
        (vStringAt (vWordOf v true) (lastPosOf (hStringAt (hWordOf v true) 0))) := by
  rw [mem_shift] at h1 h2
  have e : z - (b + texV1Even (fracEven v)) + texV1Even (fracEven v) = z - b := by abel
  have h := WeakEvenSideFields.even_first_overlap_in_strings v _ h2 (by rw [e]; exact h1)
  rw [e] at h
  exact h

private theorem doubledHorizontal_of (u : Word) (a a' : Site) (e : a' = a + texV2 (fracOdd u)) :
    DoubledHorizontal u a a' := by
  subst e
  exact ⟨rfl, DoubledContact.odd_parent_cells_disjoint u a, horizontal_sites u a⟩

private theorem doubledVertical_of (v : Word) (b b' : Site) (e : b' = b + texV1Even (fracEven v)) :
    DoubledVertical v b b' := by
  subst e
  exact ⟨rfl, DoubledContact.even_parent_cells_disjoint v b, vertical_sites v b⟩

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
  refine ⟨u, v, hr, fun i => doubledVertical_of v _ _ ?_, fun i => doubledHorizontal_of u _ _ ?_⟩
  · rw [← hq]
    exact DoubledOffsets.odd_pair w i
  · rw [← hp]
    exact DoubledOffsets.even_pair w i

/-- **Lemma 7.2 (d), every pair of different parents and every doubled pair.** At a word `w` that is
not a base word, with registers `u`, `v` (`T(p₁) = oddTile u`, `T(q₁) = evenTile v`): in both
children any copy of `T(p₁)` and any copy of `T(q₁)` share no cell and meet only on one stacked
string (`SharedBoundaryStacked.StackedInterface`), and the two copies of each doubled tile share no
cell and their common sites lie on the two strands of a stacked string. -/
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

/-- **Lemma 7.2 (d), two copies of one parent that are not a doubled pair.** At the word
`w = 3^(k+1) 1`, which is not a base word, both registers are `3^(k+1)`, so
`T(p₁) = oddTile (3^(k+1))` and `T(q₁) = evenTile (3^(k+1))`. The even child `evenTile w` is the
union of the four copies of `T(p₁)` at `pOffsetsEven` and the two copies of `T(q₁)` at
`qOffsetsEven`; the copies `0, 1` of `T(p₁)` form the doubled subtile `T^d(p₁)^+` and the copies
`2, 3` form `T^d(p₁)^-`. The copy `1` and the copy `2` share a whole cell, so the shared part of
the two subtiles `T^d(p₁)^+` and `T^d(p₁)^-` is not only boundary. -/
theorem sameParent_subtiles_share_cell (k : ℕ) :
    let w := ThreeOneHorizontal.exitWord k
    let r := ThreeOneHorizontal.run k
    let P := MixedPieces.pOffsetsEven (phase w == 1) (parentsAt w).odd (parentsAt w).even
    let Q := MixedPieces.qOffsetsEven (phase w == 1) (parentsAt w).odd (parentsAt w).even
    ¬ IsBase w ∧ regsAt w = (some r, some r) ∧
      (stateAt w).tOdd = oddTile r ∧ (stateAt w).tEven = evenTile r ∧
      (∀ z, z ∈ evenTile w ↔
        (∃ a ∈ P, z ∈ shift (oddTile r) a) ∨ ∃ b ∈ Q, z ∈ shift (evenTile r) b) ∧
      P.length = 4 ∧ P.getD 1 0 = P.getD 0 0 + texV2 (parentsAt w).odd ∧
      P.getD 3 0 = P.getD 2 0 + texV2 (parentsAt w).odd ∧
      ∃ c : Site, c ∈ shift (cellTileOf (oddTile r)) (P.getD 1 0) ∧
        c ∈ shift (cellTileOf (oddTile r)) (P.getD 2 0) := by
  intro w r P Q
  have hw := exitWord_not_base k
  have hr := ThreeOneHorizontal.registers_exit k
  have h1 := (WeakStepPaper.regsAt_tiles w).1 r (by rw [hr])
  have h2 := (WeakStepPaper.regsAt_tiles w).2.2.1 r (by rw [hr])
  refine ⟨hw, hr, h1, h2, fun z => ?_, ClosedPathCycle.evenP_length w,
    DoubledOffsets.even_pair w 0, DoubledOffsets.even_pair w 1, _,
    SameParentFirstExit.even_child_middle_cell k⟩
  rw [SharedBoundaryStacked.mem_evenTile_iff w hw, h1, h2]

end FLatticePaper.Tiles.SharedBoundaryDoubled
