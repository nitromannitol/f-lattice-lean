import FLatticePaper.Tiles.FixedE29Closure
import FLatticePaper.Tiles.H3Pairs
import FLatticePaper.Tiles.HorizontalStep
import FLatticePaper.Tiles.AltPieces
import FLatticePaper.Tiles.PaperAltBase

/-! # Lemma 7.2 (d) and Lemma 7.4 (5) at every word

Lemma 7.2 (d): when `T(n/d)` has a standard decomposition, the shared boundary between neighboring
subtiles of different parents is part of a stacked horizontal or vertical zero-one boundary string.
Lemma 7.4 (5): the same for the standard subtiles of different parents of an alternate tile with an
alternate decomposition.

The standard tiles are the two children of the parent pair `(p₁, q₁) = parentsAt w` of a word `w`;
they have a standard decomposition exactly when `w` is not a base word of Proposition 6.1
(`childTiles`). The parents are the standard tiles `T(p₁) = oddTile u` and `T(q₁) = evenTile v` of
the register words `u`, `v` of `w`, and the strings of a copy are the strings of that standard tile,
translated with the copy.

The conclusion for two copies, of `T(p₁)` at `a` and of `T(q₁)` at `b` (`StackedInterface`):
* no cell lies in both copies (Lemma 7.2 (d), proof, last part; `H3Pairs`);
* one fixed pair of strands contains every common point of the two copies
  (`FixedNonbase.FixedSites`): the forward horizontal string of one copy and the half-turned
  horizontal string of the other (strands `0`, `2`), or the reversed vertical string of one copy and
  the half-turned one of the other (strands `1`, `3`). Such a pair of strands is a stacked
  horizontal or vertical zero-one boundary string.

The case analysis over the words, including the words whose prefix is a base word
(`1`, `3^(k+1)1`, `3^(k+1)2`, `2^(k+1)1`, `2^(k+1)3`), is `FixedE29Closure`. -/

namespace FLatticePaper.Tiles.SharedBoundaryStacked

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteInduction SurgicalWeak CellRegisters

/-- The interface of a copy of `T(p₁) = oddTile u` at `a` and a copy of `T(q₁) = evenTile v` at `b`:
the copies share no cell, and all their common points lie on the two strands of one stacked
horizontal or vertical zero-one boundary string. -/
def StackedInterface (u v : Word) (a b : Site) : Prop :=
  (∀ s, s ∈ shiftS (cellSet (oddTile u)) a → s ∈ shiftS (cellSet (evenTile v)) b → False) ∧
    FixedNonbase.FixedSites u v a b

/-! ### The registers of a word that is not a base word -/

private theorem regsAt_fst_some :
    ∀ w : Word, (∃ y ∈ w, y = Digit.one ∨ y = Digit.two) → ∃ u, (regsAt w).1 = some u := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro h; simp at h
  | append_singleton w d ih =>
    intro h
    rw [WeakStepPaper.regsAt_snoc]
    cases d with
    | one => exact ⟨w, rfl⟩
    | two => exact ⟨w, rfl⟩
    | three =>
      obtain ⟨y, hy, hy'⟩ := h
      rcases List.mem_append.1 hy with hy | hy
      · exact ih ⟨y, hy, hy'⟩
      · rw [List.mem_singleton] at hy
        subst hy
        simp at hy'

private theorem regsAt_snd_some :
    ∀ w : Word, (∃ y ∈ w, y = Digit.one ∨ y = Digit.three) → ∃ v, (regsAt w).2 = some v := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro h; simp at h
  | append_singleton w d ih =>
    intro h
    rw [WeakStepPaper.regsAt_snoc]
    cases d with
    | one => exact ⟨w, rfl⟩
    | three => exact ⟨w, rfl⟩
    | two =>
      obtain ⟨y, hy, hy'⟩ := h
      rcases List.mem_append.1 hy with hy | hy
      · exact ih ⟨y, hy, hy'⟩
      · rw [List.mem_singleton] at hy
        subst hy
        simp at hy'

/-- A word that is not a base word has both registers, and they give the two parents and their
tiles. -/
theorem registers (w : Word) (hw : ¬ IsBase w) :
    ∃ u v : Word, regsAt w = (some u, some v) ∧
      (parentsAt w).odd = fracOdd u ∧ (parentsAt w).even = fracEven v ∧
      (stateAt w).tOdd = oddTile u ∧ (stateAt w).tEven = evenTile v := by
  obtain ⟨u, hu⟩ := regsAt_fst_some w (H3Data.nonbase_one_two hw)
  obtain ⟨v, hv⟩ := regsAt_snd_some w (H3Data.nonbase_one_three hw)
  refine ⟨u, v, Prod.ext hu hv, (WeakStepAssembly.regsAt_parents w).1 u hu,
    (WeakStepAssembly.regsAt_parents w).2 v hv, (WeakStepPaper.regsAt_tiles w).1 u hu,
    (WeakStepPaper.regsAt_tiles w).2.2.1 v hv⟩

/-! ### The standard decompositions as unions of copies -/

/-- The standard decomposition of the odd child: copies of `T(p₁)` and of `T(q₁)`. -/
theorem mem_oddTile_iff (w : Word) (hw : ¬ IsBase w) (z : Site) :
    z ∈ oddTile w ↔
      (∃ a ∈ MixedPieces.pOffsetsOdd (phase w == 1) (parentsAt w).odd (parentsAt w).even,
          z ∈ shift (stateAt w).tOdd a) ∨
        ∃ b ∈ MixedPieces.qOffsetsOdd (phase w == 1) (parentsAt w).odd (parentsAt w).even,
          z ∈ shift (stateAt w).tEven b := by
  rw [(HorizontalStep.tiles_nonbase w hw).1]
  generalize (phase w == 1) = o
  cases o <;> simp [oddChildB, MixedPieces.pOffsetsOdd, MixedPieces.qOffsetsOdd, mem_shift] <;>
    tauto

/-- The standard decomposition of the even child: copies of `T(p₁)` and of `T(q₁)`. -/
theorem mem_evenTile_iff (w : Word) (hw : ¬ IsBase w) (z : Site) :
    z ∈ evenTile w ↔
      (∃ a ∈ MixedPieces.pOffsetsEven (phase w == 1) (parentsAt w).odd (parentsAt w).even,
          z ∈ shift (stateAt w).tOdd a) ∨
        ∃ b ∈ MixedPieces.qOffsetsEven (phase w == 1) (parentsAt w).odd (parentsAt w).even,
          z ∈ shift (stateAt w).tEven b := by
  rw [(HorizontalStep.tiles_nonbase w hw).2]
  generalize (phase w == 1) = o
  cases o <;> simp [evenChildB, MixedPieces.pOffsetsEven, MixedPieces.qOffsetsEven, mem_shift] <;>
    tauto

/-! ### Lemma 7.2 (d) -/

/-- **Lemma 7.2 (d)** (`lemma:standard_tile_properties`). Let `w` be a word that is not a base word,
so that both children `T(p₀)` (`oddTile w`) and `T(q₀)` (`evenTile w`) of its parent pair
`(p₁, q₁)` have a standard decomposition. There are register words `u`, `v` with
`T(p₁) = oddTile u` and `T(q₁) = evenTile v`; each child is the union of its copies of `T(p₁)` and
`T(q₁)`; and any two of these copies with different parents share no cell and meet only on one
stacked horizontal or vertical zero-one boundary string. -/
theorem standardTile_sharedBoundary_stacked (w : Word) (hw : ¬ IsBase w) :
    ∃ u v : Word, regsAt w = (some u, some v) ∧
      (parentsAt w).odd = fracOdd u ∧ (parentsAt w).even = fracEven v ∧
      (stateAt w).tOdd = oddTile u ∧ (stateAt w).tEven = evenTile v ∧
      (∀ z, z ∈ oddTile w ↔
        (∃ a ∈ MixedPieces.pOffsetsOdd (phase w == 1) (parentsAt w).odd (parentsAt w).even,
            z ∈ shift (oddTile u) a) ∨
          ∃ b ∈ MixedPieces.qOffsetsOdd (phase w == 1) (parentsAt w).odd (parentsAt w).even,
            z ∈ shift (evenTile v) b) ∧
      (∀ z, z ∈ evenTile w ↔
        (∃ a ∈ MixedPieces.pOffsetsEven (phase w == 1) (parentsAt w).odd (parentsAt w).even,
            z ∈ shift (oddTile u) a) ∨
          ∃ b ∈ MixedPieces.qOffsetsEven (phase w == 1) (parentsAt w).odd (parentsAt w).even,
            z ∈ shift (evenTile v) b) ∧
      (∀ a ∈ MixedPieces.pOffsetsOdd (phase w == 1) (parentsAt w).odd (parentsAt w).even,
        ∀ b ∈ MixedPieces.qOffsetsOdd (phase w == 1) (parentsAt w).odd (parentsAt w).even,
          StackedInterface u v a b) ∧
      (∀ a ∈ MixedPieces.pOffsetsEven (phase w == 1) (parentsAt w).odd (parentsAt w).even,
        ∀ b ∈ MixedPieces.qOffsetsEven (phase w == 1) (parentsAt w).odd (parentsAt w).even,
          StackedInterface u v a b) := by
  obtain ⟨u, v, hr, hp, hq, h1, h2⟩ := registers w hw
  obtain ⟨fo, fe⟩ := FixedE29Closure.standard_all w
  refine ⟨u, v, hr, hp, hq, h1, h2, fun z => ?_, fun z => ?_,
    fun a ha b hb => ⟨H3Pairs.cellsDisjointOdd w hw u v h1 h2 a ha b hb,
      fo u v hr h1 h2 a ha b hb⟩,
    fun a ha b hb => ⟨H3Pairs.cellsDisjointEven w hw u v h1 h2 a ha b hb,
      fe u v hr h1 h2 a ha b hb⟩⟩
  · rw [mem_oddTile_iff w hw, h1, h2]
  · rw [mem_evenTile_iff w hw, h1, h2]

/-! ### Lemma 7.4 (5) -/

private theorem cells_translate {C D : Set Site} {a b a' b' : Site} (he : a - b = a' - b')
    (h : ∀ s, s ∈ shiftS C a' → s ∈ shiftS D b' → False) :
    ∀ s, s ∈ shiftS C a → s ∈ shiftS D b → False := by
  intro s h1 h2
  have hb' : b' = a' - (a - b) := by rw [he]; abel
  apply h (s - (a - a'))
  · rw [mem_shiftS_iff] at h1 ⊢
    convert h1 using 1
    abel
  · rw [mem_shiftS_iff] at h2 ⊢
    convert h2 using 1
    rw [hb']
    abel

private theorem mem_of_cell (T : Tile) (a s : Site) (h : s ∈ shiftS (cellSet T) a) :
    s ∈ shift T a := by
  rw [mem_shiftS_iff] at h
  rw [mem_shift]
  exact (Finset.mem_filter.1 h).1

/-- The cells of the standard subtiles of an alternate child: copies of different parents share no
cell. -/
private theorem alt_cells (w : Word) (hw : ¬ IsBase w) (u v : Word)
    (h1 : (stateAt w).tOdd = oddTile u) (h2 : (stateAt w).tEven = evenTile v) (a b : Site)
    (hd : (∀ z : Site, ¬ (z ∈ shift (stateAt w).tOdd a ∧ z ∈ shift (stateAt w).tEven b)) ∨
      ∃ a' ∈ MixedPieces.pOffsetsOdd (phase w == 1) (parentsAt w).odd (parentsAt w).even,
      ∃ b' ∈ MixedPieces.qOffsetsOdd (phase w == 1) (parentsAt w).odd (parentsAt w).even,
        a - b = a' - b') :
    ∀ s, s ∈ shiftS (cellSet (oddTile u)) a → s ∈ shiftS (cellSet (evenTile v)) b → False := by
  rcases hd with hd | ⟨a', ha', b', hb', he⟩
  · intro s hs1 hs2
    rw [h1, h2] at hd
    exact hd s ⟨mem_of_cell _ a s hs1, mem_of_cell _ b s hs2⟩
  · exact cells_translate he (H3Pairs.cellsDisjointOdd w hw u v h1 h2 a' ha' b' hb')

/-- **Lemma 7.4 (5)** (`lemma:alternate_tile_properties`). Let `w` be a word that is not a base
word, so that both alternate children `T̂(p₀)` and `T̂(q₀)` of its parent pair `(p₁, q₁)` have an
alternate decomposition. There are register words `u`, `v` with `T(p₁) = oddTile u` and
`T(q₁) = evenTile v`; each alternate child is the union of its standard subtiles (copies of `T(p₁)`
and `T(q₁)`) and of its alternate parent piece; and any two standard subtiles with different
parents share no cell and meet only on one stacked horizontal or vertical zero-one boundary
string. -/
theorem alternateTile_sharedBoundary_stacked (w : Word) (hw : ¬ IsBase w) :
    ∃ u v : Word, regsAt w = (some u, some v) ∧
      (parentsAt w).odd = fracOdd u ∧ (parentsAt w).even = fracEven v ∧
      (stateAt w).tOdd = oddTile u ∧ (stateAt w).tEven = evenTile v ∧
      (∃ x : Digit, SurgicalAlt.altTypeOf w = some x ∧
        SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w =
          AltRotStep.oddStd (phase w == 1) (stateAt w).tOdd (stateAt w).tEven (parentsAt w).odd
              (parentsAt w).even ∪
            AltRotStep.altQ1Part (phase w == 1) x
              (SurgicalAltTiles.altRegs PaperAltBase.paperAltBaseTiles w).2 (parentsAt w).odd
              (parentsAt w).even) ∧
      (∃ x : Digit, SurgicalAlt.altTypeOf w = some x ∧
        SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w =
          AltRotStep.evenStd (phase w == 1) (stateAt w).tOdd (stateAt w).tEven (parentsAt w).odd
              (parentsAt w).even ∪
            AltRotStep.altP1Part (phase w == 1) x
              (SurgicalAltTiles.altRegs PaperAltBase.paperAltBaseTiles w).1 (parentsAt w).odd
              (parentsAt w).even) ∧
      (∀ z, z ∈ AltRotStep.oddStd (phase w == 1) (stateAt w).tOdd (stateAt w).tEven
          (parentsAt w).odd (parentsAt w).even ↔
        (∃ a ∈ AltPieces.oddPOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even,
            z ∈ shift (oddTile u) a) ∨
          ∃ b ∈ AltPieces.oddQOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even,
            z ∈ shift (evenTile v) b) ∧
      (∀ z, z ∈ AltRotStep.evenStd (phase w == 1) (stateAt w).tOdd (stateAt w).tEven
          (parentsAt w).odd (parentsAt w).even ↔
        (∃ a ∈ AltPieces.evenPOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even,
            z ∈ shift (oddTile u) a) ∨
          ∃ b ∈ AltPieces.evenQOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even,
            z ∈ shift (evenTile v) b) ∧
      (∀ a ∈ AltPieces.oddPOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even,
        ∀ b ∈ AltPieces.oddQOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even,
          StackedInterface u v a b) ∧
      (∀ a ∈ AltPieces.evenPOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even,
        ∀ b ∈ AltPieces.evenQOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even,
          StackedInterface u v a b) := by
  obtain ⟨u, v, hr, hp, hq, h1, h2⟩ := registers w hw
  obtain ⟨fo, fe⟩ := FixedE29Closure.alternate_all w
  refine ⟨u, v, hr, hp, hq, h1, h2, AltPieces.altOddTile_eq _ hw, AltPieces.altEvenTile_eq _ hw,
    fun z => ?_, fun z => ?_,
    fun a ha b hb => ⟨alt_cells w hw u v h1 h2 a b (AltItem5.copies_odd hw a ha b hb),
      fo u v hr h1 h2 a ha b hb⟩,
    fun a ha b hb => ⟨alt_cells w hw u v h1 h2 a b (AltItem5.copies_even hw a ha b hb),
      fe u v hr h1 h2 a ha b hb⟩⟩
  · rw [AltPieces.mem_oddStd_iff, h1, h2]
  · rw [AltPieces.mem_evenStd_iff, h1, h2]

end FLatticePaper.Tiles.SharedBoundaryStacked
