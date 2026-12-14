import FLatticePaper.Tiles.StandardPseudoSquareAnchored
import FLatticePaper.Tiles.BaseRespectsAnchoredFamilies
import FLatticePaper.Tiles.SpecialCells
import FLatticePaper.Tiles.BaseHpNear
import FLatticePaper.Tiles.BaseHpNearEven
import FLatticePaper.Tiles.JointFamilyPaper
import FLatticePaper.Tiles.LOppAltZeroPaper

/-! # The pseudo-square statements of the paper with the printed Definition 1

* Lemma 7.2 (b) for every reduced `0 < n/d < 1` (`standard_tile_pseudoSquare_fraction`): the
  standard tile `T(n/d)` is a `(w_h(n/d), w_v(n/d))`-pseudo-square with the offsets (i) and (ii),
  where `w_v(n/d) = F(w_h(R(n/d)))`.
* Proposition 6.1 (d) (`prop_base_cases_d`, `prop_base_cases_d_words`, `base_tiles_pseudoSquare`):
  the base tiles are pseudo-squares with the words of the table, and the base odometers respect
  them.
* Lemma 7.3 (a) and the first clause of Lemma 8.4 (`respects_of_jointFamily`,
  `tile_odometers_respect`): for the families of the paper, the tile odometers and the weak
  odometers without an L-correction respect `(w_h(n/d), w_v(n/d))` on `T(n/d)`.

In each case the relation is `RespectsPseudoSquare`, the second paragraph of Definition 1, and the
tile is a pseudo-square in the sense of `IsPseudoSquareAnchoredPt`. -/

namespace FLatticePaper.Tiles.PseudoSquarePaperResults

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.SiteStrings
open FLatticePaper.Tiles.SurgicalWeak FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.Standard (oddTile evenTile IsBase swapW stairF ladderF nstairN nladderN)
open FLatticePaper.Tiles.StandardClause (fracOdd fracEven)
open FLatticePaper.Tiles.StandardPseudoSquareAnchored

/-! ### Lemma 7.2 (b) indexed by the fraction -/

/-- The vertical word of a standard tile is the flip of the horizontal word of the rotated fraction:
`w_v(n/d) = F(w_h(R(n/d)))`, where `R` sends the odd child of `w` to the even child of `swapW w` and
conversely. -/
theorem vWordOf_eq_flipW (w : Word) (par : Bool) :
    vWordOf w par = flipW (hWordOf (swapW w) (!par)) := by
  have e : swapLetter = flipLetter := by
    funext x
    cases x <;> rfl
  cases par <;> simp [vWordOf, hWordOf, flipW, e]

/-- **Lemma 7.2 (b)** for every reduced fraction `0 < n/d < 1`. The fraction is the odd
(`par = false`) or even (`par = true`) child of a word `w`; its rotation `R(n/d)` is the other child
of `swapW w`. The standard tile `T(n/d) = tileOf w par` is a `(w_h(n/d), w_v(n/d))`-pseudo-square
with `w_h(n/d) = hWordOf w par` and `w_v(n/d) = F(w_h(R(n/d)))`, and at its lower-left point
`c(T(n/d))`: (i) the last tile `T` of `w_h(n/d)` has `c(T) - c(T(n/d)) = v_{n/d,1} - (1 + i)`; (ii)
the last tile `T'` of `rev(w_v(n/d))` has `c(T') - c(T(n/d)) = v_{n/d,2} - (2i - 1)`. -/
theorem standard_tile_pseudoSquare_fraction (f : Fraction) (hi : f.Interior) (hr : f.Reduced) :
    ∃ w : Word, ∃ par : Bool,
      (if par then fracEven w else fracOdd w) = f ∧
      (if par then fracOdd (swapW w) else fracEven (swapW w)) = f.rotate ∧
      vWordOf w par = flipW (hWordOf (swapW w) (!par)) ∧
      IsPseudoSquareAnchoredPt (↑(tileOf w par) : Set GInt) (hWordOf w par) (vWordOf w par) ∧
      ∀ c : GInt, IsLowerLeftPt (↑(tileOf w par) : Set GInt) c →
        lastPosOf (hStringAt (hWordOf w par) c) - c =
            (if par then texV1Even f else texV1Odd f) - (1, 1) ∧
          lastPosOf (vRevStringAt (vWordOf w par).reverse c) - c = texV2 f - (-1, 2) := by
  obtain ⟨⟨w, p⟩, hb, -⟩ := existsUnique_birth f hi hr
  have hrot := Birth.rotate_fraction (w, p)
  rw [hb] at hrot
  cases p
  · have hf : fracOdd w = f := hb
    refine ⟨w, false, hf, hrot.symm, vWordOf_eq_flipW w false,
      (standard_tile_pseudoSquare_odd w).1, fun c hc => ?_⟩
    have h := (standard_tile_pseudoSquare_odd w).2 c hc
    rw [hf] at h
    exact h
  · have hf : fracEven w = f := hb
    refine ⟨w, true, hf, hrot.symm, vWordOf_eq_flipW w true,
      (standard_tile_pseudoSquare_even w).1, fun c hc => ?_⟩
    have h := (standard_tile_pseudoSquare_even w).2 c hc
    rw [hf] at h
    exact h

/-! ### Proposition 6.1 (d) -/

/-- `RespectsAnchored` on a standard tile is the printed relation of Definition 1. -/
theorem respectsPseudoSquare_tileOf (w : Word) (par : Bool) (S : GInt → ℤ)
    (h : RespectsAnchored (tileOf w par) (hWordOf w par) (vWordOf w par) S) :
    RespectsPseudoSquare (↑(tileOf w par) : Set GInt) (hWordOf w par) (vWordOf w par) S :=
  respectsPseudoSquare_of_respectsAnchored (isPseudoSquareAnchoredPt_tileOf w par)
    (isLowerLeftPt_tileOf w par) h

/-- The even standard tile of `3^k` is the staircase `stairF (2k+3)` (Lemma 6.2). -/
theorem evenTile_threes (k : ℕ) :
    evenTile (List.replicate k Digit.three) = stairF (2 * (k : ℤ) + 3) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · show (Standard.childTiles [] (Standard.stateAt [])).2 = _
    rw [Standard.childTiles_nil]
    norm_num
  · show (Standard.childTiles _ _).2 = _
    rw [Standard.childTiles_three hk]

/-- The odd standard tile of `3^k`, `k ≥ 1`, is the doubled staircase `ladderF (2k+2)` (Lemma 6.7).
-/
theorem oddTile_threes {k : ℕ} (hk : 1 ≤ k) :
    oddTile (List.replicate k Digit.three) = ladderF (2 * (k : ℤ) + 2) := by
  show (Standard.childTiles _ _).1 = _
  rw [Standard.childTiles_three hk]

/-- The odd standard tile of `2^k` is the near-one staircase `nstairN (2k+3)` (Lemma 6.3). -/
theorem oddTile_twos (k : ℕ) :
    oddTile (List.replicate k Digit.two) = nstairN (2 * (k : ℤ) + 3) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · show (Standard.childTiles [] (Standard.stateAt [])).1 = _
    rw [Standard.childTiles_nil]
    norm_num
  · show (Standard.childTiles _ _).1 = _
    rw [Standard.childTiles_two hk]

/-- The even standard tile of `2^k`, `k ≥ 1`, is the near-one doubled staircase `nladderN (2k+2)`
(Lemma 6.8). -/
theorem evenTile_twos {k : ℕ} (hk : 1 ≤ k) :
    evenTile (List.replicate k Digit.two) = nladderN (2 * (k : ℤ) + 2) := by
  show (Standard.childTiles _ _).2 = _
  rw [Standard.childTiles_two hk]

/-- The words of the table of Proposition 6.1 (d): for `3^k` odd `(q p^k q p^(k+1), p^(2k+1) q)`,
for `3^k` even `(q p^(k+1), p^(2(k+1)) q)`, for `2^k` odd `(q^(2(k+1)) p, p q^(k+1))`, for `2^k`
even `(q^(2k+1) p, p q^k p q^(k+1))`. -/
theorem prop_base_cases_d_words (k : ℕ) :
    (hWordOf (List.replicate k Digit.three) false =
        [Letter.q] ++ List.replicate k Letter.p ++ [Letter.q] ++ List.replicate (k + 1) Letter.p ∧
      vWordOf (List.replicate k Digit.three) false =
        List.replicate (2 * k + 1) Letter.p ++ [Letter.q]) ∧
    (hWordOf (List.replicate k Digit.three) true = [Letter.q] ++ List.replicate (k + 1) Letter.p ∧
      vWordOf (List.replicate k Digit.three) true =
        List.replicate (2 * (k + 1)) Letter.p ++ [Letter.q]) ∧
    (hWordOf (List.replicate k Digit.two) false =
        List.replicate (2 * (k + 1)) Letter.q ++ [Letter.p] ∧
      vWordOf (List.replicate k Digit.two) false = [Letter.p] ++ List.replicate (k + 1) Letter.q) ∧
    (hWordOf (List.replicate k Digit.two) true = List.replicate (2 * k + 1) Letter.q ++ [Letter.p] ∧
      vWordOf (List.replicate k Digit.two) true =
        [Letter.p] ++ List.replicate k Letter.q ++ [Letter.p] ++ List.replicate (k + 1) Letter.q) :=
  ⟨⟨SpecialCells.hWord_three_false k, SpecialCells.vWord_three_false k⟩,
    ⟨SpecialCells.hWord_three_true k, SpecialCells.vWord_three_true k⟩,
    ⟨BaseHpNear.hWordOf_two_false k, SpecialCells.vWord_two_false k⟩,
    ⟨BaseHpNearEven.hWordOf_two_true k, SpecialCells.vWord_two_true k⟩⟩

/-- **Proposition 6.1 (d), the tiles.** The base tiles are pseudo-squares with the words of the
table: `T_{1/d}` for `d = 2k+3` (the staircase) and for `d = 2k+2`, `k ≥ 1` (the doubled staircase),
and the near-one tiles `T_{R(1/d)}` for `d = 2k+3` and for `d = 2k+2`, `k ≥ 1`, translated so that
their lower-left point is `0`. -/
theorem base_tiles_pseudoSquare (k : ℕ) :
    IsPseudoSquareAnchoredPt (↑(stairF (2 * (k : ℤ) + 3)) : Set GInt)
        ([Letter.q] ++ List.replicate (k + 1) Letter.p)
        (List.replicate (2 * (k + 1)) Letter.p ++ [Letter.q]) ∧
      (1 ≤ k → IsPseudoSquareAnchoredPt (↑(ladderF (2 * (k : ℤ) + 2)) : Set GInt)
        ([Letter.q] ++ List.replicate k Letter.p ++ [Letter.q] ++ List.replicate (k + 1) Letter.p)
        (List.replicate (2 * k + 1) Letter.p ++ [Letter.q])) ∧
      IsPseudoSquareAnchoredPt (↑(nstairN (2 * (k : ℤ) + 3)) : Set GInt)
        (List.replicate (2 * (k + 1)) Letter.q ++ [Letter.p])
        ([Letter.p] ++ List.replicate (k + 1) Letter.q) ∧
      (1 ≤ k → IsPseudoSquareAnchoredPt (↑(nladderN (2 * (k : ℤ) + 2)) : Set GInt)
        (List.replicate (2 * k + 1) Letter.q ++ [Letter.p])
        ([Letter.p] ++ List.replicate k Letter.q ++ [Letter.p] ++
          List.replicate (k + 1) Letter.q)) := by
  obtain ⟨⟨h3o, v3o⟩, ⟨h3e, v3e⟩, ⟨h2o, v2o⟩, ⟨h2e, v2e⟩⟩ := prop_base_cases_d_words k
  refine ⟨?_, fun hk => ?_, ?_, fun hk => ?_⟩
  · have h := isPseudoSquareAnchoredPt_tileOf (List.replicate k Digit.three) true
    rw [h3e, v3e] at h
    rw [← evenTile_threes k]
    exact h
  · have h := isPseudoSquareAnchoredPt_tileOf (List.replicate k Digit.three) false
    rw [h3o, v3o] at h
    rw [← oddTile_threes hk]
    exact h
  · have h := isPseudoSquareAnchoredPt_tileOf (List.replicate k Digit.two) false
    rw [h2o, v2o] at h
    rw [← oddTile_twos k]
    exact h
  · have h := isPseudoSquareAnchoredPt_tileOf (List.replicate k Digit.two) true
    rw [h2e, v2e] at h
    rw [← evenTile_twos hk]
    exact h

/-- The domains of the base odometers (`PaperBaseCond`) are the standard tiles of the base words. -/
theorem base_dom_eq (w : Word) (hw : IsBase w) (O E : PartialOdometer) (hS : PaperBaseCond w O E) :
    O.dom = oddTile w ∧ E.dom = evenTile w := by
  by_cases hw0 : w = []
  · subst hw0
    obtain ⟨hOd, -, hEd, -⟩ := hS.1 rfl
    have e1 : oddTile [] = nstairN 3 := (oddTile_twos 0).trans (by norm_num)
    have e2 : evenTile [] = stairF 3 := (evenTile_threes 0).trans (by norm_num)
    exact ⟨hOd.trans e1.symm, hEd.trans e2.symm⟩
  · rcases hw with h | h | h
    · exact absurd h hw0
    · obtain ⟨k, rfl⟩ : ∃ k, w = List.replicate k Digit.three :=
        ⟨w.length, List.eq_replicate_iff.2 ⟨rfl, h⟩⟩
      have hk1 : 1 ≤ k := by
        cases k with
        | zero => simp at hw0
        | succ m => omega
      obtain ⟨hOd, -, hEd, -⟩ := hS.2.1 k hk1 rfl
      exact ⟨hOd.trans (oddTile_threes hk1).symm, hEd.trans (evenTile_threes k).symm⟩
    · obtain ⟨k, rfl⟩ : ∃ k, w = List.replicate k Digit.two :=
        ⟨w.length, List.eq_replicate_iff.2 ⟨rfl, h⟩⟩
      have hk1 : 1 ≤ k := by
        cases k with
        | zero => simp at hw0
        | succ m => omega
      obtain ⟨hOd, -, hEd, -⟩ := hS.2.2 k hk1 rfl
      exact ⟨hOd.trans (oddTile_twos k).symm, hEd.trans (evenTile_twos hk1).symm⟩

/-- **Proposition 6.1 (d), the odometers.** For every base word `w` (`w = 3^k` or `2^k`, `k ≥ 0`),
the odometers of the two children (the values of Section 6 on the base tiles, `PaperBaseCond`)
respect `(w_h, w_v)` on their tiles in the sense of Definition 1. -/
theorem prop_base_cases_d (w : Word) (hw : IsBase w) (O E : PartialOdometer)
    (hS : PaperBaseCond w O E) :
    RespectsPseudoSquare (↑O.dom : Set GInt) (hWordOf w false) (vWordOf w false) O.val ∧
      RespectsPseudoSquare (↑E.dom : Set GInt) (hWordOf w true) (vWordOf w true) E.val := by
  obtain ⟨hO, hE⟩ := base_dom_eq w hw O E hS
  obtain ⟨rO, rE⟩ := BaseRespectsAnchoredFamilies.respectsAnchored_of_base w hw O E hS
  rw [hO] at rO ⊢
  rw [hE] at rE ⊢
  exact ⟨respectsPseudoSquare_tileOf w false O.val rO, respectsPseudoSquare_tileOf w true E.val rE⟩

/-! ### Lemma 7.3 (a) and Lemma 8.4 -/

/-- For every family of the paper (`IsJointFamily paperJointData`) and every word `w`: the tile
odometers live on the standard tiles and respect `(w_h, w_v)` (Lemma 8.4), and the weak odometers
live on the standard tiles and respect `(w_h, w_v)` when the tile has no L-correction (Lemma 7.3
(a)), in the sense of Definition 1. -/
theorem respects_of_jointFamily (f : Word → JSlice)
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (w : Word) :
    ((f w).tOdd.dom = oddTile w ∧ (f w).tEven.dom = evenTile w ∧
      RespectsPseudoSquare (↑(oddTile w) : Set GInt) (hWordOf w false) (vWordOf w false)
        (f w).tOdd.val ∧
      RespectsPseudoSquare (↑(evenTile w) : Set GInt) (hWordOf w true) (vWordOf w true)
        (f w).tEven.val) ∧
    ((f w).wOdd.dom = oddTile w ∧ (f w).wEven.dom = evenTile w ∧
      (¬ CorrectedAfterThree w →
        RespectsPseudoSquare (↑(oddTile w) : Set GInt) (hWordOf w false) (vWordOf w false)
          (f w).wOdd.val) ∧
      (¬ CorrectedAfterTwo w →
        RespectsPseudoSquare (↑(evenTile w) : Set GInt) (hWordOf w true) (vWordOf w true)
          (f w).wEven.val)) := by
  obtain ⟨⟨hW, -, hT, -⟩, -⟩ := hf w
  obtain ⟨hwo, hwe, -, -, hro, hre, -⟩ := hW
  obtain ⟨-, -, -, -, hRo, hRe, -, -, hto, hte, -, -⟩ := hT
  have hto' : (f w).tOdd.dom = oddTile w := hto
  have hte' : (f w).tEven.dom = evenTile w := hte
  have hwo' : (f w).wOdd.dom = oddTile w := hwo
  have hwe' : (f w).wEven.dom = evenTile w := hwe
  rw [hto'] at hRo
  rw [hte'] at hRe
  refine ⟨⟨hto', hte', respectsPseudoSquare_tileOf w false _ hRo,
      respectsPseudoSquare_tileOf w true _ hRe⟩,
    ⟨hwo', hwe', fun h => ?_, fun h => ?_⟩⟩
  · have r := hro h
    rw [hwo'] at r
    exact respectsPseudoSquare_tileOf w false _ r
  · have r := hre h
    rw [hwe'] at r
    exact respectsPseudoSquare_tileOf w true _ r

/-- **Lemma 8.4, first clause, and Lemma 7.3 (a)** for the family of the paper, which exists by
`joint_family_paper` with `corrected_compat_input_paper`. -/
theorem tile_odometers_respect :
    ∃ f : Word → JSlice, IsJointFamily JointFamilyPaper.paperJointData f ∧ ∀ w : Word,
      ((f w).tOdd.dom = oddTile w ∧ (f w).tEven.dom = evenTile w ∧
        RespectsPseudoSquare (↑(oddTile w) : Set GInt) (hWordOf w false) (vWordOf w false)
          (f w).tOdd.val ∧
        RespectsPseudoSquare (↑(evenTile w) : Set GInt) (hWordOf w true) (vWordOf w true)
          (f w).tEven.val) ∧
      ((f w).wOdd.dom = oddTile w ∧ (f w).wEven.dom = evenTile w ∧
        (¬ CorrectedAfterThree w →
          RespectsPseudoSquare (↑(oddTile w) : Set GInt) (hWordOf w false) (vWordOf w false)
            (f w).wOdd.val) ∧
        (¬ CorrectedAfterTwo w →
          RespectsPseudoSquare (↑(evenTile w) : Set GInt) (hWordOf w true) (vWordOf w true)
            (f w).wEven.val)) := by
  obtain ⟨f, hf⟩ :=
    JointFamilyPaper.joint_family_paper LOppAltZeroPaper.corrected_compat_input_paper
  exact ⟨f, hf, respects_of_jointFamily f hf⟩

end FLatticePaper.Tiles.PseudoSquarePaperResults
