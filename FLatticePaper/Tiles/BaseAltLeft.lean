import FLatticePaper.Tiles.LadderVerticalRespects
import FLatticePaper.Tiles.NearStairVerticalRespects
import FLatticePaper.Tiles.BaseAltEmpty
import FLatticePaper.Tiles.BaseAltThree
import FLatticePaper.Tiles.BaseAltTwo
import FLatticePaper.Tiles.BaseVertPiece
import FLatticePaper.Tiles.SpecialCells
import FLatticePaper.Tiles.GlueChain
import FLatticePaper.Tiles.AltItem3
import FLatticePaper.Tiles.AltRotStep
import FLatticePaper.Tiles.SwapBaseInputAssembly

/-! # The left base fact `BaseAltLeftInput`

At a base word `u` the reversed vertical string of `vWordOf u false` at the origin lies in the odd alternate base tile of `u`.
At `[]`, `3^k`, `2^k` the vertical word is `pqWord 0`, `lvWord k`, `pqWord k`, and the vertical respects of the alternate base
odometers (`pq_respectsPartialV`, `lv_respectsPartialV`) place the reversed string inside `paperNearStairAltTile` (resp.
`paperLadderAltTile`). The shift from the anchor of the respect to the origin is `rev_shift_iff`. -/

namespace FLatticePaper.Tiles.BaseAltLeft

open FLatticePaper.Farey
open FLatticePaper.Tiles
open FLatticePaper.Tiles.Standard (IsBase)
open FLatticePaper.Tiles.SiteStrings (vWordOf)

/-- The sites of the reversed vertical string at the anchor of an `InsideTile` clause lie in the tile. -/
theorem inside_rev {T : Set GInt} {wv : BinaryWord} {c c' : GInt}
    (h : InsideTile T (vPartialTiles wv c c')) {x : GInt}
    (hx : x ∈ placedSites (vRevStringAt wv.reverse c)) : x ∈ T := by
  refine h x ?_
  unfold placedSites at hx ⊢
  unfold vPartialTiles
  rw [List.flatMap_append]
  exact List.mem_append_left _ hx

/-- Translating the anchor of a reversed vertical string translates its placed sites. -/
theorem rev_shift_iff (w : BinaryWord) (c s x : GInt) :
    x ∈ placedSites (vRevStringAt w (c + s)) ↔ x - s ∈ placedSites (vRevStringAt w c) := by
  rw [← FLatticePaper.Tiles.GlueChain.vRevStringAt_shift]
  exact AltItem3.mem_placedSites_map _ _ _

/-- The empty word: the vertical word is `pqWord 0`, anchored at `(0,1)`. -/
theorem case_empty (y : GInt) (hy : y ∈ placedSites (vRevStringAt (pqWord 0).reverse 0)) :
    y ∈ SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles [] := by
  obtain ⟨c, hLL, c', hIn, -, -⟩ := pq_respectsPartialV 0
  have hc : c = ((0 : ℤ), (1 : ℤ)) := AltRotStep.isLowerLeftPt_unique hLL (pq_lowerLeft 0)
  subst hc
  have e3 : (2 * ((0 : ℕ) : ℤ) + 3) = 3 := by norm_num
  rw [e3] at hIn
  have h1 : y + ((0 : ℤ), (1 : ℤ)) ∈ placedSites (vRevStringAt (pqWord 0).reverse ((0 : ℤ), (1 : ℤ))) := by
    have := (rev_shift_iff (pqWord 0).reverse 0 ((0 : ℤ), (1 : ℤ)) (y + ((0 : ℤ), (1 : ℤ)))).mpr
      (by simpa using hy)
    rwa [zero_add] at this
  exact (BaseAltEmpty.oddO_mem y).mpr (inside_rev hIn h1)

/-- The word `3^k` (`k ≥ 1`): the vertical word is `lvWord k`, anchored at `(-1,-1)`, translated by `(1,1)`. -/
theorem case_three (k : ℕ) (hk : 1 ≤ k) (y : GInt)
    (hy : y ∈ placedSites (vRevStringAt (lvWord k).reverse 0)) :
    y ∈ SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles (List.replicate k Digit.three) := by
  obtain ⟨c, hLL, c', hIn, -, -⟩ := lv_respectsPartialV k hk
  have hc : c = ((-1 : ℤ), (-1 : ℤ)) := AltRotStep.isLowerLeftPt_unique hLL (lv_lowerLeft k hk)
  subst hc
  have e : ((-1 : ℤ), (-1 : ℤ)) + ((1 : ℤ), (1 : ℤ)) = (0 : GInt) := by
    ext <;> simp
  have h1 : y ∈ placedSites (vRevStringAt (lvWord k).reverse (((-1 : ℤ), (-1 : ℤ)) + ((1 : ℤ), (1 : ℤ)))) := by
    rw [e]
    exact hy
  have h2 := (rev_shift_iff (lvWord k).reverse ((-1 : ℤ), (-1 : ℤ)) ((1 : ℤ), (1 : ℤ)) y).mp h1
  exact (BaseAltThree.oddT_mem k hk y).mpr (inside_rev hIn h2)

/-- The word `2^k` (`k ≥ 1`): the vertical word is `pqWord k`, anchored at `(0,1)`. -/
theorem case_two (k : ℕ) (hk : 1 ≤ k) (y : GInt)
    (hy : y ∈ placedSites (vRevStringAt (pqWord k).reverse 0)) :
    y ∈ SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles (List.replicate k Digit.two) := by
  obtain ⟨c, hLL, c', hIn, -, -⟩ := pq_respectsPartialV k
  have hc : c = ((0 : ℤ), (1 : ℤ)) := AltRotStep.isLowerLeftPt_unique hLL (pq_lowerLeft k)
  subst hc
  have h1 : y + ((0 : ℤ), (1 : ℤ)) ∈ placedSites (vRevStringAt (pqWord k).reverse ((0 : ℤ), (1 : ℤ))) := by
    have := (rev_shift_iff (pqWord k).reverse 0 ((0 : ℤ), (1 : ℤ)) (y + ((0 : ℤ), (1 : ℤ)))).mpr
      (by simpa using hy)
    rwa [zero_add] at this
  exact (BaseAltTwo.oddW_mem k hk y).mpr (inside_rev hIn h1)

/-- **`BaseAltLeftInput`**: at a base word the reversed vertical string of `vWordOf u false` at the origin lies in the odd
alternate base tile of `u`. -/
theorem baseAltLeftInput : ∀ u : Word, IsBase u → ∀ y ∈ placedSites (vRevStringAt (vWordOf u false).reverse 0),
    y ∈ SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles u := by
  intro u hu y hy
  rcases SwapBaseInputAssembly.base_cases hu with h | ⟨k, hk, h⟩ | ⟨k, hk, h⟩
  · subst h
    have hw : vWordOf ([] : Word) false = pqWord 0 := by decide
    rw [hw] at hy
    exact case_empty y hy
  · subst h
    have hw : vWordOf (List.replicate k Digit.three) false = lvWord k :=
      FLatticePaper.Tiles.BaseVertPiece.vWordOf_three_false k
    rw [hw] at hy
    exact case_three k hk y hy
  · subst h
    have hw : vWordOf (List.replicate k Digit.two) false = pqWord k := by
      rw [SpecialCells.vWord_two_false]
      rfl
    rw [hw] at hy
    exact case_two k hk y hy

end FLatticePaper.Tiles.BaseAltLeft
