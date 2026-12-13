import FLatticePaper.Tiles.GlueBlockBounds
import FLatticePaper.Tiles.ClosedPathAlt

/-! # The block exclusions at the corrected alternate children

At a corrected alternate child, the blocks of the half strings that do not come first in the kept-part order of their node
(`SurgicalAlt.copies6O` for the odd alternate child, `copies6E` for the even one) avoid the earlier copies of their registers
other than their doubled partners. Each block lies in the strip of its string in the coordinates `x`, `y`, `x + y`, `x - y`
(`GlueBlockBounds`), each copy in the box and the diagonal strip of its register (`ClosedPathExcluded`, `ClosedPathDiagonal`),
and the parents after the last digit are linear in the previous parents, which are not the initial ones at a word that is not
a base word; this separates them. -/

namespace FLatticePaper.Tiles.AltCorrectedExcl

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.SurgicalAlt (altP0Coeff altQ0Coeff)
open FLatticePaper.Tiles.SurgicalWeak (regsAt)
open FLatticePaper.Tiles.SiteStrings (hWordOf vWordOf)
open FLatticePaper.Tiles.StandardClause (fracOdd fracEven)
open FLatticePaper.Tiles.Standard (IsBase oddTile evenTile)
open FLatticePaper.Tiles.ClosedPathAlt (cofW shiftP shiftQ)

/-- **The block exclusions at the corrected odd alternate children**, in the order of `copies6O`: the half-string block of the
first copy of `ds(o)_{p_1}^-` (position `1`) avoids the second copy of `ds(o)_{p_1}^+` (position `0`), and that of `o_{q_1}^-`
(position `5`) avoids `o_{q_1}^+` (position `4`). -/
def AltCorrectedBlockExclOdd : Prop :=
  ∀ (w u1 u2 : Word), ¬ IsBase w → w.getLast? = some Digit.two → regsAt w = (some u1, some u2) →
    (phase w ≠ 1 →
      (∀ x ∈ placedSites
          (vRevStringAt (vWordOf u1 false).reverse (texV2 (fracEven u2))),
        x ∉ (↑((oddTile u1).image (· + (shiftP w + cofW w (altP0Coeff (phase w == 1) .dsP1Plus)))) : Set GInt)) ∧
      (∀ x ∈ placedSites
          (vStringAt (vWordOf u2 true)
            (texV1Even (fracEven u2) - (1, 1) +
              (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2)))),
        x ∉ (↑((evenTile u2).image (· + cofW w (altP0Coeff (phase w == 1) .q1Plus))) : Set GInt))) ∧
    (phase w = 1 →
      (∀ x ∈ placedSites
          (vStringAt (vWordOf u1 false) (texV1Odd (fracOdd u1) - (1, 1) + (texV1Even (fracEven u2) + texV2 (fracEven u2)))),
        x ∉ (↑((oddTile u1).image (· + (shiftP w + cofW w (altP0Coeff (phase w == 1) .dsP1Plus)))) : Set GInt)) ∧
      (∀ x ∈ placedSites
          (vRevStringAt (vWordOf u2 true).reverse (texV2 (fracOdd u1) + texV2 (fracOdd u1) + -texV1Even (fracEven u2))),
        x ∉ (↑((evenTile u2).image (· + cofW w (altP0Coeff (phase w == 1) .q1Plus))) : Set GInt)))

/-- **The block exclusions at the corrected even alternate children**, in the order of `copies6E`: the blocks of the second copy
of `ds(o)_{q_1}^-` (position `2`) and of `o_{p_1}^-` (position `5`) on `rev(w_h)` avoid the first copy of `ds(o)_{q_1}^+`
(position `0`) and `o_{p_1}^+` (position `4`). -/
def AltCorrectedBlockExclEven : Prop :=
  ∀ (w u1 u2 : Word), ¬ IsBase w → w.getLast? = some Digit.three → regsAt w = (some u1, some u2) →
    (phase w ≠ 1 →
      (∀ x ∈ placedSites
          (hRevStringAt (hWordOf u1 false).reverse
            (texV2 (fracOdd u1) + (1, -2) + (texV2 (fracEven u2) + texV2 (fracOdd u1) + -texV1Even (fracEven u2)))),
        x ∉ (↑((oddTile u1).image (· + cofW w (altQ0Coeff (phase w == 1) .p1Plus))) : Set GInt)) ∧
      (∀ x ∈ placedSites
          (hRevStringAt (hWordOf u2 true).reverse
            (texV2 (fracEven u2) + (1, -2) +
              (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV2 (fracOdd u1) + -texV1Even (fracEven u2)))),
        x ∉ (↑((evenTile u2).image (· + cofW w (altQ0Coeff (phase w == 1) .dsQ1Plus))) : Set GInt))) ∧
    (phase w = 1 →
      (∀ x ∈ placedSites
          (hRevStringAt (hWordOf u2 true).reverse
            (texV2 (fracEven u2) + (1, -2) + (texV2 (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2)))),
        x ∉ (↑((evenTile u2).image (· + cofW w (altQ0Coeff (phase w == 1) .dsQ1Plus))) : Set GInt)) ∧
      (∀ x ∈ placedSites
          (hRevStringAt (hWordOf u1 false).reverse
            (texV2 (fracOdd u1) + (1, -2) +
              (texV2 (fracOdd u1) + texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracEven u2)))),
        x ∉ (↑((oddTile u1).image (· + cofW w (altQ0Coeff (phase w == 1) .p1Plus))) : Set GInt)))

/-! ### The previous parents at a corrected word -/

theorem snoc_of_getLast (w : Word) (d : Digit) (h : w.getLast? = some d) : ∃ u, w = u ++ [d] := by
  induction w using List.reverseRecOn with
  | nil => simp at h
  | append_singleton u a _ =>
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.some.injEq] at h
    exact ⟨u, by rw [h]⟩

/-- The odd parent has denominator `1` only along words of `3`s. -/
theorem odd_den_one (v : Word) (h : (parentsAt v).odd.den = 1) : ∀ d ∈ v, d = Digit.three := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v d ih =>
    have hb := SiteScope.parents_bounds v
    rw [parentsAt_append_singleton] at h
    cases d with
    | one => simp only [Parents.step, Parents.current, Parents.combine] at h; omega
    | two => simp only [Parents.step, Parents.current, Parents.combine] at h; omega
    | three =>
      simp only [Parents.step, Parents.current, Parents.combine] at h
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact ih h x hx
      · simpa using hx

/-- The even parent has denominator `1` only along words of `2`s. -/
theorem even_den_one (v : Word) (h : (parentsAt v).even.den = 1) : ∀ d ∈ v, d = Digit.two := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v d ih =>
    have hb := SiteScope.parents_bounds v
    rw [parentsAt_append_singleton] at h
    cases d with
    | one => simp only [Parents.step, Parents.current, Parents.combine] at h; omega
    | two =>
      simp only [Parents.step, Parents.current, Parents.combine] at h
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact ih h x hx
      · simpa using hx
    | three => simp only [Parents.step, Parents.current, Parents.combine] at h; omega

/-- **The block exclusions at the corrected odd alternate children hold.** -/
theorem altCorrectedBlockExclOdd : AltCorrectedBlockExclOdd := by
  intro w u1 u2 hw hc hreg
  have hp : (parentsAt w).odd = fracOdd u1 := (WeakStepAssembly.regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (WeakStepAssembly.regsAt_parents w).2 u2 (by rw [hreg])
  obtain ⟨v, hv⟩ := snoc_of_getLast w Digit.two hc
  have hb := SiteScope.parents_bounds v
  have e : (parentsAt w).odd.num = (parentsAt v).odd.num + (parentsAt v).even.num ∧
      (parentsAt w).odd.den = (parentsAt v).odd.den + (parentsAt v).even.den ∧
      (parentsAt w).even.num = (parentsAt v).even.num ∧
      (parentsAt w).even.den = (parentsAt v).even.den := by
    rw [hv, parentsAt_append_singleton]; simp [Parents.step, Parents.current, Parents.combine]
  rw [hp, hq] at e
  obtain ⟨e1, e2, e3, e4⟩ := e
  have hq2 : 2 ≤ (parentsAt v).even.den := by
    by_contra hlt
    have h1 : (parentsAt v).even.den = 1 := by omega
    exact hw (hv ▸ Or.inr (Or.inr fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact even_den_one v h1 x hx
      · simpa using hx))
  refine ⟨fun hph => ?_, fun hph => ?_⟩
  · have hph' : (phase w == 1) = false := by simp [hph]
    exact ⟨fun x hx hcp => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hcp)
        have bx := ClosedPathExcluded.site_box_odd u1 y hy
        have dx := ClosedPathDiagonal.diag_odd u1 y hy
        have hb := GlueBlockBounds.left_lin _ _ (by simpa using GlueStringDecomp.vWord_odd_ne u1) _ hx
        rw [GlueStringDecomp.lp_left_odd] at hb
        simp only [cofW, shiftP, SurgicalDict.altShifts, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, hph', hp, hq,
            texV1Odd, texV2, texV1Even, Prod.fst_add, Prod.snd_add, Bool.false_eq_true, if_false] at *
        omega,
      fun x hx hcp => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hcp)
        have bx := ClosedPathExcluded.site_box_even u2 y hy
        have dx := ClosedPathDiagonal.diag_even u2 y hy
        have hb := GlueBlockBounds.right_lin _ _ (GlueStringDecomp.vWord_even_ne u2) _ hx
        rw [GlueStringDecomp.lp_right_even] at hb
        simp only [cofW, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, hph', hp, hq, texV1Odd, texV2, texV1Even,
            Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Bool.false_eq_true, if_false] at *
        omega⟩
  · have hph' : (phase w == 1) = true := by simp [hph]
    exact ⟨fun x hx hcp => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hcp)
        have bx := ClosedPathExcluded.site_box_odd u1 y hy
        have dx := ClosedPathDiagonal.diag_odd u1 y hy
        have hb := GlueBlockBounds.right_lin _ _ (GlueStringDecomp.vWord_odd_ne u1) _ hx
        rw [GlueStringDecomp.lp_right_odd] at hb
        simp only [cofW, shiftP, SurgicalDict.altShifts, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, hph', hp, hq,
            texV1Odd, texV2, texV1Even, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg,
            Prod.snd_neg, if_true] at *
        omega,
      fun x hx hcp => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hcp)
        have bx := ClosedPathExcluded.site_box_even u2 y hy
        have dx := ClosedPathDiagonal.diag_even u2 y hy
        have hb := GlueBlockBounds.left_lin _ _ (by simpa using GlueStringDecomp.vWord_even_ne u2) _ hx
        rw [GlueStringDecomp.lp_left_even] at hb
        simp only [cofW, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, hph', hp, hq, texV1Odd, texV2, texV1Even,
            Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, if_true] at *
        omega⟩

/-- **The block exclusions at the corrected even alternate children hold.** -/
theorem altCorrectedBlockExclEven : AltCorrectedBlockExclEven := by
  intro w u1 u2 hw hc hreg
  have hp : (parentsAt w).odd = fracOdd u1 := (WeakStepAssembly.regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (WeakStepAssembly.regsAt_parents w).2 u2 (by rw [hreg])
  obtain ⟨v, hv⟩ := snoc_of_getLast w Digit.three hc
  have hb := SiteScope.parents_bounds v
  have e : (parentsAt w).odd.num = (parentsAt v).odd.num ∧
      (parentsAt w).odd.den = (parentsAt v).odd.den ∧
      (parentsAt w).even.num = 2 * (parentsAt v).odd.num + (parentsAt v).even.num ∧
      (parentsAt w).even.den = 2 * (parentsAt v).odd.den + (parentsAt v).even.den := by
    rw [hv, parentsAt_append_singleton]; simp [Parents.step, Parents.current, Parents.combine]
  rw [hp, hq] at e
  obtain ⟨e1, e2, e3, e4⟩ := e
  have hp2 : 2 ≤ (parentsAt v).odd.den := by
    by_contra hlt
    have h1 : (parentsAt v).odd.den = 1 := by omega
    exact hw (hv ▸ Or.inr (Or.inl fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact odd_den_one v h1 x hx
      · simpa using hx))
  refine ⟨fun hph => ?_, fun hph => ?_⟩
  · have hph' : (phase w == 1) = false := by simp [hph]
    exact ⟨fun x hx hcp => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hcp)
        have bx := ClosedPathExcluded.site_box_odd u1 y hy
        have dx := ClosedPathDiagonal.diag_odd u1 y hy
        have hb := GlueBlockBounds.top_lin _ _ (by simpa using GlueStringDecomp.hWord_ne u1 false) _ hx
        rw [GlueStringDecomp.lp_top_odd] at hb
        simp only [cofW, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, hph', hp, hq, texV1Odd, texV2, texV1Even,
            Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, Bool.false_eq_true,
            if_false] at *
        omega,
      fun x hx hcp => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hcp)
        have bx := ClosedPathExcluded.site_box_even u2 y hy
        have dx := ClosedPathDiagonal.diag_even u2 y hy
        have hb := GlueBlockBounds.top_lin _ _ (by simpa using GlueStringDecomp.hWord_ne u2 true) _ hx
        rw [GlueStringDecomp.lp_top_even] at hb
        simp only [cofW, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, hph', hp, hq, texV1Odd, texV2, texV1Even,
            Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, Bool.false_eq_true,
            if_false] at *
        omega⟩
  · have hph' : (phase w == 1) = true := by simp [hph]
    exact ⟨fun x hx hcp => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hcp)
        have bx := ClosedPathExcluded.site_box_even u2 y hy
        have dx := ClosedPathDiagonal.diag_even u2 y hy
        have hb := GlueBlockBounds.top_lin _ _ (by simpa using GlueStringDecomp.hWord_ne u2 true) _ hx
        rw [GlueStringDecomp.lp_top_even] at hb
        simp only [cofW, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, hph', hp, hq, texV1Odd, texV2, texV1Even,
            Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, if_true] at *
        omega,
      fun x hx hcp => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hcp)
        have bx := ClosedPathExcluded.site_box_odd u1 y hy
        have dx := ClosedPathDiagonal.diag_odd u1 y hy
        have hb := GlueBlockBounds.top_lin _ _ (by simpa using GlueStringDecomp.hWord_ne u1 false) _ hx
        rw [GlueStringDecomp.lp_top_odd] at hb
        simp only [cofW, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, hph', hp, hq, texV1Odd, texV2, texV1Even,
            Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, if_true] at *
        omega⟩

end FLatticePaper.Tiles.AltCorrectedExcl
