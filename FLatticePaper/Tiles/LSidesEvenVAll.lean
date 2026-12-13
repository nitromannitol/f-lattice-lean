import FLatticePaper.Tiles.LSidesEvenV
import FLatticePaper.Tiles.LSidesBaseFacts

/-! # The vertical sides of the elongated even L-corrections at every odd register

The alternate and standard odd odometers agree on the left string at every word below the current one, base words included,
given that the left string of a base word lies in its odd alternate tile (`LSidesBaseFacts.BaseAltLeftInput`; the alternate
shift is `0` and `W_1` is even at a base word). So the two vertical sides of `LSidesEvenV` hold at `pre 3^k` for every prefix
`pre` that is not a base word, whether or not its odd register is one. -/

namespace FLatticePaper.Tiles.LSidesEvenVAll

open FLatticePaper.Farey
open FLatticePaper.Tiles
open FLatticePaper.Tiles.Standard (IsBase)
open FLatticePaper.Tiles.SiteStrings
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.JointGlue (PiecesAgree gluedOdo)
open FLatticePaper.Tiles.JointInduction (GoodBelow regsAt_lt)
open FLatticePaper.Tiles.WeakStepPaper (paperS)
open FLatticePaper.Tiles.SurgicalWeak (regsAt)
open FLatticePaper.Tiles.LSidesEvenK (wk)

/-- **The odd alternate and standard odometers agree on the left string**, at every word below the current one, up to the affine
term of `AltStdLeft.alt_std_left`. -/
theorem alt_std_left_all (hBL : LSidesBaseFacts.BaseAltLeftInput) (D : JointData) (hS : D.S = paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hAB : PaperAltBdry D) (hAnc : PaperAltAnc D)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (n : ℕ) (hgood : GoodBelow D f n) (u : Word) (hu : u.length < n) :
    ∃ d : ℤ, ∀ y ∈ placedSites (vRevStringAt (vWordOf u false).reverse 0),
      y + SurgicalAlt.altOffsetS u ∈ (f u).aOdd.dom ∧ y ∈ (f u).tOdd.dom ∧
      (f u).aOdd.val (y + SurgicalAlt.altOffsetS u) =
        (f u).tOdd.val y + (if W1Odd u then dotS (aP2 u) y else 0) + d := by
  by_cases hb : IsBase u
  · have hW := AltStdLeft.w1Odd_base u hb
    have hS0 : SurgicalAlt.altOffsetS u = 0 := by
      simp [SurgicalAlt.altOffsetS, show (phase u == 1) = false from hW]
    refine AltStdLeft.alt_std_left_of D hS hA hAB hAnc hlS f n hgood u hu (fun y hy => ?_)
      (fun h => absurd (h.symm.trans hW) (by decide))
    rw [hS0, add_zero]
    exact hBL u hb y hy
  · exact AltStdLeft.alt_std_left D hS hA hAB hAnc hlS f n hgood u hu hb

/-- **The left side of the elongated even L-correction of sign `!W_1` after trailing `3`s**, both parts of `LSidesAgree` for the
left string, at every prefix that is not a base word. -/
theorem evenL_left_side (hBL : LSidesBaseFacts.BaseAltLeftInput) (D : JointData) (hS : D.S = paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hAB : PaperAltBdry D) (hAnc : PaperAltAnc D)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (pre : Word) (hpre : ¬ IsBase pre)
    (h0 : trailingCount Digit.three pre = 0) (k : ℕ) (hgood : GoodBelow D f (wk pre k).length)
    (wo we wao wae tod tev aod aev : PartialOdometer)
    (hT : TilePart D (below f (wk pre k)) (wk pre k) wo we wao wae tod tev aod aev) (κ : ℕ → ℤ)
    (hag : PiecesAgree (LStepAssembly.evenPs D f (wk pre k) (!W1Odd pre) true) κ) :
    RespectsTiles (sideOrient .vMinus).1 (sideOrient .vMinus).2
        (sideString (hWordOf (wk pre k) true) (vWordOf (wk pre k) true) 0 .vMinus)
        (gluedOdo (LStepAssembly.evenPs D f (wk pre k) (!W1Odd pre) true) κ).val ∧
      ∃ c : ℤ, ∀ x ∈ placedSites (sideString (hWordOf (wk pre k) true) (vWordOf (wk pre k) true) 0 .vMinus),
        x ∈ (gluedOdo (LStepAssembly.evenPs D f (wk pre k) (!W1Odd pre) true) κ).dom ∧ x ∈ tev.dom ∧
          (gluedOdo (LStepAssembly.evenPs D f (wk pre k) (!W1Odd pre) true) κ).val x = tev.val x + c := by
  obtain ⟨u1, u2, hreg⟩ := WeakStepAssembly.regsAt_nonbase pre hpre
  have hl1 : u1.length < (wk pre k).length :=
    lt_of_lt_of_le (regsAt_lt pre u1 (Or.inl (by rw [hreg]))) (by simp [wk])
  obtain ⟨c, hc⟩ := LSidesEvenV.evenL_left_k D hlS f pre hpre h0 u1 u2 hreg
    (alt_std_left_all hBL D hS hA hAB hAnc hlS f _ hgood u1 hl1) k hgood wo we wao wae tod tev aod aev hT κ hag
  obtain ⟨-, -, -, -, -, hR, -⟩ := hT
  exact ⟨LSidesEven.respectsTiles_add_const _ _ _ _ _ c hR.2.2.2.1 (fun x hx => (hc x hx).2.2), c, hc⟩

/-- **The right side of the elongated even L-correction of sign `W_1` after trailing `3`s**, both parts of `LSidesAgree` for the
right string, at every prefix that is not a base word. -/
theorem evenL_right_side (hBL : LSidesBaseFacts.BaseAltLeftInput) (D : JointData) (hS : D.S = paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hAB : PaperAltBdry D) (hAnc : PaperAltAnc D)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (pre : Word) (hpre : ¬ IsBase pre)
    (h0 : trailingCount Digit.three pre = 0) (k : ℕ) (hgood : GoodBelow D f (wk pre k).length)
    (wo we wao wae tod tev aod aev : PartialOdometer)
    (hT : TilePart D (below f (wk pre k)) (wk pre k) wo we wao wae tod tev aod aev)
    (hTP : TileProps (wk pre k) tod tev aod aev) (κp κm : ℕ → ℤ)
    (hagp : PiecesAgree (LStepAssembly.evenPs D f (wk pre k) (!W1Odd pre) true) κp)
    (hagm : PiecesAgree (LStepAssembly.evenPs D f (wk pre k) (W1Odd pre) true) κm) :
    RespectsTiles (sideOrient .vPlus).1 (sideOrient .vPlus).2
        (sideString (hWordOf (wk pre k) true) (vWordOf (wk pre k) true) 0 .vPlus)
        (gluedOdo (LStepAssembly.evenPs D f (wk pre k) (W1Odd pre) true) κm).val ∧
      ∃ c : ℤ, ∀ x ∈ placedSites (sideString (hWordOf (wk pre k) true) (vWordOf (wk pre k) true) 0 .vPlus),
        x ∈ (gluedOdo (LStepAssembly.evenPs D f (wk pre k) (W1Odd pre) true) κm).dom ∧ x ∈ tev.dom ∧
          (gluedOdo (LStepAssembly.evenPs D f (wk pre k) (W1Odd pre) true) κm).val x = tev.val x + c := by
  obtain ⟨u1, u2, hreg⟩ := WeakStepAssembly.regsAt_nonbase pre hpre
  have hl1 : u1.length < (wk pre k).length :=
    lt_of_lt_of_le (regsAt_lt pre u1 (Or.inl (by rw [hreg]))) (by simp [wk])
  obtain ⟨c, hc⟩ := LSidesEvenV.evenL_right_k D hS hA hlS f pre hpre h0 u1 u2 hreg
    (alt_std_left_all hBL D hS hA hAB hAnc hlS f _ hgood u1 hl1) k hgood wo we wao wae tod tev aod aev hT hTP
    κp κm hagp hagm
  obtain ⟨-, -, -, -, -, hR, -⟩ := hT
  exact ⟨LSidesEven.respectsTiles_add_const _ _ _ _ _ c hR.2.2.2.2 (fun x hx => (hc x hx).2.2), c, hc⟩

end FLatticePaper.Tiles.LSidesEvenVAll
