import FLatticePaper.Tiles.LSidesOddH
import FLatticePaper.Tiles.LSidesOddTriple
import FLatticePaper.Tiles.BaseAltBottomPaper
import FLatticePaper.Tiles.TripleBaseProof

/-! # The sides of the odd L-corrections with the base facts in place

The alternate and standard even odometers agree on the bottom string at every word below the current one, base words included
(the bottom string lies in the base even alternate tile, `BaseAltBottomPaper.baseAltBottomInput`), so the horizontal sides of the
elongated odd L-corrections hold with no condition on the even register of the prefix; and the vertical sides in the triple case
hold with the base fact at `3^j` (`TripleBaseProof.triple_base_input_proof`). -/

namespace FLatticePaper.Tiles.LSidesOddUncond

open FLatticePaper.Farey
open FLatticePaper.Tiles
open FLatticePaper.Tiles.Standard (IsBase)
open FLatticePaper.Tiles.SiteStrings
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.JointGlue (PiecesAgree gluedOdo)
open FLatticePaper.Tiles.JointInduction (GoodBelow regsAt_lt)
open FLatticePaper.Tiles.WeakStepPaper (paperS)
open FLatticePaper.Tiles.SurgicalWeak (regsAt)
open FLatticePaper.Tiles.LSidesOddV (wk2)

/-- **The even alternate and standard odometers agree on the bottom string**, at every word below the current one. -/
theorem alt_std_bottom_all (D : JointData) (hS : D.S = paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hAB : PaperAltBdry D) (hAnc : PaperAltAnc D) (f : Word → JSlice) (n : ℕ) (hgood : GoodBelow D f n) (u : Word)
    (hu : u.length < n) :
    ∃ d : ℤ, ∀ x ∈ placedSites (hStringAt (hWordOf u true) 0),
      x ∈ (f u).aEven.dom ∧ x ∈ (f u).tEven.dom ∧ (f u).aEven.val x = (f u).tEven.val x + d := by
  by_cases hb : IsBase u
  · exact AltStdBottom.alt_std_bottom_of D hS hA hAB hAnc f n hgood u hu
      (BaseAltBottomPaper.baseAltBottomInput u hb)
  · exact AltStdBottom.alt_std_bottom D hS hA hAB hAnc f n hgood u hu hb

/-- **The bottom side of the elongated `-` odd L-correction after trailing `2`s**, for every prefix that is not a base word. -/
theorem oddL_hor_minus (D : JointData) (hS : D.S = paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hAB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides) (f : Word → JSlice) (pre : Word)
    (hpre : ¬ IsBase pre) (h0 : trailingCount Digit.two pre = 0) (k : ℕ) (hgood : GoodBelow D f (wk2 pre k).length)
    (wo we wao wae tod tev aod aev : PartialOdometer)
    (hT : TilePart D (below f (wk2 pre k)) (wk2 pre k) wo we wao wae tod tev aod aev) (κ : ℕ → ℤ)
    (hag : PiecesAgree (LStepAssembly.oddPs D f (wk2 pre k) false true) κ) :
    ∃ c : ℤ, ∀ x ∈ placedSites (sideString (hWordOf (wk2 pre k) false) (vWordOf (wk2 pre k) false) 0 .hPlus),
      x ∈ (gluedOdo (LStepAssembly.oddPs D f (wk2 pre k) false true) κ).dom ∧ x ∈ tod.dom ∧
        (gluedOdo (LStepAssembly.oddPs D f (wk2 pre k) false true) κ).val x = tod.val x + c := by
  obtain ⟨u1, u2, hreg⟩ := WeakStepAssembly.regsAt_nonbase pre hpre
  have hl2 : u2.length < (wk2 pre k).length :=
    lt_of_lt_of_le (regsAt_lt pre u2 (Or.inr (by rw [hreg]))) (by simp [wk2])
  exact LSidesOddH.oddL_hor_minus_k D hlS f pre hpre h0 u1 u2 hreg
    (alt_std_bottom_all D hS hA hAB hAnc f _ hgood u2 hl2) k hgood wo we wao wae tod tev aod aev hT κ hag

/-- **The top side of the elongated `+` odd L-correction after trailing `2`s**, for every prefix that is not a base word. -/
theorem oddL_hor_plus (D : JointData) (hS : D.S = paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hAB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides) (f : Word → JSlice) (pre : Word)
    (hpre : ¬ IsBase pre) (h0 : trailingCount Digit.two pre = 0) (k : ℕ) (hgood : GoodBelow D f (wk2 pre k).length)
    (wo we wao wae tod tev aod aev : PartialOdometer)
    (hT : TilePart D (below f (wk2 pre k)) (wk2 pre k) wo we wao wae tod tev aod aev)
    (hTP : TileProps (wk2 pre k) tod tev aod aev) (κp κm : ℕ → ℤ)
    (hagp : PiecesAgree (LStepAssembly.oddPs D f (wk2 pre k) true true) κp)
    (hagm : PiecesAgree (LStepAssembly.oddPs D f (wk2 pre k) false true) κm) :
    ∃ c : ℤ, ∀ x ∈ placedSites (sideString (hWordOf (wk2 pre k) false) (vWordOf (wk2 pre k) false) 0 .hMinus),
      x ∈ (gluedOdo (LStepAssembly.oddPs D f (wk2 pre k) true true) κp).dom ∧ x ∈ tod.dom ∧
        (gluedOdo (LStepAssembly.oddPs D f (wk2 pre k) true true) κp).val x = tod.val x + c := by
  obtain ⟨u1, u2, hreg⟩ := WeakStepAssembly.regsAt_nonbase pre hpre
  have hl2 : u2.length < (wk2 pre k).length :=
    lt_of_lt_of_le (regsAt_lt pre u2 (Or.inr (by rw [hreg]))) (by simp [wk2])
  exact LSidesOddH.oddL_hor_plus_k D hS hA hlS f pre hpre h0 u1 u2 hreg
    (alt_std_bottom_all D hS hA hAB hAnc f _ hgood u2 hl2) k hgood wo we wao wae tod tev aod aev hT hTP κp κm hagp hagm

/-- **The vertical sides of the odd L-correction of sign `b` at `3^{j+1} 2^k`**, with the base fact at `3^{j+1}` in place. -/
theorem oddL_vert_side_triple (D : JointData) (hS : D.S = paperS) (f : Word → JSlice) (j k : ℕ) (b : Bool)
    (hgood : GoodBelow D f (wk2 (LSidesOddTriple.tP j) k).length) (wo we wao wae tod tev aod aev : PartialOdometer)
    (hT : TilePart D (below f (wk2 (LSidesOddTriple.tP j) k)) (wk2 (LSidesOddTriple.tP j) k) wo we wao wae tod tev aod aev)
    (hb0 : k = 0 → ∃ E, SurgicalWeak.PaperBaseCond (LSidesOddTriple.tP j) tod E) (elong : Bool) (κ : ℕ → ℤ)
    (hag : PiecesAgree (LStepAssembly.oddPs D f (wk2 (LSidesOddTriple.tP j) k) b elong) κ) :
    RespectsTiles (sideOrient (LSidesOddTriple.sideB b)).1 (sideOrient (LSidesOddTriple.sideB b)).2
        (sideString (hWordOf (wk2 (LSidesOddTriple.tP j) k) false) (vWordOf (wk2 (LSidesOddTriple.tP j) k) false) 0
          (LSidesOddTriple.sideB b))
        (gluedOdo (LStepAssembly.oddPs D f (wk2 (LSidesOddTriple.tP j) k) b elong) κ).val ∧
      ∃ c : ℤ, ∀ x ∈ placedSites (sideString (hWordOf (wk2 (LSidesOddTriple.tP j) k) false)
          (vWordOf (wk2 (LSidesOddTriple.tP j) k) false) 0 (LSidesOddTriple.sideB b)),
        x ∈ (gluedOdo (LStepAssembly.oddPs D f (wk2 (LSidesOddTriple.tP j) k) b elong) κ).dom ∧ x ∈ tod.dom ∧
          (gluedOdo (LStepAssembly.oddPs D f (wk2 (LSidesOddTriple.tP j) k) b elong) κ).val x = tod.val x + c :=
  LSidesOddTriple.oddL_vert_side_T D hS TripleBaseProof.triple_base_input_proof f j k b hgood wo we wao wae tod tev aod aev
    hT hb0 elong κ hag

end FLatticePaper.Tiles.LSidesOddUncond
