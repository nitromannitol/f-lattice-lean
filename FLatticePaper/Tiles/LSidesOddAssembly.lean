import FLatticePaper.Tiles.LSidesOddHTP
import FLatticePaper.Tiles.LSidesCorner

/-! # The sides of the odd L-corrections: the odd conjunct of `LStepAssembly.LSidesInput`

`lemma:l_correc_properties` (2) for the odd L-corrections: at `w = pre 2^k` (`pre` not ending in `2`) the glued odd L-corrected
odometer of either sign agrees with the tile odometer of the odd child, up to one constant, on the sides `paperLSides`: the
vertical side, and for an elongated correction also the horizontal side; the two sides meet at a corner of the child
(`LSidesCorner.lsides_merge`). The prefix is either not a base word (`LSidesOddV`, `LSidesOddUncond`) or `3^{j+1}`
(`LSidesOddUncond.oddL_vert_side_triple`, `LSidesOddHT`, `LSidesOddHTP`); the sides obtained by the half-turn of the child use
a gluing of the correction of the other sign, which `LStepAssembly.LPiecesAgreeInput` provides. -/

namespace FLatticePaper.Tiles.LSidesOddAssembly

open FLatticePaper.Farey
open FLatticePaper.Tiles
open FLatticePaper.Tiles.Standard (IsBase)
open FLatticePaper.Tiles.SiteStrings
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.JointGlue (PiecesAgree gluedOdo)
open FLatticePaper.Tiles.JointInduction (GoodBelow)
open FLatticePaper.Tiles.WeakStepPaper (paperS)
open FLatticePaper.Tiles.LSidesOddV (wk2 vSide vSideM)
open FLatticePaper.Tiles.LSidesOddTriple (tP sideB)

/-- A side on which the glued correction agrees with the tile odometer up to a constant, where the tile odometer respects the
tiles, is respected by the glued correction. -/
theorem side_of_const (L T : PartialOdometer) (wh wv : BinaryWord) (s : Side)
    (hR : RespectsTiles (sideOrient s).1 (sideOrient s).2 (sideString wh wv 0 s) T.val)
    (hc : ∃ c : ℤ, ∀ x ∈ placedSites (sideString wh wv 0 s), x ∈ L.dom ∧ x ∈ T.dom ∧ L.val x = T.val x + c) :
    RespectsTiles (sideOrient s).1 (sideOrient s).2 (sideString wh wv 0 s) L.val ∧
      ∃ c : ℤ, ∀ x ∈ placedSites (sideString wh wv 0 s), x ∈ L.dom ∧ x ∈ T.dom ∧ L.val x = T.val x + c := by
  obtain ⟨c, hc⟩ := hc
  exact ⟨LSidesEven.respectsTiles_add_const _ _ _ _ _ c hR (fun x hx => (hc x hx).2.2), c, hc⟩

/-- The odd child of `w` is respected by its tile odometer on each of its four sides. -/
theorem tod_sides (D : JointData) (f : Word → JSlice) (w : Word) (wo we wao wae tod tev aod aev : PartialOdometer)
    (hT : TilePart D (below f w) w wo we wao wae tod tev aod aev) (s : Side) :
    RespectsTiles (sideOrient s).1 (sideOrient s).2 (sideString (hWordOf w false) (vWordOf w false) 0 s) tod.val := by
  obtain ⟨-, -, -, -, hR, -⟩ := hT
  cases s
  · exact hR.2.1
  · exact hR.2.2.1
  · exact hR.2.2.2.2
  · exact hR.2.2.2.1

/-- The sides of the odd L-correction, as a list. -/
theorem sides_eq (w : Word) (plus elong : Bool) :
    paperLSides true (W1Odd w) plus elong =
      (if elong then [if plus then Side.hMinus else Side.hPlus] else []) ++
        [if plus then vSide w else vSideM w] := by
  cases plus <;> cases elong <;> cases h : W1Odd w <;> simp [paperLSides, vSide, vSideM, h]

/-- Two sides meeting at a corner, or one side, give `LSidesAgree` for the sides of the odd L-correction. -/
theorem lsides_of (L T : PartialOdometer) (w : Word) (plus elong : Bool) (sh sv : Side)
    (hsh : sh = if plus then Side.hMinus else Side.hPlus) (hsv : sv = .vPlus ∨ sv = .vMinus)
    (hV : RespectsTiles (sideOrient sv).1 (sideOrient sv).2 (sideString (hWordOf w false) (vWordOf w false) 0 sv) L.val ∧
      ∃ c : ℤ, ∀ x ∈ placedSites (sideString (hWordOf w false) (vWordOf w false) 0 sv),
        x ∈ L.dom ∧ x ∈ T.dom ∧ L.val x = T.val x + c)
    (hH : elong = true →
      RespectsTiles (sideOrient sh).1 (sideOrient sh).2 (sideString (hWordOf w false) (vWordOf w false) 0 sh) L.val ∧
        ∃ c : ℤ, ∀ x ∈ placedSites (sideString (hWordOf w false) (vWordOf w false) 0 sh),
          x ∈ L.dom ∧ x ∈ T.dom ∧ L.val x = T.val x + c) :
    LSidesAgree L T (hWordOf w false) (vWordOf w false) ((if elong then [sh] else []) ++ [sv]) := by
  cases elong
  · exact LSidesCorner.lsides_single L T _ _ sv hV
  · have hsh' : sh = .hPlus ∨ sh = .hMinus := by cases plus <;> simp [hsh]
    exact LSidesCorner.lsides_merge L T _ _ sh sv (LSidesCorner.corner_odd w sh sv hsh' hsv) (hH rfl) hV

/-- **The sides of the odd L-corrections** (`lemma:l_correc_properties` (2)): the odd conjunct of `LSidesInput`. -/
theorem oddLSides (D : JointData) (hS : D.S = paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hAB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides) (hagI : LStepAssembly.LPiecesAgreeInput D)
    (f : Word → JSlice) (w : Word) (wo we wao wae tod tev aod aev : PartialOdometer) (hgood : GoodBelow D f w.length)
    (hW : WeakPart D (below f w) w wo we) (hWA : WeakAltPart D (below f w) w wao wae)
    (hT : TilePart D (below f w) w wo we wao wae tod tev aod aev)
    (hTP : TileProps w tod tev aod aev) (plus elong : Bool) (κ : ℕ → ℤ) (hdef : OddLDefined w)
    (hagw : PiecesAgree (LStepAssembly.oddPs D f w plus elong) κ) :
    LSidesAgree (gluedOdo (LStepAssembly.oddPs D f w plus elong) κ) tod (hWordOf w false) (vWordOf w false)
      (D.lSides true (W1Odd w) plus elong) := by
  rw [hlS, sides_eq]
  obtain ⟨v, d, k, hd, hw⟩ := id hdef
  have hwk : w = wk2 (v ++ [d]) k := hw
  have h0 : trailingCount Digit.two (v ++ [d]) = 0 := by
    rw [JointRot.trailingCount_snoc, if_neg hd]
  subst hwk
  -- the gluing of the other sign
  obtain ⟨κo, hago⟩ := (hagI hS hA hAB f _ wao wae hgood hWA (!plus) elong).1 hdef
  by_cases hb : IsBase (v ++ [d])
  · -- `pre = 3^{j+1}`
    have h3 : ∀ x ∈ v ++ [d], x = Digit.three := by
      rcases hb with h | h | h
      · simp at h
      · exact h
      · exact absurd (h d (by simp)) hd
    obtain ⟨j, hj⟩ : ∃ j, v ++ [d] = tP j :=
      ⟨v.length, List.eq_replicate_iff.2 ⟨by simp, h3⟩⟩
    rw [hj] at hgood hW hWA hT hTP hagw hago ⊢
    have hb0 : k = 0 → ∃ E, SurgicalWeak.PaperBaseCond (tP j) tod E := by
      rintro rfl
      have hw0 : wk2 (tP j) 0 = tP j := by simp [wk2]
      have hbase : IsBase (wk2 (tP j) 0) := by rw [hw0]; exact LSidesOddTriple.isBaseT j
      obtain ⟨-, -, hWb, -⟩ := hW
      have hBC : SurgicalWeak.PaperBaseCond (tP j) wo we := by
        have := hWb hbase; rw [hS, hw0] at this; exact this
      obtain ⟨htod, -, -, -⟩ := hT.1 hbase
      exact ⟨we, by rw [htod]; exact hBC⟩
    have hW1 : W1Odd (wk2 (tP j) k) = false := by
      rw [JointRot.W1Odd_append_replicate (tP j) k Digit.two (by decide), LSidesOddTriple.W1T]
    have hsv : (if plus then vSide (wk2 (tP j) k) else vSideM (wk2 (tP j) k)) = sideB plus := by
      cases plus <;> simp [vSide, vSideM, sideB, hW1]
    rw [hsv]
    refine lsides_of _ _ _ plus elong _ _ rfl (by cases plus <;> simp [sideB])
      (LSidesOddUncond.oddL_vert_side_triple D hS f j k plus hgood wo we wao wae tod tev aod aev hT hb0 elong κ hagw)
      (fun he => ?_)
    subst he
    cases plus
    · exact side_of_const _ _ _ _ _ (tod_sides D f _ wo we wao wae tod tev aod aev hT .hPlus)
        (LSidesOddHT.oddL_hor_minus_T D hS hA hAB hAnc hlS f j k hgood wo we wao wae tod tev aod aev hT hb0 κ hagw)
    · exact LSidesOddHTP.oddL_hor_plus_T D hS hA hAB hAnc hlS f j k hgood wo we wao wae tod tev aod aev hT hTP hb0 κ κo
        hagw hago
  · -- `pre` is not a base word
    refine lsides_of _ _ _ plus elong _ _ rfl ?_ ?_ (fun he => ?_)
    · cases plus <;> cases W1Odd (wk2 (v ++ [d]) k) <;> simp [vSide, vSideM]
    · cases plus
      · exact LSidesOddV.oddL_vert_minus_side_k D hS hA f _ hb h0 k hgood wo we wao wae tod tev aod aev hT hTP elong κo
          κ hago hagw
      · exact LSidesOddV.oddL_vert_side_k D f _ hb h0 k hgood wo we wao wae tod tev aod aev hT elong κ hagw
    · subst he
      cases plus
      · exact side_of_const _ _ _ _ _ (tod_sides D f _ wo we wao wae tod tev aod aev hT .hPlus)
          (LSidesOddUncond.oddL_hor_minus D hS hA hAB hAnc hlS f _ hb h0 k hgood wo we wao wae tod tev aod aev hT κ hagw)
      · exact side_of_const _ _ _ _ _ (tod_sides D f _ wo we wao wae tod tev aod aev hT .hMinus)
          (LSidesOddUncond.oddL_hor_plus D hS hA hAB hAnc hlS f _ hb h0 k hgood wo we wao wae tod tev aod aev hT hTP κ κo
            hagw hago)

end FLatticePaper.Tiles.LSidesOddAssembly
