import FLatticePaper.Tiles.LSidesEvenTopD
import FLatticePaper.Tiles.LSidesEvenVAll
import FLatticePaper.Tiles.LSidesCorner
import FLatticePaper.Tiles.DoubleBottomBase

/-! # The sides of the even L-corrections (the even part of `LSidesInput`)

For `w = pre 3^k` with `pre` not ending in `3`, the glued even L-corrected odometer agrees with the tile odometer of the even
child, up to one constant, on the sides `paperLSides false` (`lemma:l_correc_properties` (2)): the bottom string for `+` and the
top string for `-` (`LSidesEvenK`, `LSidesEvenTopD`), and for the elongated corrections also the left or right string
(`LSidesEvenVAll` when `pre` is not a base word). The two sides of an elongated correction share a corner site
(`LSidesCorner.corner_even`), so the two constants agree. The vertical sides in the double case `pre = 2^{j+1}` are the named
input `EvenLVertDoubleInput`. -/

namespace FLatticePaper.Tiles.LSidesEvenAssembly

open FLatticePaper.Farey
open FLatticePaper.Tiles
open FLatticePaper.Tiles.Standard (IsBase)
open FLatticePaper.Tiles.SiteStrings
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.JointGlue (PiecesAgree gluedOdo)
open FLatticePaper.Tiles.JointInduction (GoodBelow)
open FLatticePaper.Tiles.WeakStepPaper (paperS)
open FLatticePaper.Tiles.LSidesEvenK (wk)
open FLatticePaper.Tiles.LStepAssembly (evenPs LPiecesAgreeInput)

/-- One side of the even child for an L-corrected odometer `L`: `L` respects the side string, and agrees with `T` there up to
one constant. -/
abbrev SideOK (L T : PartialOdometer) (w : Word) (s : Side) : Prop :=
  RespectsTiles (sideOrient s).1 (sideOrient s).2 (sideString (hWordOf w true) (vWordOf w true) 0 s) L.val ∧
    ∃ c : ℤ, ∀ x ∈ placedSites (sideString (hWordOf w true) (vWordOf w true) 0 s),
      x ∈ L.dom ∧ x ∈ T.dom ∧ L.val x = T.val x + c

/-- **The vertical sides of the elongated even L-corrections in the double case** `w = 2^{j+1} 3^k` (`W_1` even): the left string
for `+` and the right string for `-`. -/
def EvenLVertDoubleInput (D : JointData) : Prop :=
  D.S = paperS → D.altBase = SurgicalAlt.PaperAltBaseCond → PaperAltBdry D → PaperAltAnc D → D.lSides = paperLSides →
    ∀ (f : Word → JSlice) (j k : ℕ), GoodBelow D f (wk (List.replicate (j + 1) Digit.two) k).length →
    ∀ (wo we wao wae tod tev aod aev : PartialOdometer),
      WeakPart D (below f (wk (List.replicate (j + 1) Digit.two) k)) (wk (List.replicate (j + 1) Digit.two) k) wo we →
      TilePart D (below f (wk (List.replicate (j + 1) Digit.two) k)) (wk (List.replicate (j + 1) Digit.two) k) wo we wao
        wae tod tev aod aev →
      TileProps (wk (List.replicate (j + 1) Digit.two) k) tod tev aod aev →
      ∀ κp κm : ℕ → ℤ, PiecesAgree (evenPs D f (wk (List.replicate (j + 1) Digit.two) k) true true) κp →
        PiecesAgree (evenPs D f (wk (List.replicate (j + 1) Digit.two) k) false true) κm →
        SideOK (gluedOdo (evenPs D f (wk (List.replicate (j + 1) Digit.two) k) true true) κp) tev
            (wk (List.replicate (j + 1) Digit.two) k) .vMinus ∧
          SideOK (gluedOdo (evenPs D f (wk (List.replicate (j + 1) Digit.two) k) false true) κm) tev
            (wk (List.replicate (j + 1) Digit.two) k) .vPlus

/-- A prefix that is a base word and does not end in `3` is `2^{j+1}`. -/
theorem twos_of_base (v : Word) (s : Digit) (hs : s ≠ Digit.three) (hb : IsBase (v ++ [s])) :
    ∃ j, v ++ [s] = List.replicate (j + 1) Digit.two := by
  rcases hb with h | h | h
  · simp at h
  · exact absurd (h s (by simp)) hs
  · exact ⟨v.length, List.eq_replicate_iff.2 ⟨by simp, h⟩⟩

/-! ### The four sides -/

theorem bot_side (D : JointData) (hS : D.S = paperS) (f : Word → JSlice) (pre : Word)
    (h0 : trailingCount Digit.three pre = 0) (hb2 : IsBase pre → ∃ j, pre = List.replicate (j + 1) Digit.two) (k : ℕ)
    (hgood : GoodBelow D f (wk pre k).length) (wo we wao wae tod tev aod aev : PartialOdometer)
    (hW : WeakPart D (below f (wk pre k)) (wk pre k) wo we)
    (hT : TilePart D (below f (wk pre k)) (wk pre k) wo we wao wae tod tev aod aev) (elong : Bool) (κ : ℕ → ℤ)
    (hag : PiecesAgree (evenPs D f (wk pre k) true elong) κ) :
    SideOK (gluedOdo (evenPs D f (wk pre k) true elong) κ) tev (wk pre k) .hPlus := by
  by_cases hb : IsBase pre
  · obtain ⟨j, rfl⟩ := hb2 hb
    obtain ⟨c, hc⟩ := LSidesEvenK.evenL_bottom_double D hS DoubleBottomBase.double_bottom_base f j k _ _ rfl rfl hgood
      wo we wao wae tod tev aod aev hW hT elong κ hag
    obtain ⟨-, -, -, -, -, hR, -⟩ := hT
    exact ⟨LSidesEven.respectsTiles_add_const _ _ _ _ _ c hR.2.1 (fun x hx => (hc x hx).2.2), c, hc⟩
  · exact LSidesEvenK.evenL_bottom_side_k D hS f pre hb h0 k hgood wo we wao wae tod tev aod aev hT elong κ hag

theorem top_side (D : JointData) (hS : D.S = paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice)
    (pre : Word) (h0 : trailingCount Digit.three pre = 0)
    (hb2 : IsBase pre → ∃ j, pre = List.replicate (j + 1) Digit.two) (k : ℕ) (hgood : GoodBelow D f (wk pre k).length)
    (wo we wao wae tod tev aod aev : PartialOdometer) (hW : WeakPart D (below f (wk pre k)) (wk pre k) wo we)
    (hT : TilePart D (below f (wk pre k)) (wk pre k) wo we wao wae tod tev aod aev)
    (hTP : TileProps (wk pre k) tod tev aod aev) (elong : Bool) (κp κ : ℕ → ℤ)
    (hagp : PiecesAgree (evenPs D f (wk pre k) true elong) κp) (hag : PiecesAgree (evenPs D f (wk pre k) false elong) κ) :
    SideOK (gluedOdo (evenPs D f (wk pre k) false elong) κ) tev (wk pre k) .hMinus := by
  by_cases hb : IsBase pre
  · obtain ⟨j, rfl⟩ := hb2 hb
    exact LSidesEvenTopD.evenL_top_side_double D hS f j k _ _ rfl rfl hgood wo we wao wae tod tev aod aev hW hT elong κ hag
  · exact LSidesEvenK.evenL_top_side_k D hS hA f pre hb h0 k hgood wo we wao wae tod tev aod aev hT hTP elong κp κ hagp hag

theorem left_side (D : JointData) (hS : D.S = paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hAB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides) (hBL : LSidesBaseFacts.BaseAltLeftInput)
    (hVD : EvenLVertDoubleInput D) (f : Word → JSlice) (pre : Word) (h0 : trailingCount Digit.three pre = 0)
    (hb2 : IsBase pre → ∃ j, pre = List.replicate (j + 1) Digit.two) (k : ℕ) (hgood : GoodBelow D f (wk pre k).length)
    (wo we wao wae tod tev aod aev : PartialOdometer) (hW : WeakPart D (below f (wk pre k)) (wk pre k) wo we)
    (hT : TilePart D (below f (wk pre k)) (wk pre k) wo we wao wae tod tev aod aev)
    (hTP : TileProps (wk pre k) tod tev aod aev) (κ κm : ℕ → ℤ)
    (hag : PiecesAgree (evenPs D f (wk pre k) (!W1Odd pre) true) κ)
    (hagm : PiecesAgree (evenPs D f (wk pre k) (W1Odd pre) true) κm) :
    SideOK (gluedOdo (evenPs D f (wk pre k) (!W1Odd pre) true) κ) tev (wk pre k) .vMinus := by
  by_cases hb : IsBase pre
  · obtain ⟨j, rfl⟩ := hb2 hb
    have hW1 : W1Odd (List.replicate (j + 1) Digit.two) = false := (LSidesEvenK.twos_facts j).2.1
    rw [hW1] at hag hagm ⊢
    exact (hVD hS hA hAB hAnc hlS f j k hgood wo we wao wae tod tev aod aev hW hT hTP κ κm hag hagm).1
  · exact LSidesEvenVAll.evenL_left_side hBL D hS hA hAB hAnc hlS f pre hb h0 k hgood wo we wao wae tod tev aod aev hT κ hag

theorem right_side (D : JointData) (hS : D.S = paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hAB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides) (hBL : LSidesBaseFacts.BaseAltLeftInput)
    (hVD : EvenLVertDoubleInput D) (f : Word → JSlice) (pre : Word) (h0 : trailingCount Digit.three pre = 0)
    (hb2 : IsBase pre → ∃ j, pre = List.replicate (j + 1) Digit.two) (k : ℕ) (hgood : GoodBelow D f (wk pre k).length)
    (wo we wao wae tod tev aod aev : PartialOdometer) (hW : WeakPart D (below f (wk pre k)) (wk pre k) wo we)
    (hT : TilePart D (below f (wk pre k)) (wk pre k) wo we wao wae tod tev aod aev)
    (hTP : TileProps (wk pre k) tod tev aod aev) (κp κ : ℕ → ℤ)
    (hagp : PiecesAgree (evenPs D f (wk pre k) (!W1Odd pre) true) κp)
    (hag : PiecesAgree (evenPs D f (wk pre k) (W1Odd pre) true) κ) :
    SideOK (gluedOdo (evenPs D f (wk pre k) (W1Odd pre) true) κ) tev (wk pre k) .vPlus := by
  by_cases hb : IsBase pre
  · obtain ⟨j, rfl⟩ := hb2 hb
    have hW1 : W1Odd (List.replicate (j + 1) Digit.two) = false := (LSidesEvenK.twos_facts j).2.1
    rw [hW1] at hag hagp ⊢
    exact (hVD hS hA hAB hAnc hlS f j k hgood wo we wao wae tod tev aod aev hW hT hTP κp κ hagp hag).2
  · exact LSidesEvenVAll.evenL_right_side hBL D hS hA hAB hAnc hlS f pre hb h0 k hgood wo we wao wae tod tev aod aev hT hTP
      κp κ hagp hag

/-! ### The even part of `LSidesInput` -/

/-- **The sides of the even L-corrections** (the even conjunct of `LStepAssembly.LSidesInput`), for the paper data, from the
compatibility of the L pieces (for the other sign), the base fact of the left string of the odd alternates (`BaseAltLeftInput`)
and the vertical sides in the double case (`EvenLVertDoubleInput`). -/
theorem evenLSides (D : JointData) (hS : D.S = paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hAB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides) (hagI : LPiecesAgreeInput D)
    (hBL : LSidesBaseFacts.BaseAltLeftInput) (hVD : EvenLVertDoubleInput D) (f : Word → JSlice) (w : Word)
    (wo we wao wae tod tev aod aev : PartialOdometer) (hgood : GoodBelow D f w.length)
    (hW : WeakPart D (below f w) w wo we) (hWA : WeakAltPart D (below f w) w wao wae)
    (hT : TilePart D (below f w) w wo we wao wae tod tev aod aev)
    (hTP : TileProps w tod tev aod aev) (plus elong : Bool) (κ : ℕ → ℤ) (hdef : EvenLDefined w)
    (hagw : PiecesAgree (evenPs D f w plus elong) κ) :
    LSidesAgree (gluedOdo (evenPs D f w plus elong) κ) tev (hWordOf w true) (vWordOf w true)
      (D.lSides false (W1Odd w) plus elong) := by
  have hall : ∀ pl : Bool, ∃ κ' : ℕ → ℤ, PiecesAgree (evenPs D f w pl elong) κ' := fun pl => (hagI hS hA hAB f w wao wae hgood hWA pl elong).2 hdef
  obtain ⟨v, s, k, hs, rfl⟩ := hdef
  have h0 : trailingCount Digit.three (v ++ [s]) = 0 := by rw [JointRot.trailingCount_snoc, if_neg hs]
  have hb2 : IsBase (v ++ [s]) → ∃ j, v ++ [s] = List.replicate (j + 1) Digit.two := twos_of_base v s hs
  have hw1 : W1Odd (v ++ [s] ++ List.replicate k Digit.three) = W1Odd (v ++ [s]) := (LSidesEvenTopD.wkT (v ++ [s]) k).1
  rw [hlS, hw1]
  generalize v ++ [s] = pre at *
  cases elong
  · cases plus
    · obtain ⟨κp, hp⟩ := hall true
      exact LSidesCorner.lsides_single _ _ _ _ _
        (top_side D hS hA f pre h0 hb2 k hgood wo we wao wae tod tev aod aev hW hT hTP false κp κ hp hagw)
    · exact LSidesCorner.lsides_single _ _ _ _ _
        (bot_side D hS f pre h0 hb2 k hgood wo we wao wae tod tev aod aev hW hT false κ hagw)
  · rcases hW1 : W1Odd pre
    · cases plus
      · -- `W_1` even, `-`: the top and the right string
        obtain ⟨κp, hp⟩ := hall true
        have R := right_side D hS hA hAB hAnc hlS hBL hVD f pre h0 hb2 k hgood wo we wao wae tod tev aod aev hW hT hTP κp κ
          (by rw [hW1]; exact hp) (by rw [hW1]; exact hagw)
        rw [hW1] at R
        exact LSidesCorner.lsides_merge _ _ _ _ _ _ (LSidesCorner.corner_even _ _ _ (Or.inr rfl) (Or.inl rfl))
          (top_side D hS hA f pre h0 hb2 k hgood wo we wao wae tod tev aod aev hW hT hTP true κp κ hp hagw) R
      · -- `W_1` even, `+`: the bottom and the left string
        obtain ⟨κm, hm⟩ := hall false
        have L := left_side D hS hA hAB hAnc hlS hBL hVD f pre h0 hb2 k hgood wo we wao wae tod tev aod aev hW hT hTP κ κm
          (by rw [hW1]; exact hagw) (by rw [hW1]; exact hm)
        rw [hW1] at L
        exact LSidesCorner.lsides_merge _ _ _ _ _ _ (LSidesCorner.corner_even _ _ _ (Or.inl rfl) (Or.inr rfl))
          (bot_side D hS f pre h0 hb2 k hgood wo we wao wae tod tev aod aev hW hT true κ hagw) L
    · cases plus
      · -- `W_1` odd, `-`: the top and the left string
        obtain ⟨κp, hp⟩ := hall true
        have L := left_side D hS hA hAB hAnc hlS hBL hVD f pre h0 hb2 k hgood wo we wao wae tod tev aod aev hW hT hTP κ κp
          (by rw [hW1]; exact hagw) (by rw [hW1]; exact hp)
        rw [hW1] at L
        exact LSidesCorner.lsides_merge _ _ _ _ _ _ (LSidesCorner.corner_even _ _ _ (Or.inr rfl) (Or.inr rfl))
          (top_side D hS hA f pre h0 hb2 k hgood wo we wao wae tod tev aod aev hW hT hTP true κp κ hp hagw) L
      · -- `W_1` odd, `+`: the bottom and the right string
        obtain ⟨κm, hm⟩ := hall false
        have R := right_side D hS hA hAB hAnc hlS hBL hVD f pre h0 hb2 k hgood wo we wao wae tod tev aod aev hW hT hTP κm κ
          (by rw [hW1]; exact hm) (by rw [hW1]; exact hagw)
        rw [hW1] at R
        exact LSidesCorner.lsides_merge _ _ _ _ _ _ (LSidesCorner.corner_even _ _ _ (Or.inl rfl) (Or.inl rfl))
          (bot_side D hS f pre h0 hb2 k hgood wo we wao wae tod tev aod aev hW hT true κ hagw) R

end FLatticePaper.Tiles.LSidesEvenAssembly
