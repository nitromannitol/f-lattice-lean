import FLatticePaper.Tiles.CorrectedRespectsOdd

/-! # The boundary strings of the corrected even child

Item (a) of `lemma:tile-odometer-existence` at the corrected even child, `w = v 2` not a base word: the glued tile odometer of the even
child respects its four boundary strings. As for the odd child (`CorrectedRespectsOdd`): each string is a union of boundary strings
of the six subtiles (`GlueStringDecomp.even_ef`, `even_of`), and the two short odd L-corrections of `v` occur only on their own
sides, the vertical sides `paperLSides` of the odd child of `v` (the copy of `P^{-,1}` on the left string and `P^{+,2}` on the right
string when `W_1` is even, and the other way round when it is odd), where they agree with the odd tile odometer of `v` up to a
constant. -/

namespace FLatticePaper.Tiles.CorrectedRespectsEven

open FLatticePaper.Farey
open FLatticePaper.Construction (texV1Odd texV1Even texV2)
open FLatticePaper.Tiles
open FLatticePaper.Tiles.Standard (IsBase)
open FLatticePaper.Tiles.SiteStrings
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.JointGlue (PiecesAgree gluedOdo pieceVal)
open FLatticePaper.Tiles.JointInduction (GoodBelow regsAt_lt)
open FLatticePaper.Tiles.WeakStepPaper (paperS)
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo RespectsAnchored)
open FLatticePaper.Tiles.StandardClause (fracOdd fracEven)
open FLatticePaper.Tiles.LSidesOddV (side_mem_dom)
open FLatticePaper.Tiles.GlueRespectsStd (pl)
open FLatticePaper.Tiles.CorrectedRespectsOdd (comp bot_side left_side top_side_odd top_side_even right_side_odd
  right_side_even)

theorem offsE_ef (w u1 u2 : Word) (hW : W1Odd w = false) (hp : (parentsAt w).odd = fracOdd u1)
    (hq : (parentsAt w).even = fracEven u2) :
    q0Off w .p1DPlus = texV1Even (fracEven u2) ∧ q0Aff w .p1DPlus = 0 ∧
    q0Off w .p1DMinus = texV2 (fracEven u2) ∧ q0Aff w .p1DMinus = ((fracEven u2).num, -(fracEven u2).den) ∧
    q0Off w .q1Plus = 0 ∧ q0Aff w .q1Plus = 0 ∧
    q0Off w .q1Minus = texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV2 (fracOdd u1) ∧
    q0Aff w .q1Minus = ((fracOdd u1).num, -(fracOdd u1).den) + ((fracOdd u1).num, -(fracOdd u1).den) ∧
    vP2 w = texV2 (fracOdd u1) ∧ aP2 w = ((fracOdd u1).num, -(fracOdd u1).den) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;>
    simp [q0Off, q0Aff, SurgicalDict.offsetQ0, pairAffine, offsetA, hW, vP1, vP2, vQ1, vQ2, aP2, hp, hq] <;> ring

theorem offsE_of (w u1 u2 : Word) (hW : W1Odd w = true) (hp : (parentsAt w).odd = fracOdd u1)
    (hq : (parentsAt w).even = fracEven u2) :
    q0Off w .p1DPlus = 0 ∧ q0Aff w .p1DPlus = 0 ∧
    q0Off w .p1DMinus = texV1Even (fracEven u2) + texV2 (fracEven u2) ∧
    q0Aff w .p1DMinus = ((fracEven u2).num, -(fracEven u2).den) ∧
    q0Off w .q1Plus = texV1Odd (fracOdd u1) ∧ q0Aff w .q1Plus = 0 ∧
    q0Off w .q1Minus = texV2 (fracOdd u1) + texV2 (fracOdd u1) ∧
    q0Aff w .q1Minus = ((fracOdd u1).num, -(fracOdd u1).den) + ((fracOdd u1).num, -(fracOdd u1).den) ∧
    vP2 w = texV2 (fracOdd u1) ∧ aP2 w = ((fracOdd u1).num, -(fracOdd u1).den) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;>
    simp [q0Off, q0Aff, SurgicalDict.offsetQ0, pairAffine, offsetA, hW, vP1, vP2, vQ1, vQ2, aP2, hp, hq] <;> ring

/-- **Item (a) at the corrected even child**: after a `2` the glued tile odometer of the even child respects its four boundary
strings. -/
theorem corrected_tEP (D : JointData) (hS : D.S = paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (w : Word) (hgood : GoodBelow D f w.length)
    (hc : CorrectedAfterTwo w) (κ : ℕ → ℤ) (hag : PiecesAgree (TileStepAssembly.tEP D f w) κ) :
    RespectsAnchored (gluedOdo (TileStepAssembly.tEP D f w) κ).dom (hWordOf w true) (vWordOf w true)
      (gluedOdo (TileStepAssembly.tEP D f w) κ).val := by
  obtain ⟨hnb, h2⟩ := hc
  obtain ⟨u1, u2, hreg⟩ := WeakStepAssembly.regsAt_nonbase w hnb
  have hvd : w = w.dropLast ++ [Digit.two] := SameParentAlt.eq_snoc_of_getLast w Digit.two h2
  have hu1 : u1 = w.dropLast := by
    have := ConnectedAltL.regs_pre_fst w.dropLast Digit.two (by decide)
    rw [← hvd, hreg] at this
    exact Option.some.inj this
  subst hu1
  have hl1 : w.dropLast.length < w.length := regsAt_lt w _ (Or.inl (by rw [hreg]))
  have hl2 : u2.length < w.length := regsAt_lt w u2 (Or.inr (by rw [hreg]))
  have hb1 : below f w w.dropLast = f w.dropLast := by simp only [below, if_pos hl1]
  have hb2 : below f w u2 = f u2 := by simp only [below, if_pos hl2]
  obtain ⟨hS1, -⟩ := hgood _ hl1
  obtain ⟨hS2, -⟩ := hgood u2 hl2
  have hRP := (WeakStepAssembly.slice_respects D f _ hS1).1
  have hRQ := (WeakStepAssembly.slice_respects D f u2 hS2).2
  obtain ⟨⟨βP, hNP⟩, -, -, -⟩ := TileHalfTurnInput.slopes_below D hS hA f _ hgood _ hl1
  obtain ⟨-, ⟨βQ, hNQ⟩, -, -⟩ := TileHalfTurnInput.slopes_below D hS hA f _ hgood u2 hl2
  have hNP' := GlueRespectsAll.normal_of _ _ hNP
  have hNQ' := GlueRespectsAll.normal_of _ _ hNQ
  -- the short odd L-corrections of `w.dropLast` on their sides
  have hdef := JointRot.oddLDefined_dropLast hnb h2
  have hLp := ((hgood _ hl1).1.2.2.2).1 true false hdef
  have hLm := ((hgood _ hl1).1.2.2.2).1 false false hdef
  rw [hlS] at hLp hLm
  obtain ⟨-, cp, hcp⟩ := hLp.2
  obtain ⟨-, cm, hcm⟩ := hLm.2
  have hWd : W1Odd w.dropLast = W1Odd w := by
    conv_rhs => rw [hvd]
    simp [W1Odd, JointRot.phase_snoc_two]
  have hp : (parentsAt w).odd = fracOdd w.dropLast := (WeakStepAssembly.regsAt_parents w).1 _ (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (WeakStepAssembly.regsAt_parents w).2 u2 (by rw [hreg])
  have hcorr : decide (w.getLast? = some Digit.two) = true := by simp [h2]
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := LSidesEvenV.tEP_e D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven)
    (fun u => (below f w u).lOdd) w
  rw [hreg] at e0 e1 e2 e3 e4 e5
  simp only [regOdo, hb1, hb2, hcorr, if_true] at e0 e1 e2 e3 e4 e5
  have Lv : ∀ (b : Bool) (s : Side), s = (if W1Odd w == b then Side.vPlus else Side.vMinus) →
      ∀ y ∈ placedSites (sideString (hWordOf w.dropLast false) (vWordOf w.dropLast false) 0 s),
      y ∈ ((f w.dropLast).lOdd b false).dom ∧
        ((f w.dropLast).lOdd b false).val y = (f w.dropLast).tOdd.val y + (if b then cp else cm) := by
    intro b s hs y hy
    cases b
    · obtain ⟨h1, -, h3⟩ := hcm s (by simp [paperLSides, hWd, hs]) y hy
      exact ⟨h1, h3⟩
    · obtain ⟨h1, -, h3⟩ := hcp s (by simp [paperLSides, hWd, hs]) y hy
      exact ⟨h1, h3⟩
  have sP : ∀ (s : Side) (y : GInt), y ∈ placedSites (sideString (hWordOf w.dropLast false) (vWordOf w.dropLast false) 0 s) →
      y ∈ (f w.dropLast).tOdd.dom ∧ (f w.dropLast).tOdd.val y = (f w.dropLast).tOdd.val y + 0 :=
    fun s y hy => ⟨side_mem_dom hRP s hy, (add_zero _).symm⟩
  have sQ : ∀ (s : Side) (y : GInt), y ∈ placedSites (sideString (hWordOf u2 true) (vWordOf u2 true) 0 s) →
      y ∈ (f u2).tEven.dom ∧ (f u2).tEven.val y = (f u2).tEven.val y + 0 :=
    fun s y hy => ⟨side_mem_dom hRQ s hy, (add_zero _).symm⟩
  cases hW : W1Odd w
  · -- `W_1` even: the `+` correction is copy `2` (left), the `-` one copy `1` (right)
    have hph : phase w ≠ 1 := by intro h; simp [W1Odd, h] at hW
    obtain ⟨o0, a0, o2, a2, o4, a4, o5, a5, vB, aB⟩ := offsE_ef w w.dropLast u2 hW hp hq
    obtain ⟨κ', hκ'⟩ : ∃ κ' : ℕ → ℤ, ∀ i, κ' i = κ i + (if i = 2 then cp else if i = 1 then cm else 0) :=
      ⟨_, fun i => rfl⟩
    have c4b := comp _ κ hag 4 _ _ _ e4 (f u2).tEven.val 0 (hStringAt (hWordOf u2 true) (0)) 0 0 (κ' 4) o4 a4
      (by rw [hκ']; simp) (fun x hx => sQ .hPlus _ (bot_side _ true 0 x hx))
    have c0b := comp _ κ hag 0 _ _ _ e0 (f w.dropLast).tOdd.val 0
      (hStringAt (hWordOf w.dropLast false) (texV1Even (fracEven u2))) (texV1Even (fracEven u2)) 0 (κ' 0) o0 a0
      (by rw [hκ']; simp) (fun x hx => sP .hPlus _ (bot_side _ false _ x hx))
    have c3t := comp _ κ hag 3 _ _ _ e3 (f w.dropLast).tOdd.val 0
      (hRevStringAt (hWordOf w.dropLast false).reverse (texV2 (fracEven u2) + texV2 (fracOdd w.dropLast) +
        (texV2 (fracOdd w.dropLast) + (1, -2))))
      (texV2 (fracEven u2) + texV2 (fracOdd w.dropLast))
      (((fracOdd w.dropLast).num, -(fracOdd w.dropLast).den) + ((fracEven u2).num, -(fracEven u2).den)) (κ' 3)
      (by rw [o2, vB]) (by rw [a2, aB, add_comm]) (by rw [hκ']; simp)
      (fun x hx => sP .hMinus _ (top_side_odd _ _ _ x (by abel) hx))
    have c5t := comp _ κ hag 5 _ _ _ e5 (f u2).tEven.val 0
      (hRevStringAt (hWordOf u2 true).reverse (texV1Odd (fracOdd w.dropLast) + texV2 (fracOdd w.dropLast) +
        texV2 (fracOdd w.dropLast) + (texV2 (fracEven u2) + (1, -2))))
      (texV1Odd (fracOdd w.dropLast) + texV2 (fracOdd w.dropLast) + texV2 (fracOdd w.dropLast))
      (((fracOdd w.dropLast).num, -(fracOdd w.dropLast).den) + ((fracOdd w.dropLast).num, -(fracOdd w.dropLast).den))
      (κ' 5) o5 a5 (by rw [hκ']; simp) (fun x hx => sQ .hMinus _ (top_side_even _ _ _ x (by abel) hx))
    have c4l := comp _ κ hag 4 _ _ _ e4 (f u2).tEven.val 0 (vRevStringAt (vWordOf u2 true).reverse (0)) 0 0 (κ' 4) o4 a4
      (by rw [hκ']; simp) (fun x hx => sQ .vMinus _ (left_side _ true 0 x hx))
    have c2l := comp _ κ hag 2 _ _ _ e2 (f w.dropLast).tOdd.val cp
      (vRevStringAt (vWordOf w.dropLast false).reverse (texV2 (fracEven u2))) (texV2 (fracEven u2))
      ((fracEven u2).num, -(fracEven u2).den) (κ' 2) o2 a2 (by rw [hκ']; simp)
      (fun x hx => Lv true .vMinus (by simp [hW]) _ (left_side _ false _ x hx))
    have c3l := comp _ κ hag 3 _ _ _ e3 (f w.dropLast).tOdd.val 0
      (vRevStringAt (vWordOf w.dropLast false).reverse (texV2 (fracEven u2) + texV2 (fracOdd w.dropLast)))
      (texV2 (fracEven u2) + texV2 (fracOdd w.dropLast))
      (((fracOdd w.dropLast).num, -(fracOdd w.dropLast).den) + ((fracEven u2).num, -(fracEven u2).den)) (κ' 3)
      (by rw [o2, vB]) (by rw [a2, aB, add_comm]) (by rw [hκ']; simp)
      (fun x hx => sP .vMinus _ (left_side _ false _ x hx))
    have c0r := comp _ κ hag 0 _ _ _ e0 (f w.dropLast).tOdd.val 0
      (vStringAt (vWordOf w.dropLast false) (texV1Even (fracEven u2) + (texV1Odd (fracOdd w.dropLast) - (1, 1))))
      (texV1Even (fracEven u2)) 0 (κ' 0) o0 a0 (by rw [hκ']; simp)
      (fun x hx => sP .vPlus _ (right_side_odd _ _ _ x (by abel) hx))
    have c1r := comp _ κ hag 1 _ _ _ e1 (f w.dropLast).tOdd.val cm
      (vStringAt (vWordOf w.dropLast false) (texV1Even (fracEven u2) + texV2 (fracOdd w.dropLast) +
        (texV1Odd (fracOdd w.dropLast) - (1, 1))))
      (texV1Even (fracEven u2) + texV2 (fracOdd w.dropLast)) ((fracOdd w.dropLast).num, -(fracOdd w.dropLast).den)
      (κ' 1) (by rw [o0, vB]) (by rw [a0, aB, zero_add]) (by rw [hκ']; simp)
      (fun x hx => Lv false .vPlus (by simp [hW]) _ (right_side_odd _ _ _ x (by abel) hx))
    have c5r := comp _ κ hag 5 _ _ _ e5 (f u2).tEven.val 0
      (vStringAt (vWordOf u2 true) (texV1Odd (fracOdd w.dropLast) + texV2 (fracOdd w.dropLast) +
        texV2 (fracOdd w.dropLast) + (texV1Even (fracEven u2) - (1, 1))))
      (texV1Odd (fracOdd w.dropLast) + texV2 (fracOdd w.dropLast) + texV2 (fracOdd w.dropLast))
      (((fracOdd w.dropLast).num, -(fracOdd w.dropLast).den) + ((fracOdd w.dropLast).num, -(fracOdd w.dropLast).den))
      (κ' 5) o5 a5 (by rw [hκ']; simp) (fun x hx => sQ .vPlus _ (right_side_even _ _ _ x (by abel) hx))
    obtain ⟨hbot, htop, hleft, hright⟩ := GlueRespectsStd.even_ef_respects w w.dropLast u2 hreg hph _ _ _ _ hRP βP hNP'
      hRQ βQ hNQ' _ κ' (fun x hx => (c4b x hx).2) (fun x hx => (c0b x hx).2) (fun x hx => (c3t x hx).2)
      (fun x hx => (c5t x hx).2) (fun x hx => (c4l x hx).2) (fun x hx => (c2l x hx).2) (fun x hx => (c3l x hx).2)
      (fun x hx => (c0r x hx).2) (fun x hx => (c1r x hx).2) (fun x hx => (c5r x hx).2)
    obtain ⟨dbot, dleft, dright, dtop⟩ := GlueStringDecomp.even_ef w w.dropLast u2 hreg hph
    refine ⟨fun x hx => ?_, hbot, htop, hleft, hright⟩
    rw [dright, dtop, dbot, dleft] at hx
    simp only [placedSites_append, List.mem_append] at hx
    rcases hx with ((((h | h) | (h | h)) | ((h | h) | h)) | ((h | h) | h))
    · exact (c4b x h).1
    · exact (c0b x h).1
    · exact (c3t x h).1
    · exact (c5t x h).1
    · exact (c4l x h).1
    · exact (c2l x h).1
    · exact (c3l x h).1
    · exact (c0r x h).1
    · exact (c1r x h).1
    · exact (c5r x h).1
  · -- `W_1` odd: the `-` correction is copy `1` (left), the `+` one copy `2` (right)
    have hph : phase w = 1 := by simpa [W1Odd] using hW
    obtain ⟨o0, a0, o2, a2, o4, a4, o5, a5, vB, aB⟩ := offsE_of w w.dropLast u2 hW hp hq
    obtain ⟨κ', hκ'⟩ : ∃ κ' : ℕ → ℤ, ∀ i, κ' i = κ i + (if i = 2 then cp else if i = 1 then cm else 0) :=
      ⟨_, fun i => rfl⟩
    have c0b := comp _ κ hag 0 _ _ _ e0 (f w.dropLast).tOdd.val 0 (hStringAt (hWordOf w.dropLast false) (0)) 0 0 (κ' 0)
      o0 a0 (by rw [hκ']; simp) (fun x hx => sP .hPlus _ (bot_side _ false 0 x hx))
    have c4b := comp _ κ hag 4 _ _ _ e4 (f u2).tEven.val 0
      (hStringAt (hWordOf u2 true) (texV1Odd (fracOdd w.dropLast))) (texV1Odd (fracOdd w.dropLast)) 0 (κ' 4) o4 a4
      (by rw [hκ']; simp) (fun x hx => sQ .hPlus _ (bot_side _ true _ x hx))
    have c5t := comp _ κ hag 5 _ _ _ e5 (f u2).tEven.val 0
      (hRevStringAt (hWordOf u2 true).reverse (texV2 (fracOdd w.dropLast) + texV2 (fracOdd w.dropLast) +
        (texV2 (fracEven u2) + (1, -2))))
      (texV2 (fracOdd w.dropLast) + texV2 (fracOdd w.dropLast))
      (((fracOdd w.dropLast).num, -(fracOdd w.dropLast).den) + ((fracOdd w.dropLast).num, -(fracOdd w.dropLast).den))
      (κ' 5) o5 a5 (by rw [hκ']; simp) (fun x hx => sQ .hMinus _ (top_side_even _ _ _ x (by abel) hx))
    have c3t := comp _ κ hag 3 _ _ _ e3 (f w.dropLast).tOdd.val 0
      (hRevStringAt (hWordOf w.dropLast false).reverse (texV1Even (fracEven u2) + texV2 (fracEven u2) +
        texV2 (fracOdd w.dropLast) + (texV2 (fracOdd w.dropLast) + (1, -2))))
      (texV1Even (fracEven u2) + texV2 (fracEven u2) + texV2 (fracOdd w.dropLast))
      (((fracOdd w.dropLast).num, -(fracOdd w.dropLast).den) + ((fracEven u2).num, -(fracEven u2).den)) (κ' 3)
      (by rw [o2, vB]) (by rw [a2, aB, add_comm]) (by rw [hκ']; simp)
      (fun x hx => sP .hMinus _ (top_side_odd _ _ _ x (by abel) hx))
    have c0l := comp _ κ hag 0 _ _ _ e0 (f w.dropLast).tOdd.val 0 (vRevStringAt (vWordOf w.dropLast false).reverse (0)) 0 0
      (κ' 0) o0 a0 (by rw [hκ']; simp) (fun x hx => sP .vMinus _ (left_side _ false 0 x hx))
    have c1l := comp _ κ hag 1 _ _ _ e1 (f w.dropLast).tOdd.val cm
      (vRevStringAt (vWordOf w.dropLast false).reverse (texV2 (fracOdd w.dropLast))) (texV2 (fracOdd w.dropLast))
      ((fracOdd w.dropLast).num, -(fracOdd w.dropLast).den) (κ' 1) (by rw [o0, vB, zero_add]) (by rw [a0, aB, zero_add])
      (by rw [hκ']; simp) (fun x hx => Lv false .vMinus (by simp [hW]) _ (left_side _ false _ x hx))
    have c5l := comp _ κ hag 5 _ _ _ e5 (f u2).tEven.val 0
      (vRevStringAt (vWordOf u2 true).reverse (texV2 (fracOdd w.dropLast) + texV2 (fracOdd w.dropLast)))
      (texV2 (fracOdd w.dropLast) + texV2 (fracOdd w.dropLast))
      (((fracOdd w.dropLast).num, -(fracOdd w.dropLast).den) + ((fracOdd w.dropLast).num, -(fracOdd w.dropLast).den))
      (κ' 5) o5 a5 (by rw [hκ']; simp) (fun x hx => sQ .vMinus _ (left_side _ true _ x hx))
    have c4r := comp _ κ hag 4 _ _ _ e4 (f u2).tEven.val 0
      (vStringAt (vWordOf u2 true) (texV1Odd (fracOdd w.dropLast) + (texV1Even (fracEven u2) - (1, 1))))
      (texV1Odd (fracOdd w.dropLast)) 0 (κ' 4) o4 a4 (by rw [hκ']; simp)
      (fun x hx => sQ .vPlus _ (right_side_even _ _ _ x (by abel) hx))
    have c2r := comp _ κ hag 2 _ _ _ e2 (f w.dropLast).tOdd.val cp
      (vStringAt (vWordOf w.dropLast false) (texV1Even (fracEven u2) + texV2 (fracEven u2) +
        (texV1Odd (fracOdd w.dropLast) - (1, 1))))
      (texV1Even (fracEven u2) + texV2 (fracEven u2)) ((fracEven u2).num, -(fracEven u2).den) (κ' 2) o2 a2
      (by rw [hκ']; simp) (fun x hx => Lv true .vPlus (by simp [hW]) _ (right_side_odd _ _ _ x (by abel) hx))
    have c3r := comp _ κ hag 3 _ _ _ e3 (f w.dropLast).tOdd.val 0
      (vStringAt (vWordOf w.dropLast false) (texV1Even (fracEven u2) + texV2 (fracEven u2) + texV2 (fracOdd w.dropLast) +
        (texV1Odd (fracOdd w.dropLast) - (1, 1))))
      (texV1Even (fracEven u2) + texV2 (fracEven u2) + texV2 (fracOdd w.dropLast))
      (((fracOdd w.dropLast).num, -(fracOdd w.dropLast).den) + ((fracEven u2).num, -(fracEven u2).den)) (κ' 3)
      (by rw [o2, vB]) (by rw [a2, aB, add_comm]) (by rw [hκ']; simp)
      (fun x hx => sP .vPlus _ (right_side_odd _ _ _ x (by abel) hx))
    obtain ⟨hbot, htop, hleft, hright⟩ := GlueRespectsStd.even_of_respects w w.dropLast u2 hreg hph _ _ _ _ hRP βP hNP'
      hRQ βQ hNQ' _ κ' (fun x hx => (c0b x hx).2) (fun x hx => (c4b x hx).2) (fun x hx => (c5t x hx).2)
      (fun x hx => (c3t x hx).2) (fun x hx => (c0l x hx).2) (fun x hx => (c1l x hx).2) (fun x hx => (c5l x hx).2)
      (fun x hx => (c4r x hx).2) (fun x hx => (c2r x hx).2) (fun x hx => (c3r x hx).2)
    obtain ⟨dbot, dleft, dright, dtop⟩ := GlueStringDecomp.even_of w w.dropLast u2 hreg hph
    refine ⟨fun x hx => ?_, hbot, htop, hleft, hright⟩
    rw [dright, dtop, dbot, dleft] at hx
    simp only [placedSites_append, List.mem_append] at hx
    rcases hx with ((((h | h) | (h | h)) | ((h | h) | h)) | ((h | h) | h))
    · exact (c0b x h).1
    · exact (c4b x h).1
    · exact (c5t x h).1
    · exact (c3t x h).1
    · exact (c0l x h).1
    · exact (c1l x h).1
    · exact (c5l x h).1
    · exact (c4r x h).1
    · exact (c2r x h).1
    · exact (c3r x h).1

end FLatticePaper.Tiles.CorrectedRespectsEven
