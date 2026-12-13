import FLatticePaper.Tiles.LSidesOddAssembly
import FLatticePaper.Tiles.GlueRespectsAll
import FLatticePaper.Tiles.TileStepAssembly

/-! # The boundary strings of the corrected odd child

Item (a) of `lemma:tile-odometer-existence` at the corrected odd child, `w = v 3` not a base word: the glued tile odometer of the odd
child respects its four boundary strings. Each string is a union of boundary strings of the six subtiles (`GlueStringDecomp.odd_ef`,
`odd_of`); on a standard subtile the glued odometer is the register's tile odometer placed with its affine factor, and the two short
even L-corrections of `v` occur only on their own sides (the `+` one on the bottom string, the `-` one on the top string), where
they agree with the even tile odometer of `v` up to a constant (`lemma:l_correct_existence`, the L part of the joint family at
`v`). So on each piece of each string the glued odometer is the register's odometer up to a constant, which is what
`GlueRespectsStd.odd_ef_respects` and `odd_of_respects` need (the constants are arbitrary there). -/

namespace FLatticePaper.Tiles.CorrectedRespectsOdd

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

/-! ### A piece of a string -/

/-- **A string on one piece**: on the sites of a string lying in a piece `O` placed at `off` with affine factor `aff`, where
`O = o + c`, the glued odometer is `o` placed with the same offset and affine factor, plus the constant of the piece and `c`. -/
theorem comp (ps : List Piece) (κ : ℕ → ℤ) (hag : PiecesAgree ps κ) (i : ℕ) (O : PartialOdometer) (off aff : Site)
    (hi : ps[i]? = some (stdPiece O off aff)) (o : GInt → ℤ) (c : ℤ) (S : List (ZTile × GInt)) (off' aff' : GInt)
    (k : ℤ) (hoff : off = off') (haff : aff = aff') (hk : k = κ i + c)
    (hS : ∀ x ∈ placedSites S, x - off' ∈ O.dom ∧ O.val (x - off') = o (x - off') + c) :
    ∀ x ∈ placedSites S, x ∈ (gluedOdo ps κ).dom ∧ (gluedOdo ps κ).val x = pl o off' aff' k x := by
  subst hoff haff hk
  intro x hx
  obtain ⟨hd, hv⟩ := hS x hx
  have hp : x ∈ (stdPiece O off aff).placed := Finset.mem_image.2 ⟨x - off, hd, sub_add_cancel x off⟩
  refine ⟨LSidesEven.mem_pieceUnion_of hi hp, ?_⟩
  rw [LSidesEven.glued_val _ κ hag _ _ hi _ hp (by simp [stdPiece])]
  simp only [pieceVal, stdPiece, pl, dotS, hv]
  ring

/-! ### The strings of a copy -/

theorem shH (W : BinaryWord) (a o e x : GInt) (he : e = a + o) (h : x ∈ placedSites (hStringAt W e)) :
    x - o ∈ placedSites (hStringAt W a) := by
  subst he; rw [← GlueChain.hStringAt_shift, AltItem3.mem_placedSites_map] at h; exact h

theorem shHR (W : BinaryWord) (a o e x : GInt) (he : e = a + o) (h : x ∈ placedSites (hRevStringAt W e)) :
    x - o ∈ placedSites (hRevStringAt W a) := by
  subst he; rw [← GlueChain.hRevStringAt_shift, AltItem3.mem_placedSites_map] at h; exact h

theorem shVR (W : BinaryWord) (a o e x : GInt) (he : e = a + o) (h : x ∈ placedSites (vRevStringAt W e)) :
    x - o ∈ placedSites (vRevStringAt W a) := by
  subst he; rw [← GlueChain.vRevStringAt_shift, AltItem3.mem_placedSites_map] at h; exact h

theorem shV (W : BinaryWord) (a o e x : GInt) (he : e = a + o) (h : x ∈ placedSites (vStringAt W e)) :
    x - o ∈ placedSites (vStringAt W a) := by
  subst he; rw [← GlueChain.vStringAt_shift, AltItem3.mem_placedSites_map] at h; exact h

theorem bot_side (u : Word) (b : Bool) (o x : GInt) (h : x ∈ placedSites (hStringAt (hWordOf u b) o)) :
    x - o ∈ placedSites (sideString (hWordOf u b) (vWordOf u b) 0 .hPlus) :=
  shH _ 0 o o x (zero_add o).symm h

theorem left_side (u : Word) (b : Bool) (o x : GInt) (h : x ∈ placedSites (vRevStringAt (vWordOf u b).reverse o)) :
    x - o ∈ placedSites (sideString (hWordOf u b) (vWordOf u b) 0 .vMinus) :=
  shVR _ 0 o o x (zero_add o).symm h

theorem top_side_odd (u : Word) (o e x : GInt) (he : e = texV2 (fracOdd u) + (1, -2) + o)
    (h : x ∈ placedSites (hRevStringAt (hWordOf u false).reverse e)) :
    x - o ∈ placedSites (sideString (hWordOf u false) (vWordOf u false) 0 .hMinus) := by
  show x - o ∈ placedSites (hRevStringAt (hWordOf u false).reverse (lastPosOf (vRevStringAt (vWordOf u false).reverse 0)))
  rw [GlueStringDecomp.lp_left_odd, zero_add]
  exact shHR _ _ o e x he h

theorem top_side_even (u : Word) (o e x : GInt) (he : e = texV2 (fracEven u) + (1, -2) + o)
    (h : x ∈ placedSites (hRevStringAt (hWordOf u true).reverse e)) :
    x - o ∈ placedSites (sideString (hWordOf u true) (vWordOf u true) 0 .hMinus) := by
  show x - o ∈ placedSites (hRevStringAt (hWordOf u true).reverse (lastPosOf (vRevStringAt (vWordOf u true).reverse 0)))
  rw [GlueStringDecomp.lp_left_even, zero_add]
  exact shHR _ _ o e x he h

theorem right_side_odd (u : Word) (o e x : GInt) (he : e = texV1Odd (fracOdd u) - (1, 1) + o)
    (h : x ∈ placedSites (vStringAt (vWordOf u false) e)) :
    x - o ∈ placedSites (sideString (hWordOf u false) (vWordOf u false) 0 .vPlus) := by
  show x - o ∈ placedSites (vStringAt (vWordOf u false) (lastPosOf (hStringAt (hWordOf u false) 0)))
  rw [GlueStringDecomp.lp_bot_odd, zero_add]
  exact shV _ _ o e x he h

theorem right_side_even (u : Word) (o e x : GInt) (he : e = texV1Even (fracEven u) - (1, 1) + o)
    (h : x ∈ placedSites (vStringAt (vWordOf u true) e)) :
    x - o ∈ placedSites (sideString (hWordOf u true) (vWordOf u true) 0 .vPlus) := by
  show x - o ∈ placedSites (vStringAt (vWordOf u true) (lastPosOf (hStringAt (hWordOf u true) 0)))
  rw [GlueStringDecomp.lp_bot_even, zero_add]
  exact shV _ _ o e x he h

/-- The entries of the odd decomposition. -/
theorem tOP_e (S : SurgicalWeak.WeakData) (pO pE : Word → PartialOdometer) (lE : Word → Bool → Bool → PartialOdometer)
    (v : Word) :
    (tileOddPieces S pO pE lE v)[0]? =
      some (stdPiece (regOdo S pO pE (regsAt v).1 true) (p0Off v .p1Plus) (p0Aff v .p1Plus)) ∧
    (tileOddPieces S pO pE lE v)[1]? =
      some (stdPiece (regOdo S pO pE (regsAt v).1 true) (p0Off v .p1Minus) (p0Aff v .p1Minus)) ∧
    (tileOddPieces S pO pE lE v)[2]? = some (stdPiece (if decide (v.getLast? = some Digit.three) && W1Odd v then
      lE v.dropLast true false else regOdo S pO pE (regsAt v).2 false) (p0Off v .q1DPlus) (p0Aff v .q1DPlus)) ∧
    (tileOddPieces S pO pE lE v)[3]? = some (stdPiece (if decide (v.getLast? = some Digit.three) && !W1Odd v then
      lE v.dropLast true false else regOdo S pO pE (regsAt v).2 false) (p0Off v .q1DPlus + vQ1 v) (p0Aff v .q1DPlus)) ∧
    (tileOddPieces S pO pE lE v)[4]? = some (stdPiece (if decide (v.getLast? = some Digit.three) && !W1Odd v then
      lE v.dropLast false false else regOdo S pO pE (regsAt v).2 false) (p0Off v .q1DMinus) (p0Aff v .q1DMinus)) ∧
    (tileOddPieces S pO pE lE v)[5]? = some (stdPiece (if decide (v.getLast? = some Digit.three) && W1Odd v then
      lE v.dropLast false false else regOdo S pO pE (regsAt v).2 false) (p0Off v .q1DMinus + vQ1 v) (p0Aff v .q1DMinus)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [tileOddPieces]

theorem offs_ef (w u1 u2 : Word) (hW : W1Odd w = false) (hp : (parentsAt w).odd = fracOdd u1)
    (hq : (parentsAt w).even = fracEven u2) :
    p0Off w .p1Plus = texV1Even (fracEven u2) + texV1Even (fracEven u2) ∧ p0Aff w .p1Plus = 0 ∧
    p0Off w .p1Minus = texV2 (fracEven u2) ∧ p0Aff w .p1Minus = ((fracEven u2).num, -(fracEven u2).den) ∧
    p0Off w .q1DPlus = 0 ∧ p0Aff w .q1DPlus = 0 ∧ vQ1 w = texV1Even (fracEven u2) ∧
    p0Off w .q1DMinus = texV1Odd (fracOdd u1) + texV2 (fracOdd u1) ∧
    p0Aff w .q1DMinus = ((fracOdd u1).num, -(fracOdd u1).den) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [p0Off, p0Aff, SurgicalDict.offsetP0, pairAffine, offsetA, hW, vP1, vP2, vQ1, vQ2, hp, hq]

theorem offs_of (w u1 u2 : Word) (hW : W1Odd w = true) (hp : (parentsAt w).odd = fracOdd u1)
    (hq : (parentsAt w).even = fracEven u2) :
    p0Off w .p1Plus = 0 ∧ p0Aff w .p1Plus = 0 ∧
    p0Off w .p1Minus = texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracEven u2) ∧
    p0Aff w .p1Minus = ((fracEven u2).num, -(fracEven u2).den) ∧
    p0Off w .q1DPlus = texV1Odd (fracOdd u1) ∧ p0Aff w .q1DPlus = 0 ∧ vQ1 w = texV1Even (fracEven u2) ∧
    p0Off w .q1DMinus = texV2 (fracOdd u1) ∧ p0Aff w .q1DMinus = ((fracOdd u1).num, -(fracOdd u1).den) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [p0Off, p0Aff, SurgicalDict.offsetP0, pairAffine, offsetA, hW, vP1, vP2, vQ1, vQ2, hp, hq]

/-- **Item (a) at the corrected odd child**: after a `3` the glued tile odometer of the odd child respects its four boundary
strings. -/
theorem corrected_tOP (D : JointData) (hS : D.S = paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (w : Word) (hgood : GoodBelow D f w.length)
    (hc : CorrectedAfterThree w) (κ : ℕ → ℤ) (hag : PiecesAgree (TileStepAssembly.tOP D f w) κ) :
    RespectsAnchored (gluedOdo (TileStepAssembly.tOP D f w) κ).dom (hWordOf w false) (vWordOf w false)
      (gluedOdo (TileStepAssembly.tOP D f w) κ).val := by
  obtain ⟨hnb, h3⟩ := hc
  obtain ⟨u1, u2, hreg⟩ := WeakStepAssembly.regsAt_nonbase w hnb
  have hvd : w = w.dropLast ++ [Digit.three] := SameParentAlt.eq_snoc_of_getLast w Digit.three h3
  have hu2 : u2 = w.dropLast := by
    have := ConnectedAltL.regs_pre_snd w.dropLast Digit.three (by decide)
    rw [← hvd, hreg] at this
    exact Option.some.inj this
  subst hu2
  have hl1 : u1.length < w.length := regsAt_lt w u1 (Or.inl (by rw [hreg]))
  have hl2 : w.dropLast.length < w.length := regsAt_lt w _ (Or.inr (by rw [hreg]))
  have hb1 : below f w u1 = f u1 := by simp only [below, if_pos hl1]
  have hb2 : below f w w.dropLast = f w.dropLast := by simp only [below, if_pos hl2]
  obtain ⟨hS1, -⟩ := hgood u1 hl1
  obtain ⟨hS2, -⟩ := hgood _ hl2
  have hRP := (WeakStepAssembly.slice_respects D f u1 hS1).1
  have hRQ := (WeakStepAssembly.slice_respects D f _ hS2).2
  obtain ⟨⟨βP, hNP⟩, -, -, -⟩ := TileHalfTurnInput.slopes_below D hS hA f _ hgood u1 hl1
  obtain ⟨-, ⟨βQ, hNQ⟩, -, -⟩ := TileHalfTurnInput.slopes_below D hS hA f _ hgood _ hl2
  have hNP' := GlueRespectsAll.normal_of _ _ hNP
  have hNQ' := GlueRespectsAll.normal_of _ _ hNQ
  -- the short L-corrections of `w.dropLast` on their sides
  have hdef := JointRot.evenLDefined_dropLast hnb h3
  have hLp := ((hgood _ hl2).1.2.2.2).2 true false hdef
  have hLm := ((hgood _ hl2).1.2.2.2).2 false false hdef
  rw [hlS] at hLp hLm
  obtain ⟨-, cp, hcp⟩ := hLp.2
  obtain ⟨-, cm, hcm⟩ := hLm.2
  have hp : (parentsAt w).odd = fracOdd u1 := (WeakStepAssembly.regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven w.dropLast := (WeakStepAssembly.regsAt_parents w).2 _ (by rw [hreg])
  have hcorr : decide (w.getLast? = some Digit.three) = true := by simp [h3]
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := tOP_e D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven)
    (fun u => (below f w u).lEven) w
  rw [hreg] at e0 e1 e2 e3 e4 e5
  simp only [regOdo, hb1, hb2, hcorr, Bool.true_and] at e0 e1 e2 e3 e4 e5
  have Lp : ∀ y ∈ placedSites (sideString (hWordOf w.dropLast true) (vWordOf w.dropLast true) 0 .hPlus),
      y ∈ ((f w.dropLast).lEven true false).dom ∧
        ((f w.dropLast).lEven true false).val y = (f w.dropLast).tEven.val y + cp := fun y hy => by
    obtain ⟨h1, -, h2⟩ := hcp .hPlus (by simp [paperLSides]) y hy
    exact ⟨h1, h2⟩
  have Lm : ∀ y ∈ placedSites (sideString (hWordOf w.dropLast true) (vWordOf w.dropLast true) 0 .hMinus),
      y ∈ ((f w.dropLast).lEven false false).dom ∧
        ((f w.dropLast).lEven false false).val y = (f w.dropLast).tEven.val y + cm := fun y hy => by
    obtain ⟨h1, -, h2⟩ := hcm .hMinus (by simp [paperLSides]) y hy
    exact ⟨h1, h2⟩
  have sP : ∀ (s : Side) (y : GInt), y ∈ placedSites (sideString (hWordOf u1 false) (vWordOf u1 false) 0 s) →
      y ∈ (f u1).tOdd.dom ∧ (f u1).tOdd.val y = (f u1).tOdd.val y + 0 :=
    fun s y hy => ⟨side_mem_dom hRP s hy, (add_zero _).symm⟩
  have sQ : ∀ (s : Side) (y : GInt), y ∈ placedSites (sideString (hWordOf w.dropLast true) (vWordOf w.dropLast true) 0 s) →
      y ∈ (f w.dropLast).tEven.dom ∧ (f w.dropLast).tEven.val y = (f w.dropLast).tEven.val y + 0 :=
    fun s y hy => ⟨side_mem_dom hRQ s hy, (add_zero _).symm⟩
  cases hW : W1Odd w
  · -- `W_1` even: the `+` correction is copy `3`, the `-` one copy `4`
    have hph : phase w ≠ 1 := by intro h; simp [W1Odd, h] at hW
    obtain ⟨o0, a0, o1, a1, o2, a2, q1, o4, a4⟩ := offs_ef w u1 w.dropLast hW hp hq
    simp only [hW, Bool.not_false, Bool.false_eq_true, if_true, if_false] at e2 e3 e4 e5
    obtain ⟨κ', hκ'⟩ : ∃ κ' : ℕ → ℤ, ∀ i, κ' i = κ i + (if i = 3 then cp else if i = 4 then cm else 0) :=
      ⟨_, fun i => rfl⟩
    have c2b := comp _ κ hag 2 _ _ _ e2 (f w.dropLast).tEven.val 0 (hStringAt (hWordOf w.dropLast true) (0)) 0 0 (κ' 2)
      o2 a2 (by rw [hκ']; simp) (fun x hx => sQ .hPlus _ (bot_side _ true 0 x hx))
    have c3b := comp _ κ hag 3 _ _ _ e3 (f w.dropLast).tEven.val cp
      (hStringAt (hWordOf w.dropLast true) (texV1Even (fracEven w.dropLast))) (texV1Even (fracEven w.dropLast)) 0 (κ' 3)
      (by rw [o2, q1, zero_add]) a2 (by rw [hκ']; simp) (fun x hx => Lp _ (bot_side _ true _ x hx))
    have c0b := comp _ κ hag 0 _ _ _ e0 (f u1).tOdd.val 0
      (hStringAt (hWordOf u1 false) (texV1Even (fracEven w.dropLast) + texV1Even (fracEven w.dropLast)))
      (texV1Even (fracEven w.dropLast) + texV1Even (fracEven w.dropLast)) 0 (κ' 0) o0 a0 (by rw [hκ']; simp)
      (fun x hx => sP .hPlus _ (bot_side _ false _ x hx))
    have c1t := comp _ κ hag 1 _ _ _ e1 (f u1).tOdd.val 0
      (hRevStringAt (hWordOf u1 false).reverse (texV2 (fracEven w.dropLast) + (texV2 (fracOdd u1) + (1, -2))))
      (texV2 (fracEven w.dropLast)) ((fracEven w.dropLast).num, -(fracEven w.dropLast).den) (κ' 1) o1 a1
      (by rw [hκ']; simp) (fun x hx => sP .hMinus _ (top_side_odd _ _ _ x (by abel) hx))
    have c4t := comp _ κ hag 4 _ _ _ e4 (f w.dropLast).tEven.val cm
      (hRevStringAt (hWordOf w.dropLast true).reverse
        (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + (texV2 (fracEven w.dropLast) + (1, -2))))
      (texV1Odd (fracOdd u1) + texV2 (fracOdd u1)) ((fracOdd u1).num, -(fracOdd u1).den) (κ' 4) o4 a4
      (by rw [hκ']; simp) (fun x hx => Lm _ (top_side_even _ _ _ x (by abel) hx))
    have c5t := comp _ κ hag 5 _ _ _ e5 (f w.dropLast).tEven.val 0
      (hRevStringAt (hWordOf w.dropLast true).reverse
        (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven w.dropLast) + (texV2 (fracEven w.dropLast) + (1, -2))))
      (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven w.dropLast)) ((fracOdd u1).num, -(fracOdd u1).den)
      (κ' 5) (by rw [o4, q1]) a4 (by rw [hκ']; simp) (fun x hx => sQ .hMinus _ (top_side_even _ _ _ x (by abel) hx))
    have c2l := comp _ κ hag 2 _ _ _ e2 (f w.dropLast).tEven.val 0 (vRevStringAt (vWordOf w.dropLast true).reverse (0)) 0 0
      (κ' 2) o2 a2 (by rw [hκ']; simp) (fun x hx => sQ .vMinus _ (left_side _ true 0 x hx))
    have c1l := comp _ κ hag 1 _ _ _ e1 (f u1).tOdd.val 0
      (vRevStringAt (vWordOf u1 false).reverse (texV2 (fracEven w.dropLast))) (texV2 (fracEven w.dropLast))
      ((fracEven w.dropLast).num, -(fracEven w.dropLast).den) (κ' 1) o1 a1 (by rw [hκ']; simp)
      (fun x hx => sP .vMinus _ (left_side _ false _ x hx))
    have c0r := comp _ κ hag 0 _ _ _ e0 (f u1).tOdd.val 0
      (vStringAt (vWordOf u1 false)
        (texV1Even (fracEven w.dropLast) + texV1Even (fracEven w.dropLast) + (texV1Odd (fracOdd u1) - (1, 1))))
      (texV1Even (fracEven w.dropLast) + texV1Even (fracEven w.dropLast)) 0 (κ' 0) o0 a0 (by rw [hκ']; simp)
      (fun x hx => sP .vPlus _ (right_side_odd _ _ _ x (by abel) hx))
    have c5r := comp _ κ hag 5 _ _ _ e5 (f w.dropLast).tEven.val 0
      (vStringAt (vWordOf w.dropLast true) (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven w.dropLast) +
        (texV1Even (fracEven w.dropLast) - (1, 1))))
      (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven w.dropLast)) ((fracOdd u1).num, -(fracOdd u1).den)
      (κ' 5) (by rw [o4, q1]) a4 (by rw [hκ']; simp) (fun x hx => sQ .vPlus _ (right_side_even _ _ _ x (by abel) hx))
    obtain ⟨hbot, htop, hleft, hright⟩ := GlueRespectsStd.odd_ef_respects w u1 w.dropLast hreg hph _ _ _ _ hRP βP hNP'
      hRQ βQ hNQ' _ κ' (fun x hx => (c2b x hx).2) (fun x hx => (c3b x hx).2) (fun x hx => (c0b x hx).2)
      (fun x hx => (c1t x hx).2) (fun x hx => (c4t x hx).2) (fun x hx => (c5t x hx).2) (fun x hx => (c2l x hx).2)
      (fun x hx => (c1l x hx).2) (fun x hx => (c0r x hx).2) (fun x hx => (c5r x hx).2)
    obtain ⟨dbot, dleft, dright, dtop⟩ := GlueStringDecomp.odd_ef w u1 w.dropLast hreg hph
    refine ⟨fun x hx => ?_, hbot, htop, hleft, hright⟩
    rw [dright, dtop, dbot, dleft] at hx
    simp only [placedSites_append, List.mem_append] at hx
    rcases hx with ((((h | h) | h) | ((h | h) | h)) | (h | h)) | (h | h)
    · exact (c2b x h).1
    · exact (c3b x h).1
    · exact (c0b x h).1
    · exact (c1t x h).1
    · exact (c4t x h).1
    · exact (c5t x h).1
    · exact (c2l x h).1
    · exact (c1l x h).1
    · exact (c0r x h).1
    · exact (c5r x h).1
  · -- `W_1` odd: the `+` correction is copy `2`, the `-` one copy `5`
    have hph : phase w = 1 := by simpa [W1Odd] using hW
    obtain ⟨o0, a0, o1, a1, o2, a2, q1, o4, a4⟩ := offs_of w u1 w.dropLast hW hp hq
    simp only [hW, Bool.not_true, Bool.false_eq_true, if_true, if_false] at e2 e3 e4 e5
    obtain ⟨κ', hκ'⟩ : ∃ κ' : ℕ → ℤ, ∀ i, κ' i = κ i + (if i = 2 then cp else if i = 5 then cm else 0) :=
      ⟨_, fun i => rfl⟩
    have c0b := comp _ κ hag 0 _ _ _ e0 (f u1).tOdd.val 0 (hStringAt (hWordOf u1 false) (0)) 0 0 (κ' 0) o0 a0
      (by rw [hκ']; simp) (fun x hx => sP .hPlus _ (bot_side _ false 0 x hx))
    have c2b := comp _ κ hag 2 _ _ _ e2 (f w.dropLast).tEven.val cp
      (hStringAt (hWordOf w.dropLast true) (texV1Odd (fracOdd u1))) (texV1Odd (fracOdd u1)) 0 (κ' 2) o2 a2
      (by rw [hκ']; simp) (fun x hx => Lp _ (bot_side _ true _ x hx))
    have c3b := comp _ κ hag 3 _ _ _ e3 (f w.dropLast).tEven.val 0
      (hStringAt (hWordOf w.dropLast true) (texV1Odd (fracOdd u1) + texV1Even (fracEven w.dropLast)))
      (texV1Odd (fracOdd u1) + texV1Even (fracEven w.dropLast)) 0 (κ' 3) (by rw [o2, q1]) a2 (by rw [hκ']; simp)
      (fun x hx => sQ .hPlus _ (bot_side _ true _ x hx))
    have c4t := comp _ κ hag 4 _ _ _ e4 (f w.dropLast).tEven.val 0
      (hRevStringAt (hWordOf w.dropLast true).reverse (texV2 (fracOdd u1) + (texV2 (fracEven w.dropLast) + (1, -2))))
      (texV2 (fracOdd u1)) ((fracOdd u1).num, -(fracOdd u1).den) (κ' 4) o4 a4 (by rw [hκ']; simp)
      (fun x hx => sQ .hMinus _ (top_side_even _ _ _ x (by abel) hx))
    have c5t := comp _ κ hag 5 _ _ _ e5 (f w.dropLast).tEven.val cm
      (hRevStringAt (hWordOf w.dropLast true).reverse
        (texV2 (fracOdd u1) + texV1Even (fracEven w.dropLast) + (texV2 (fracEven w.dropLast) + (1, -2))))
      (texV2 (fracOdd u1) + texV1Even (fracEven w.dropLast)) ((fracOdd u1).num, -(fracOdd u1).den) (κ' 5)
      (by rw [o4, q1]) a4 (by rw [hκ']; simp) (fun x hx => Lm _ (top_side_even _ _ _ x (by abel) hx))
    have c1t := comp _ κ hag 1 _ _ _ e1 (f u1).tOdd.val 0
      (hRevStringAt (hWordOf u1 false).reverse (texV1Even (fracEven w.dropLast) + texV1Even (fracEven w.dropLast) +
        texV2 (fracEven w.dropLast) + (texV2 (fracOdd u1) + (1, -2))))
      (texV1Even (fracEven w.dropLast) + texV1Even (fracEven w.dropLast) + texV2 (fracEven w.dropLast))
      ((fracEven w.dropLast).num, -(fracEven w.dropLast).den) (κ' 1) o1 a1 (by rw [hκ']; simp)
      (fun x hx => sP .hMinus _ (top_side_odd _ _ _ x (by abel) hx))
    have c0l := comp _ κ hag 0 _ _ _ e0 (f u1).tOdd.val 0 (vRevStringAt (vWordOf u1 false).reverse (0)) 0 0 (κ' 0) o0 a0
      (by rw [hκ']; simp) (fun x hx => sP .vMinus _ (left_side _ false 0 x hx))
    have c4l := comp _ κ hag 4 _ _ _ e4 (f w.dropLast).tEven.val 0
      (vRevStringAt (vWordOf w.dropLast true).reverse (texV2 (fracOdd u1))) (texV2 (fracOdd u1))
      ((fracOdd u1).num, -(fracOdd u1).den) (κ' 4) o4 a4 (by rw [hκ']; simp)
      (fun x hx => sQ .vMinus _ (left_side _ true _ x hx))
    have c3r := comp _ κ hag 3 _ _ _ e3 (f w.dropLast).tEven.val 0
      (vStringAt (vWordOf w.dropLast true) (texV1Odd (fracOdd u1) + texV1Even (fracEven w.dropLast) +
        (texV1Even (fracEven w.dropLast) - (1, 1))))
      (texV1Odd (fracOdd u1) + texV1Even (fracEven w.dropLast)) 0 (κ' 3) (by rw [o2, q1]) a2 (by rw [hκ']; simp)
      (fun x hx => sQ .vPlus _ (right_side_even _ _ _ x (by abel) hx))
    have c1r := comp _ κ hag 1 _ _ _ e1 (f u1).tOdd.val 0
      (vStringAt (vWordOf u1 false) (texV1Even (fracEven w.dropLast) + texV1Even (fracEven w.dropLast) +
        texV2 (fracEven w.dropLast) + (texV1Odd (fracOdd u1) - (1, 1))))
      (texV1Even (fracEven w.dropLast) + texV1Even (fracEven w.dropLast) + texV2 (fracEven w.dropLast))
      ((fracEven w.dropLast).num, -(fracEven w.dropLast).den) (κ' 1) o1 a1 (by rw [hκ']; simp)
      (fun x hx => sP .vPlus _ (right_side_odd _ _ _ x (by abel) hx))
    obtain ⟨hbot, htop, hleft, hright⟩ := GlueRespectsStd.odd_of_respects w u1 w.dropLast hreg hph _ _ _ _ hRP βP hNP'
      hRQ βQ hNQ' _ κ' (fun x hx => (c0b x hx).2) (fun x hx => (c2b x hx).2) (fun x hx => (c3b x hx).2)
      (fun x hx => (c4t x hx).2) (fun x hx => (c5t x hx).2) (fun x hx => (c1t x hx).2) (fun x hx => (c0l x hx).2)
      (fun x hx => (c4l x hx).2) (fun x hx => (c3r x hx).2) (fun x hx => (c1r x hx).2)
    obtain ⟨dbot, dleft, dright, dtop⟩ := GlueStringDecomp.odd_of w u1 w.dropLast hreg hph
    refine ⟨fun x hx => ?_, hbot, htop, hleft, hright⟩
    rw [dright, dtop, dbot, dleft] at hx
    simp only [placedSites_append, List.mem_append] at hx
    rcases hx with ((((h | h) | h) | ((h | h) | h)) | (h | h)) | (h | h)
    · exact (c0b x h).1
    · exact (c2b x h).1
    · exact (c3b x h).1
    · exact (c4t x h).1
    · exact (c5t x h).1
    · exact (c1t x h).1
    · exact (c0l x h).1
    · exact (c4l x h).1
    · exact (c3r x h).1
    · exact (c1r x h).1

end FLatticePaper.Tiles.CorrectedRespectsOdd
