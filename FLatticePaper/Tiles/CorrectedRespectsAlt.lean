import FLatticePaper.Tiles.CorrectedRespectsEven
import FLatticePaper.Tiles.AltGlueRespectsPaper

/-! # The half strings of the corrected alternate children

Item (a) of `lemma:tile-odometer-existence` for the alternate tile odometers at the corrected alternate children: after a `3` the
glued even alternate tile odometer respects its half horizontal strings, and after a `2` the glued odd alternate one its half
vertical strings. The half strings are the two-block strings of the uncorrected case (`AltGlueRespects`, as in
`AltGlueRespectsPaper.altGlueRespectsInput_paper`); after a `3` the blocks of the copies `0` and `3` are the elongated `+` and `-`
even L-corrections of the prefix, on their bottom and top sides, and after a `2` the blocks of the copies `1` and `2` are the
elongated `-` and `+` odd L-corrections, on their vertical sides (`printedEvenSides`, `paperLSides`); there they agree with the
register's tile odometer up to a constant (the L part of the joint family at the prefix). -/

namespace FLatticePaper.Tiles.CorrectedRespectsAlt

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.SurgicalDict (altShifts)
open FLatticePaper.Tiles.SurgicalAlt (altP0Coeff altQ0Coeff altRevVAnchor altFwdHAnchor)
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo RespectsAnchored)
open FLatticePaper.Tiles.SiteStrings (hWordOf vWordOf)
open FLatticePaper.Tiles.StandardClause (fracOdd fracEven)
open FLatticePaper.Tiles.JointGlue (PiecesAgree gluedOdo)
open FLatticePaper.Tiles.JointInduction (GoodBelow)
open FLatticePaper.Tiles.WeakStepPaper (paperS)
open FLatticePaper.Tiles.AltGlueRespectsPaper (block_vals in_h in_vRev in_hRev in_v)
open FLatticePaper.Tiles.CorrectedRespectsOdd (bot_side left_side top_side_even right_side_odd)

/-- `AltGlueRespectsPaper.block_vals` for a block of an L-correction that agrees with the register's odometer `Q` up to `c` on the
block. -/
theorem block_vals_L (o L Q : PartialOdometer) (off aff : Site) (b c : ℤ)
    (h : ∀ x ∈ L.dom.image (· + off), x ∈ o.dom ∧ o.val x = L.val (x - off) + dotS aff x + b)
    (off' aff' : Site) (ho : off = off') (ha : aff = aff') (ts : List (ZTile × GInt))
    (hin : ∀ x ∈ placedSites ts, x - off' ∈ L.dom ∧ L.val (x - off') = Q.val (x - off') + c) :
    ∀ x ∈ placedSites ts, o.val x = GlueRespectsStd.pl Q.val off' aff' (b + c) x := by
  subst ho ha
  intro x hx
  obtain ⟨h1, h2⟩ := hin x hx
  rw [(h x (Finset.mem_image.2 ⟨x - off, h1, sub_add_cancel _ _⟩)).2, h2]
  simp only [GlueRespectsStd.pl, dotS]
  ring

/-- **The half vertical strings of the corrected odd alternate child**, after a `2`. -/
theorem corrected_aOP (D : JointData) (hS : D.S = paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides) (f : Word → JSlice) (w : Word) (hg : GoodBelow D f w.length)
    (hc2 : CorrectedAfterTwo w) (κ : ℕ → ℤ) (hag : PiecesAgree (TileStepAssembly.aOP D f w) κ) :
    SurgicalAlt.RespectsHalfV (altRevVAnchor D.anc w) (vWordOf w false) (gluedOdo (TileStepAssembly.aOP D f w) κ).val := by
  obtain ⟨hw, h2⟩ := hc2
  have hR := JointGlue.respectsPieces_glued _ κ (JointRot.tileAltOddPieces_covered' _ _ _ _ _ _ _) hag
  generalize gluedOdo (TileStepAssembly.aOP D f w) κ = o at hR ⊢
  obtain ⟨u1, u2, hreg⟩ := WeakStepAssembly.regsAt_nonbase w hw
  have hl1 : u1.length < w.length := JointInduction.regsAt_lt w u1 (Or.inl (by rw [hreg]))
  have hl2 : u2.length < w.length := JointInduction.regsAt_lt w u2 (Or.inr (by rw [hreg]))
  have hb1 := JointRot.below_of_lt f w u1 hl1
  have hb2 := JointRot.below_of_lt f w u2 hl2
  obtain ⟨hS1, -⟩ := hg u1 hl1
  obtain ⟨hS2, -⟩ := hg u2 hl2
  have hRP := (WeakStepAssembly.slice_respects D f u1 hS1).1
  have hRQ := (WeakStepAssembly.slice_respects D f u2 hS2).2
  obtain ⟨⟨βP, hzP⟩, -⟩ := TileSlopeZeroPaper.tileSlopeZero_paper D hS hA f w.length hg u1 hl1
  obtain ⟨-, ⟨βQ, hzQ⟩⟩ := TileSlopeZeroPaper.tileSlopeZero_paper D hS hA f w.length hg u2 hl2
  have hNP := GlueRespectsAll.normal_of _ βP hzP
  have hNQ := GlueRespectsAll.normal_of _ βQ hzQ
  have RP := GlueRegister.regData_odd u1 _ _ hRP βP hNP
  have RQ := GlueRegister.regData_even u2 _ _ hRQ βQ hNQ
  have hp : (parentsAt w).odd = fracOdd u1 := (WeakStepAssembly.regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (WeakStepAssembly.regsAt_parents w).2 u2 (by rw [hreg])
  have hc0 : D.anc.cHat w false = 0 := (hAnc w).2
  have hc1 : D.anc.cHat w true = 0 := (hAnc w).1
  have hvd : w = w.dropLast ++ [Digit.two] := SameParentAlt.eq_snoc_of_getLast w Digit.two h2
  have hu1 : u1 = w.dropLast := by
    have := ConnectedAltL.regs_pre_fst w.dropLast Digit.two (by decide)
    rw [← hvd, hreg] at this
    exact Option.some.inj this
  have hdef : OddLDefined u1 := by rw [hu1]; exact JointRot.oddLDefined_dropLast hw h2
  have hLp := ((hg u1 hl1).1.2.2.2).1 true true hdef
  have hLm := ((hg u1 hl1).1.2.2.2).1 false true hdef
  rw [hlS] at hLp hLm
  obtain ⟨-, cp, hcp⟩ := hLp.2
  obtain ⟨-, cm, hcm⟩ := hLm.2
  have hWd : W1Odd u1 = W1Odd w := by
    rw [hu1]
    conv_rhs => rw [hvd]
    simp [W1Odd, JointRot.phase_snoc_two]
  have Lo : ∀ (b : Bool) (s : Side), s = (if W1Odd w == b then Side.vPlus else Side.vMinus) →
      ∀ y ∈ placedSites (sideString (hWordOf u1 false) (vWordOf u1 false) 0 s),
      y ∈ ((f u1).lOdd b true).dom ∧ ((f u1).lOdd b true).val y = (f u1).tOdd.val y + (if b then cp else cm) := by
    intro b s hs y hy
    cases b
    · obtain ⟨h1, -, h3⟩ := hcm s (by simp [paperLSides, hWd, hs]) y hy
      exact ⟨h1, h3⟩
    · obtain ⟨h1, -, h3⟩ := hcp s (by simp [paperLSides, hWd, hs]) y hy
      exact ⟨h1, h3⟩
  have m_dsP1Plus_2 : stdPiece ((f u1).lOdd false true) (altOff w (altP0Coeff (W1Odd w) .dsP1Plus) + (altShifts (W1Odd w) (vP2 w) (vQ1 w)).1) (altAff w (altP0Coeff (W1Odd w) .dsP1Plus) + aP2 w) ∈ tileAltOddPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lOdd) w := by
    simp [tileAltOddPieces, hreg, regOdo, h2, ← hu1, hb1, hb2]
  obtain ⟨b_dsP1Plus_2, h_dsP1Plus_2⟩ := WeakAltNode.std_at hR m_dsP1Plus_2
  have m_dsP1Minus_1 : stdPiece ((f u1).lOdd true true) (altOff w (altP0Coeff (W1Odd w) .dsP1Minus)) (altAff w (altP0Coeff (W1Odd w) .dsP1Minus)) ∈ tileAltOddPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lOdd) w := by
    simp [tileAltOddPieces, hreg, regOdo, h2, ← hu1, hb1, hb2]
  obtain ⟨b_dsP1Minus_1, h_dsP1Minus_1⟩ := WeakAltNode.std_at hR m_dsP1Minus_1
  have m_q1Plus : stdPiece (f u2).tEven (altOff w (altP0Coeff (W1Odd w) .q1Plus)) (altAff w (altP0Coeff (W1Odd w) .q1Plus)) ∈ tileAltOddPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lOdd) w := by
    simp [tileAltOddPieces, hreg, regOdo, h2, ← hu1, hb1, hb2]
  obtain ⟨b_q1Plus, h_q1Plus⟩ := WeakAltNode.std_at hR m_q1Plus
  have m_q1Minus : stdPiece (f u2).tEven (altOff w (altP0Coeff (W1Odd w) .q1Minus)) (altAff w (altP0Coeff (W1Odd w) .q1Minus)) ∈ tileAltOddPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lOdd) w := by
    simp [tileAltOddPieces, hreg, regOdo, h2, ← hu1, hb1, hb2]
  obtain ⟨b_q1Minus, h_q1Minus⟩ := WeakAltNode.std_at hR m_q1Minus
  by_cases hph : phase w = 1
  · have hW : W1Odd w = true := by simp [W1Odd, hph]
    have Rv := AltGlueRespects.oddAlt_v_of w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ o.val b_q1Plus _
      (block_vals o (f u2).tEven _ _ b_q1Plus h_q1Plus _ _ (by rw [hW]; ext <;> (simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, vP1, vP2, vQ1, vQ2, hp, hq]; try ring))
        (by rw [hW]; ext <;> (simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altP0Coeff, hp, hq]; try ring)) _ (in_v hRQ RQ _))
      (block_vals_L o ((f u1).lOdd true true) (f u1).tOdd _ _ b_dsP1Minus_1 _ h_dsP1Minus_1 _ _ (by rw [hW]; ext <;> (simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, vP1, vP2, vQ1, vQ2, hp, hq]; try ring))
        (by rw [hW]; ext <;> (simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altP0Coeff, hp, hq]; try ring)) _ (fun x hx => Lo true .vPlus (by simp [hW]) _ (right_side_odd _ _ _ x rfl hx)))
    have Rr := AltGlueRespects.oddAlt_vRev_of w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ o.val _ b_q1Minus
      (block_vals_L o ((f u1).lOdd false true) (f u1).tOdd _ _ b_dsP1Plus_2 _ h_dsP1Plus_2 _ _ (by rw [hW]; ext <;> (simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, altShifts, vP1, vP2, vQ1, vQ2, hp, hq]; try ring))
        (by rw [hW]; ext <;> (simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altP0Coeff, aP2, offsetA, hp, hq]; try ring)) _ (fun x hx => Lo false .vMinus (by simp [hW]) _ (left_side _ false _ x hx)))
      (block_vals o (f u2).tEven _ _ b_q1Minus h_q1Minus _ _ (by rw [hW]; ext <;> (simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, vP1, vP2, vQ1, vQ2, hp, hq]; try ring))
        (by rw [hW]; ext <;> (simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altP0Coeff, hp, hq]; try ring)) _ (in_vRev hRQ _))
    have ea : altRevVAnchor D.anc w = 0 + (texV2 (fracOdd u1) + -texV1Even (fracEven u2)) := by
      simp only [altRevVAnchor, hc0, SurgicalAlt.altOffsetS, hph, beq_self_eq_true, if_true]
      ext <;> (simp [hp, hq]; try ring)
    exact ⟨by rw [ea]; exact Rr, _, Rv⟩
  · have hW : W1Odd w = false := by simp [W1Odd, hph]
    have Rv := AltGlueRespects.oddAlt_v_ef w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ o.val _ b_q1Minus
      (block_vals_L o ((f u1).lOdd false true) (f u1).tOdd _ _ b_dsP1Plus_2 _ h_dsP1Plus_2 _ _ (by rw [hW]; ext <;> (simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, altShifts, vP1, vP2, vQ1, vQ2, hp, hq]; try ring))
        (by rw [hW]; ext <;> (simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altP0Coeff, aP2, offsetA, hp, hq]; try ring)) _ (fun x hx => Lo false .vPlus (by simp [hW]) _ (right_side_odd _ _ _ x rfl hx)))
      (block_vals o (f u2).tEven _ _ b_q1Minus h_q1Minus _ _ (by rw [hW]; ext <;> (simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, vP1, vP2, vQ1, vQ2, hp, hq]; try ring))
        (by rw [hW]; ext <;> (simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altP0Coeff, hp, hq]; try ring)) _ (in_v hRQ RQ _))
    have Rr := AltGlueRespects.oddAlt_vRev_ef w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ o.val b_q1Plus _
      (block_vals o (f u2).tEven _ _ b_q1Plus h_q1Plus _ _ (by rw [hW]; ext <;> (simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, vP1, vP2, vQ1, vQ2, hp, hq]; try ring))
        (by rw [hW]; ext <;> (simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altP0Coeff, hp, hq]; try ring)) _ (in_vRev hRQ _))
      (block_vals_L o ((f u1).lOdd true true) (f u1).tOdd _ _ b_dsP1Minus_1 _ h_dsP1Minus_1 _ _ (by rw [hW]; ext <;> (simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, vP1, vP2, vQ1, vQ2, hp, hq]; try ring))
        (by rw [hW]; ext <;> (simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altP0Coeff, hp, hq]; try ring)) _ (fun x hx => Lo true .vMinus (by simp [hW]) _ (left_side _ false _ x hx)))
    have ea : altRevVAnchor D.anc w = 0 := by
      simp only [altRevVAnchor, hc0, SurgicalAlt.altOffsetS]
      ext <;> simp [hph]
    exact ⟨by rw [ea]; exact Rr, _, Rv⟩

/-- **The half horizontal strings of the corrected even alternate child**, after a `3`. -/
theorem corrected_aEP (D : JointData) (hS : D.S = paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides) (f : Word → JSlice) (w : Word) (hg : GoodBelow D f w.length)
    (hc3 : CorrectedAfterThree w) (κ : ℕ → ℤ) (hag : PiecesAgree (TileStepAssembly.aEP D f w) κ) :
    SurgicalAlt.RespectsHalfH (altFwdHAnchor D.anc w) (hWordOf w true) (gluedOdo (TileStepAssembly.aEP D f w) κ).val := by
  obtain ⟨hw, h3⟩ := hc3
  have hR := JointGlue.respectsPieces_glued _ κ (JointRot.tileAltEvenPieces_covered' _ _ _ _ _ _ _) hag
  generalize gluedOdo (TileStepAssembly.aEP D f w) κ = o at hR ⊢
  obtain ⟨u1, u2, hreg⟩ := WeakStepAssembly.regsAt_nonbase w hw
  have hl1 : u1.length < w.length := JointInduction.regsAt_lt w u1 (Or.inl (by rw [hreg]))
  have hl2 : u2.length < w.length := JointInduction.regsAt_lt w u2 (Or.inr (by rw [hreg]))
  have hb1 := JointRot.below_of_lt f w u1 hl1
  have hb2 := JointRot.below_of_lt f w u2 hl2
  obtain ⟨hS1, -⟩ := hg u1 hl1
  obtain ⟨hS2, -⟩ := hg u2 hl2
  have hRP := (WeakStepAssembly.slice_respects D f u1 hS1).1
  have hRQ := (WeakStepAssembly.slice_respects D f u2 hS2).2
  obtain ⟨⟨βP, hzP⟩, -⟩ := TileSlopeZeroPaper.tileSlopeZero_paper D hS hA f w.length hg u1 hl1
  obtain ⟨-, ⟨βQ, hzQ⟩⟩ := TileSlopeZeroPaper.tileSlopeZero_paper D hS hA f w.length hg u2 hl2
  have hNP := GlueRespectsAll.normal_of _ βP hzP
  have hNQ := GlueRespectsAll.normal_of _ βQ hzQ
  have RP := GlueRegister.regData_odd u1 _ _ hRP βP hNP
  have RQ := GlueRegister.regData_even u2 _ _ hRQ βQ hNQ
  have hp : (parentsAt w).odd = fracOdd u1 := (WeakStepAssembly.regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (WeakStepAssembly.regsAt_parents w).2 u2 (by rw [hreg])
  have hc0 : D.anc.cHat w false = 0 := (hAnc w).2
  have hc1 : D.anc.cHat w true = 0 := (hAnc w).1
  have hvd : w = w.dropLast ++ [Digit.three] := SameParentAlt.eq_snoc_of_getLast w Digit.three h3
  have hu2 : u2 = w.dropLast := by
    have := ConnectedAltL.regs_pre_snd w.dropLast Digit.three (by decide)
    rw [← hvd, hreg] at this
    exact Option.some.inj this
  have hdef : EvenLDefined u2 := by rw [hu2]; exact JointRot.evenLDefined_dropLast hw h3
  have hLp := ((hg u2 hl2).1.2.2.2).2 true true hdef
  have hLm := ((hg u2 hl2).1.2.2.2).2 false true hdef
  rw [hlS] at hLp hLm
  obtain ⟨-, cp, hcp⟩ := hLp.2
  obtain ⟨-, cm, hcm⟩ := hLm.2
  have Le : ∀ (b : Bool) (s : Side), s = (if b then Side.hPlus else Side.hMinus) →
      ∀ y ∈ placedSites (sideString (hWordOf u2 true) (vWordOf u2 true) 0 s),
      y ∈ ((f u2).lEven b true).dom ∧ ((f u2).lEven b true).val y = (f u2).tEven.val y + (if b then cp else cm) := by
    intro b s hs y hy
    cases b
    · obtain ⟨h1, -, h4⟩ := hcm s (by cases W1Odd u2 <;> simp [paperLSides, printedEvenSides, hs]) y hy
      exact ⟨h1, h4⟩
    · obtain ⟨h1, -, h4⟩ := hcp s (by cases W1Odd u2 <;> simp [paperLSides, printedEvenSides, hs]) y hy
      exact ⟨h1, h4⟩
  have m_dsQ1Plus_1 : stdPiece ((f u2).lEven true true) (altOff w (altQ0Coeff (W1Odd w) .dsQ1Plus)) (altAff w (altQ0Coeff (W1Odd w) .dsQ1Plus)) ∈ tileAltEvenPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lEven) w := by
    simp [tileAltEvenPieces, hreg, regOdo, h3, ← hu2, hb1, hb2]
  obtain ⟨b_dsQ1Plus_1, h_dsQ1Plus_1⟩ := WeakAltNode.std_at hR m_dsQ1Plus_1
  have m_dsQ1Minus_2 : stdPiece ((f u2).lEven false true) (altOff w (altQ0Coeff (W1Odd w) .dsQ1Minus) + (altShifts (W1Odd w) (vP2 w) (vQ1 w)).2) (altAff w (altQ0Coeff (W1Odd w) .dsQ1Minus) + aP2 w) ∈ tileAltEvenPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lEven) w := by
    simp [tileAltEvenPieces, hreg, regOdo, h3, ← hu2, hb1, hb2]
  obtain ⟨b_dsQ1Minus_2, h_dsQ1Minus_2⟩ := WeakAltNode.std_at hR m_dsQ1Minus_2
  have m_p1Plus : stdPiece (f u1).tOdd (altOff w (altQ0Coeff (W1Odd w) .p1Plus)) (altAff w (altQ0Coeff (W1Odd w) .p1Plus)) ∈ tileAltEvenPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lEven) w := by
    simp [tileAltEvenPieces, hreg, regOdo, h3, ← hu2, hb1, hb2]
  obtain ⟨b_p1Plus, h_p1Plus⟩ := WeakAltNode.std_at hR m_p1Plus
  have m_p1Minus : stdPiece (f u1).tOdd (altOff w (altQ0Coeff (W1Odd w) .p1Minus)) (altAff w (altQ0Coeff (W1Odd w) .p1Minus)) ∈ tileAltEvenPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lEven) w := by
    simp [tileAltEvenPieces, hreg, regOdo, h3, ← hu2, hb1, hb2]
  obtain ⟨b_p1Minus, h_p1Minus⟩ := WeakAltNode.std_at hR m_p1Minus
  have ea : altFwdHAnchor D.anc w = 0 := hc1
  rw [ea]
  by_cases hph : phase w = 1
  · have hW : W1Odd w = true := by simp [W1Odd, hph]
    have Rh := AltGlueRespects.evenAlt_h_of w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ o.val b_p1Plus _
      (block_vals o (f u1).tOdd _ _ b_p1Plus h_p1Plus _ _ (by rw [hW]; ext <;> (simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, vP1, vP2, vQ1, vQ2, hp, hq]; try ring))
        (by rw [hW]; ext <;> (simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altQ0Coeff, hp, hq]; try ring)) _ (in_h hRP _))
      (block_vals_L o ((f u2).lEven true true) (f u2).tEven _ _ b_dsQ1Plus_1 _ h_dsQ1Plus_1 _ _ (by rw [hW]; ext <;> (simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, vP1, vP2, vQ1, vQ2, hp, hq]; try ring))
        (by rw [hW]; ext <;> (simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altQ0Coeff, hp, hq]; try ring)) _ (fun x hx => Le true .hPlus rfl _ (bot_side _ true _ x hx)))
    have Rr := AltGlueRespects.evenAlt_hRev_of w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ o.val _ b_p1Minus
      (block_vals_L o ((f u2).lEven false true) (f u2).tEven _ _ b_dsQ1Minus_2 _ h_dsQ1Minus_2 _ _ (by rw [hW]; ext <;> (simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, altShifts, vP1, vP2, vQ1, vQ2, hp, hq]; try ring))
        (by rw [hW]; ext <;> (simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altQ0Coeff, aP2, offsetA, hp, hq]; try ring)) _ (fun x hx => Le false .hMinus rfl _ (top_side_even _ _ _ x rfl hx)))
      (block_vals o (f u1).tOdd _ _ b_p1Minus h_p1Minus _ _ (by rw [hW]; ext <;> (simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, vP1, vP2, vQ1, vQ2, hp, hq]; try ring))
        (by rw [hW]; ext <;> (simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altQ0Coeff, hp, hq]; try ring)) _ (in_hRev hRP RP _))
    exact ⟨Rh, _, Rr⟩
  · have hW : W1Odd w = false := by simp [W1Odd, hph]
    have Rh := AltGlueRespects.evenAlt_h_ef w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ o.val _ b_p1Plus
      (block_vals_L o ((f u2).lEven true true) (f u2).tEven _ _ b_dsQ1Plus_1 _ h_dsQ1Plus_1 _ _ (by rw [hW]; ext <;> (simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, vP1, vP2, vQ1, vQ2, hp, hq]; try ring))
        (by rw [hW]; ext <;> (simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altQ0Coeff, hp, hq]; try ring)) _ (fun x hx => Le true .hPlus rfl _ (bot_side _ true _ x hx)))
      (block_vals o (f u1).tOdd _ _ b_p1Plus h_p1Plus _ _ (by rw [hW]; ext <;> (simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, vP1, vP2, vQ1, vQ2, hp, hq]; try ring))
        (by rw [hW]; ext <;> (simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altQ0Coeff, hp, hq]; try ring)) _ (in_h hRP _))
    have Rr := AltGlueRespects.evenAlt_hRev_ef w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ o.val b_p1Minus _
      (block_vals o (f u1).tOdd _ _ b_p1Minus h_p1Minus _ _ (by rw [hW]; ext <;> (simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, vP1, vP2, vQ1, vQ2, hp, hq]; try ring))
        (by rw [hW]; ext <;> (simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altQ0Coeff, hp, hq]; try ring)) _ (in_hRev hRP RP _))
      (block_vals_L o ((f u2).lEven false true) (f u2).tEven _ _ b_dsQ1Minus_2 _ h_dsQ1Minus_2 _ _ (by rw [hW]; ext <;> (simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, altShifts, vP1, vP2, vQ1, vQ2, hp, hq]; try ring))
        (by rw [hW]; ext <;> (simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altQ0Coeff, aP2, offsetA, hp, hq]; try ring)) _ (fun x hx => Le false .hMinus rfl _ (top_side_even _ _ _ x rfl hx)))
    exact ⟨Rh, _, Rr⟩


/-- **`CorrectedRespectsInput` for the paper data**: item (a) of `lemma:tile-odometer-existence` at the corrected children, for
the standard tile odometers (`CorrectedRespectsOdd`, `CorrectedRespectsEven`) and the alternate ones (`corrected_aEP`,
`corrected_aOP`). -/
theorem correctedRespects_paper (D : JointData) (hS : D.S = paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides) : TileStepAssembly.CorrectedRespectsInput D :=
  fun f w hg => ⟨fun hc κ κ' h1 h2 => ⟨CorrectedRespectsOdd.corrected_tOP D hS hA hlS f w hg hc κ h1,
      corrected_aEP D hS hA hAnc hlS f w hg hc κ' h2⟩,
    fun hc κ κ' h1 h2 => ⟨CorrectedRespectsEven.corrected_tEP D hS hA hlS f w hg hc κ h1,
      corrected_aOP D hS hA hAnc hlS f w hg hc κ' h2⟩⟩

end FLatticePaper.Tiles.CorrectedRespectsAlt
