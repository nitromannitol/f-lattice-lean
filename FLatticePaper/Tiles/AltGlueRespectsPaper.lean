import FLatticePaper.Tiles.AltGlueRespects
import FLatticePaper.Tiles.WeakAltStepAssembly
import FLatticePaper.Tiles.WeakAltNode
import FLatticePaper.Tiles.TileSlopeZeroPaper
import FLatticePaper.Tiles.GlueRespectsAll
import FLatticePaper.Tiles.AltItem3

/-! # `AltGlueRespectsInput` for the paper data

At an uncorrected alternate child the glued weak alternate respects the full alternate decomposition, so on each block of its
half strings (`AltGlueRespects`) it is the placed register with the constant of its copy; the registers are normalised with slope
zero on their first tile (`TileSlopeZeroPaper`), and the anchors of the data are `c(T̂) = 0` (`PaperAltAnc`). -/

namespace FLatticePaper.Tiles.AltGlueRespectsPaper

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.SurgicalDict (altShifts)
open FLatticePaper.Tiles.SurgicalAlt (altP0Coeff altQ0Coeff altRevVAnchor altFwdHAnchor)
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo RespectsAnchored)
open FLatticePaper.Tiles.SiteStrings (hWordOf vWordOf)
open FLatticePaper.Tiles.StandardClause (fracOdd fracEven)
open FLatticePaper.Tiles.WeakAltStepAssembly (AltGlueRespectsInput)

/-- A block inside a copy carries the value of the copy. -/
theorem block_vals (o P : PartialOdometer) (off aff : Site) (b : ℤ)
    (h : ∀ x ∈ P.dom.image (· + off), x ∈ o.dom ∧ o.val x = P.val (x - off) + dotS aff x + b)
    (off' aff' : Site) (ho : off = off') (ha : aff = aff') (ts : List (ZTile × GInt))
    (hin : ∀ x ∈ placedSites ts, x - off' ∈ P.dom) :
    ∀ x ∈ placedSites ts, o.val x = GlueRespectsStd.pl P.val off' aff' b x := by
  subst ho ha
  intro x hx
  rw [(h x (Finset.mem_image.2 ⟨x - off, hin x hx, sub_add_cancel _ _⟩)).2]
  simp only [GlueRespectsStd.pl, dotS]
  ring

theorem in_h {T : Finset GInt} {wh wv : BinaryWord} {S : GInt → ℤ} (hR : RespectsAnchored T wh wv S) (off : GInt) :
    ∀ x ∈ placedSites (hStringAt wh off), x - off ∈ T := by
  intro x hx
  rw [show off = 0 + off from (zero_add off).symm, ← GlueChain.hStringAt_shift, AltItem3.mem_placedSites_map] at hx
  exact hR.1 _ (by simp only [GlueRespectsAll.ps_append, List.mem_append]; exact Or.inl (Or.inl (Or.inl hx)))

theorem in_vRev {T : Finset GInt} {wh wv : BinaryWord} {S : GInt → ℤ} (hR : RespectsAnchored T wh wv S) (off : GInt) :
    ∀ x ∈ placedSites (vRevStringAt wv.reverse off), x - off ∈ T := by
  intro x hx
  rw [show off = 0 + off from (zero_add off).symm, ← GlueChain.vRevStringAt_shift, AltItem3.mem_placedSites_map] at hx
  exact hR.1 _ (by simp only [GlueRespectsAll.ps_append, List.mem_append]; exact Or.inl (Or.inr hx))

theorem in_hRev {T : Finset GInt} {wh wv : BinaryWord} {S : GInt → ℤ} (hR : RespectsAnchored T wh wv S)
    {X Y : GInt} {n d : ℤ} (R : GlueRegister.RegData wh wv S X Y n d) (off : GInt) :
    ∀ x ∈ placedSites (hRevStringAt wh.reverse (Y + (1, -2) + off)), x - off ∈ T := by
  intro x hx
  rw [← R.pY, ← GlueChain.hRevStringAt_shift, AltItem3.mem_placedSites_map] at hx
  exact hR.1 _ (by simp only [GlueRespectsAll.ps_append, List.mem_append]; exact Or.inl (Or.inl (Or.inr hx)))

theorem in_v {T : Finset GInt} {wh wv : BinaryWord} {S : GInt → ℤ} (hR : RespectsAnchored T wh wv S)
    {X Y : GInt} {n d : ℤ} (R : GlueRegister.RegData wh wv S X Y n d) (off : GInt) :
    ∀ x ∈ placedSites (vStringAt wv (X - (1, 1) + off)), x - off ∈ T := by
  intro x hx
  rw [← R.pX, ← GlueChain.vStringAt_shift, AltItem3.mem_placedSites_map] at hx
  exact hR.1 _ (by simp only [GlueRespectsAll.ps_append, List.mem_append]; exact Or.inr hx)

/-- **`AltGlueRespectsInput` for the paper data.** -/
theorem altGlueRespectsInput_paper (D : JointData) : AltGlueRespectsInput D := by
  intro hS hA hAB hAnc hlS f w o hg hw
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
  refine ⟨fun hc2 _ hR => ?_, fun hc3 _ hR => ?_⟩
  · have hc : w.getLast? ≠ some Digit.two := fun h => hc2 ⟨hw, h⟩
    have m_dsP1Plus_2 : stdPiece (f u1).tOdd (altOff w (altP0Coeff (W1Odd w) .dsP1Plus) + (altShifts (W1Odd w) (vP2 w) (vQ1 w)).1) (altAff w (altP0Coeff (W1Odd w) .dsP1Plus) + aP2 w) ∈ tileAltOddPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lOdd) w := by
      simp [tileAltOddPieces, hreg, regOdo, hc, hb1, hb2]
    obtain ⟨b_dsP1Plus_2, h_dsP1Plus_2⟩ := WeakAltNode.std_at hR m_dsP1Plus_2
    have m_dsP1Minus_1 : stdPiece (f u1).tOdd (altOff w (altP0Coeff (W1Odd w) .dsP1Minus)) (altAff w (altP0Coeff (W1Odd w) .dsP1Minus)) ∈ tileAltOddPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lOdd) w := by
      simp [tileAltOddPieces, hreg, regOdo, hc, hb1, hb2]
    obtain ⟨b_dsP1Minus_1, h_dsP1Minus_1⟩ := WeakAltNode.std_at hR m_dsP1Minus_1
    have m_q1Plus : stdPiece (f u2).tEven (altOff w (altP0Coeff (W1Odd w) .q1Plus)) (altAff w (altP0Coeff (W1Odd w) .q1Plus)) ∈ tileAltOddPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lOdd) w := by
      simp [tileAltOddPieces, hreg, regOdo, hc, hb1, hb2]
    obtain ⟨b_q1Plus, h_q1Plus⟩ := WeakAltNode.std_at hR m_q1Plus
    have m_q1Minus : stdPiece (f u2).tEven (altOff w (altP0Coeff (W1Odd w) .q1Minus)) (altAff w (altP0Coeff (W1Odd w) .q1Minus)) ∈ tileAltOddPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lOdd) w := by
      simp [tileAltOddPieces, hreg, regOdo, hc, hb1, hb2]
    obtain ⟨b_q1Minus, h_q1Minus⟩ := WeakAltNode.std_at hR m_q1Minus
    by_cases hph : phase w = 1
    · have hW : W1Odd w = true := by simp [W1Odd, hph]
      have Rv := AltGlueRespects.oddAlt_v_of w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ o.val b_q1Plus b_dsP1Minus_1
        (block_vals o (f u2).tEven _ _ b_q1Plus h_q1Plus _ _ (by rw [hW]; ext <;> (simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, vP1, vP2, vQ1, vQ2, hp, hq]; try ring))
          (by rw [hW]; ext <;> (simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altP0Coeff, hp, hq]; try ring)) _ (in_v hRQ RQ _))
        (block_vals o (f u1).tOdd _ _ b_dsP1Minus_1 h_dsP1Minus_1 _ _ (by rw [hW]; ext <;> (simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, vP1, vP2, vQ1, vQ2, hp, hq]; try ring))
          (by rw [hW]; ext <;> (simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altP0Coeff, hp, hq]; try ring)) _ (in_v hRP RP _))
      have Rr := AltGlueRespects.oddAlt_vRev_of w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ o.val b_dsP1Plus_2 b_q1Minus
        (block_vals o (f u1).tOdd _ _ b_dsP1Plus_2 h_dsP1Plus_2 _ _ (by rw [hW]; ext <;> (simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, altShifts, vP1, vP2, vQ1, vQ2, hp, hq]; try ring))
          (by rw [hW]; ext <;> (simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altP0Coeff, aP2, offsetA, hp, hq]; try ring)) _ (in_vRev hRP _))
        (block_vals o (f u2).tEven _ _ b_q1Minus h_q1Minus _ _ (by rw [hW]; ext <;> (simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, vP1, vP2, vQ1, vQ2, hp, hq]; try ring))
          (by rw [hW]; ext <;> (simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altP0Coeff, hp, hq]; try ring)) _ (in_vRev hRQ _))
      have ea : altRevVAnchor D.anc w = 0 + (texV2 (fracOdd u1) + -texV1Even (fracEven u2)) := by
        simp only [altRevVAnchor, hc0, SurgicalAlt.altOffsetS, hph, beq_self_eq_true, if_true]
        ext <;> (simp [hp, hq]; try ring)
      exact ⟨by rw [ea]; exact Rr, _, Rv⟩
    · have hW : W1Odd w = false := by simp [W1Odd, hph]
      have Rv := AltGlueRespects.oddAlt_v_ef w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ o.val b_dsP1Plus_2 b_q1Minus
        (block_vals o (f u1).tOdd _ _ b_dsP1Plus_2 h_dsP1Plus_2 _ _ (by rw [hW]; ext <;> (simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, altShifts, vP1, vP2, vQ1, vQ2, hp, hq]; try ring))
          (by rw [hW]; ext <;> (simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altP0Coeff, aP2, offsetA, hp, hq]; try ring)) _ (in_v hRP RP _))
        (block_vals o (f u2).tEven _ _ b_q1Minus h_q1Minus _ _ (by rw [hW]; ext <;> (simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, vP1, vP2, vQ1, vQ2, hp, hq]; try ring))
          (by rw [hW]; ext <;> (simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altP0Coeff, hp, hq]; try ring)) _ (in_v hRQ RQ _))
      have Rr := AltGlueRespects.oddAlt_vRev_ef w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ o.val b_q1Plus b_dsP1Minus_1
        (block_vals o (f u2).tEven _ _ b_q1Plus h_q1Plus _ _ (by rw [hW]; ext <;> (simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, vP1, vP2, vQ1, vQ2, hp, hq]; try ring))
          (by rw [hW]; ext <;> (simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altP0Coeff, hp, hq]; try ring)) _ (in_vRev hRQ _))
        (block_vals o (f u1).tOdd _ _ b_dsP1Minus_1 h_dsP1Minus_1 _ _ (by rw [hW]; ext <;> (simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, vP1, vP2, vQ1, vQ2, hp, hq]; try ring))
          (by rw [hW]; ext <;> (simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altP0Coeff, hp, hq]; try ring)) _ (in_vRev hRP _))
      have ea : altRevVAnchor D.anc w = 0 := by
        simp only [altRevVAnchor, hc0, SurgicalAlt.altOffsetS]
        ext <;> simp [hph]
      exact ⟨by rw [ea]; exact Rr, _, Rv⟩
  · have hc : w.getLast? ≠ some Digit.three := fun h => hc3 ⟨hw, h⟩
    have m_dsQ1Plus_1 : stdPiece (f u2).tEven (altOff w (altQ0Coeff (W1Odd w) .dsQ1Plus)) (altAff w (altQ0Coeff (W1Odd w) .dsQ1Plus)) ∈ tileAltEvenPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lEven) w := by
      simp [tileAltEvenPieces, hreg, regOdo, hc, hb1, hb2]
    obtain ⟨b_dsQ1Plus_1, h_dsQ1Plus_1⟩ := WeakAltNode.std_at hR m_dsQ1Plus_1
    have m_dsQ1Minus_2 : stdPiece (f u2).tEven (altOff w (altQ0Coeff (W1Odd w) .dsQ1Minus) + (altShifts (W1Odd w) (vP2 w) (vQ1 w)).2) (altAff w (altQ0Coeff (W1Odd w) .dsQ1Minus) + aP2 w) ∈ tileAltEvenPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lEven) w := by
      simp [tileAltEvenPieces, hreg, regOdo, hc, hb1, hb2]
    obtain ⟨b_dsQ1Minus_2, h_dsQ1Minus_2⟩ := WeakAltNode.std_at hR m_dsQ1Minus_2
    have m_p1Plus : stdPiece (f u1).tOdd (altOff w (altQ0Coeff (W1Odd w) .p1Plus)) (altAff w (altQ0Coeff (W1Odd w) .p1Plus)) ∈ tileAltEvenPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lEven) w := by
      simp [tileAltEvenPieces, hreg, regOdo, hc, hb1, hb2]
    obtain ⟨b_p1Plus, h_p1Plus⟩ := WeakAltNode.std_at hR m_p1Plus
    have m_p1Minus : stdPiece (f u1).tOdd (altOff w (altQ0Coeff (W1Odd w) .p1Minus)) (altAff w (altQ0Coeff (W1Odd w) .p1Minus)) ∈ tileAltEvenPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lEven) w := by
      simp [tileAltEvenPieces, hreg, regOdo, hc, hb1, hb2]
    obtain ⟨b_p1Minus, h_p1Minus⟩ := WeakAltNode.std_at hR m_p1Minus
    have ea : altFwdHAnchor D.anc w = 0 := hc1
    rw [ea]
    by_cases hph : phase w = 1
    · have hW : W1Odd w = true := by simp [W1Odd, hph]
      have Rh := AltGlueRespects.evenAlt_h_of w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ o.val b_p1Plus b_dsQ1Plus_1
        (block_vals o (f u1).tOdd _ _ b_p1Plus h_p1Plus _ _ (by rw [hW]; ext <;> (simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, vP1, vP2, vQ1, vQ2, hp, hq]; try ring))
          (by rw [hW]; ext <;> (simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altQ0Coeff, hp, hq]; try ring)) _ (in_h hRP _))
        (block_vals o (f u2).tEven _ _ b_dsQ1Plus_1 h_dsQ1Plus_1 _ _ (by rw [hW]; ext <;> (simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, vP1, vP2, vQ1, vQ2, hp, hq]; try ring))
          (by rw [hW]; ext <;> (simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altQ0Coeff, hp, hq]; try ring)) _ (in_h hRQ _))
      have Rr := AltGlueRespects.evenAlt_hRev_of w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ o.val b_dsQ1Minus_2 b_p1Minus
        (block_vals o (f u2).tEven _ _ b_dsQ1Minus_2 h_dsQ1Minus_2 _ _ (by rw [hW]; ext <;> (simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, altShifts, vP1, vP2, vQ1, vQ2, hp, hq]; try ring))
          (by rw [hW]; ext <;> (simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altQ0Coeff, aP2, offsetA, hp, hq]; try ring)) _ (in_hRev hRQ RQ _))
        (block_vals o (f u1).tOdd _ _ b_p1Minus h_p1Minus _ _ (by rw [hW]; ext <;> (simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, vP1, vP2, vQ1, vQ2, hp, hq]; try ring))
          (by rw [hW]; ext <;> (simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altQ0Coeff, hp, hq]; try ring)) _ (in_hRev hRP RP _))
      exact ⟨Rh, _, Rr⟩
    · have hW : W1Odd w = false := by simp [W1Odd, hph]
      have Rh := AltGlueRespects.evenAlt_h_ef w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ o.val b_dsQ1Plus_1 b_p1Plus
        (block_vals o (f u2).tEven _ _ b_dsQ1Plus_1 h_dsQ1Plus_1 _ _ (by rw [hW]; ext <;> (simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, vP1, vP2, vQ1, vQ2, hp, hq]; try ring))
          (by rw [hW]; ext <;> (simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altQ0Coeff, hp, hq]; try ring)) _ (in_h hRQ _))
        (block_vals o (f u1).tOdd _ _ b_p1Plus h_p1Plus _ _ (by rw [hW]; ext <;> (simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, vP1, vP2, vQ1, vQ2, hp, hq]; try ring))
          (by rw [hW]; ext <;> (simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altQ0Coeff, hp, hq]; try ring)) _ (in_h hRP _))
      have Rr := AltGlueRespects.evenAlt_hRev_ef w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ o.val b_p1Minus b_dsQ1Minus_2
        (block_vals o (f u1).tOdd _ _ b_p1Minus h_p1Minus _ _ (by rw [hW]; ext <;> (simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, vP1, vP2, vQ1, vQ2, hp, hq]; try ring))
          (by rw [hW]; ext <;> (simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altQ0Coeff, hp, hq]; try ring)) _ (in_hRev hRP RP _))
        (block_vals o (f u2).tEven _ _ b_dsQ1Minus_2 h_dsQ1Minus_2 _ _ (by rw [hW]; ext <;> (simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, altShifts, vP1, vP2, vQ1, vQ2, hp, hq]; try ring))
          (by rw [hW]; ext <;> (simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altQ0Coeff, aP2, offsetA, hp, hq]; try ring)) _ (in_hRev hRQ RQ _))
      exact ⟨Rh, _, Rr⟩

end FLatticePaper.Tiles.AltGlueRespectsPaper
