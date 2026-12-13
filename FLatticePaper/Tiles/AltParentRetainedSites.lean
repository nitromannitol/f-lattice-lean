import FLatticePaper.Tiles.AltParentSharedSites
import FLatticePaper.Tiles.AltParentReflectedGrade

/-! The common even subpiece when the comparison at a two exit uses the short negative L. -/

namespace FLatticePaper.Tiles.AltParentRetainedSites

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily JointRot CorrectedCellsBands CorrectedPlacedDiagram
open CorrectedPlacementFrames LCorrecProps AltParentSharedSites
open FLatticePaper.Tiles.SurgicalWeak (regsAt)
open FLatticePaper.Tiles.SiteStrings (hWordOf vWordOf)
open FLatticePaper.Tiles.StandardClause (fracOdd fracEven)

abbrev top (q : Word) := placedSites (sideString (hWordOf q true) (vWordOf q true) 0 .hMinus)

private theorem centre (q : Word) :
    SiteStrings.halfTurnCentre (evenTile q)=texV1Even (fracEven q)+texV2 (fracEven q)+(1,-1) := by
  rw [SiteHullEven.centre_even]
  ext <;> simp [SiteInduction.curE,fracEven,texV1Even,texV2]
  ring

/-- The images of the first and last bottom-string anchors both belong to the retained top string. -/
theorem endpoints (q : Word) : texV2 (fracEven q)+(1,-1) ∈ top q ∧
    texV1Even (fracEven q)+texV2 (fracEven q)+(1,-1) ∈ top q := by
  obtain ⟨h₀,h₁⟩ := side_hPlus (hWordOf q true) (texV1Even (fracEven q))
    (hWordOf_head_last q true).1 (hWordOf_head_last q true).2 (StdCornerAnchors.stdAnchorX_even q)
  constructor
  · apply (ReflectedCoverConverse.hRev_halfTurn_even q _).mpr
    rwa [centre,show texV1Even (fracEven q)+texV2 (fracEven q)+(1,-1)-(texV2 (fracEven q)+(1,-1))
      =texV1Even (fracEven q) by abel]
  · apply (ReflectedCoverConverse.hRev_halfTurn_even q _).mpr
    rwa [centre,sub_self]

/-- Every site on the common interface is in the odd grandparent or the actual retained horizontal string. -/
theorem cover (w p q : Word) (nonbase : ¬ IsBase w) (rp : (regsAt w).1=some p)
    (rq : (regsAt w).2=some q) (head : CorrectedAlternatePolygons.MixedAt w false) (z : Site)
    (hz : z-headCorner w false ∈ altOddT w) (sz : z-stdCorner w false ∈ oddTile w) :
    z-(headCorner w false+grandCorner w false) ∈ oddTile p ∨
      z-(headCorner w false+grandCorner w true) ∈ top q := by
  by_cases g : z-(headCorner w false+grandCorner w false) ∈ oddTile p
  · exact Or.inl g
  right
  have qz := (AltParentSharedSites.cover w p q false nonbase rp rq head z hz sz).resolve_left g
  apply mem_top_of_positive q _ qz
  let prev := -(parentsAt w).odd.det (parentsAt w).even
  let t := w++[Digit.two]
  let B := AltParentSharedFrame.block false (vP1 t) (vP2 t) (vQ1 t) (vQ2 t) prev
  have pos : ((B 1).mem z ∨ (B 2).mem z) → (B 4).mem z → ¬(B 3).mem z →
      0<cross (B 4).a (z-(B 4).c-(B 4).b-(1,-1)) := by
    cases w with
    | nil => exact (nonbase (Or.inl rfl)).elim
    | cons x xs => exact AltParentReflectedGrade.physical x xs nonbase z
  obtain ⟨a,b,u,v⟩ := axes_at w false
  simp only [exit,Bool.false_eq_true,↓reduceIte] at a b u v
  obtain ⟨_,h₁,h₂,h₃,h₄⟩ := locations false (W1Odd w) (vP1 w) (vP2 w) (vQ1 w) (vQ2 w)
  dsimp only [B,t] at pos
  rw [a,b,u,v,show prev=if W1Odd w then -1 else 1 from phase_at w] at pos
  simp only [Bool.false_eq_true,if_false] at h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄] at pos
  have polys := (head _).mp hz
  change Band (vP1 w+vQ1 w) (vP2 w+vQ2 w) 0 0 (z-headCorner w false) ∨
    Band (vP1 w+vQ1 w) (vP2 w+vQ2 w) 0 0 (z-headCorner w false-(vP2 w+prev • vQ1 w)) at polys
  rw [show prev=if W1Odd w then -1 else 1 from phase_at w,sub_sub] at polys
  have eqP : (parentsAt w).odd=fracOdd p := ((parents_of_regs w).1 p rp).symm
  have eqQ : (parentsAt w).even=fracEven q := ((parents_of_regs w).2 q rq).symm
  have gp : ¬Band (vP1 w) (vP2 w) 0 0 (z-(headCorner w false+grandCorner w false)) := by
    intro e
    apply g
    apply (odd_band _ _).mpr
    simpa only [vP1,vP2,eqP,SiteInduction.curO,fracOdd] using e
  have zq : Band (vQ1 w) (vQ2 w) 0 0 (z-(headCorner w false+grandCorner w true)) := by
    simpa only [vQ1,vQ2,eqQ,SiteInduction.curE,fracEven] using (even_band q _).mp qz
  have crossPos := pos polys zq gp
  change 0<cross (vQ1 w) (z-(headCorner w false+grandCorner w true)-vQ2 w-(1,-1)) at crossPos
  rw [centre]
  simp only [vQ1,vQ2,eqQ,texV1Even,texV2,cross,SiteInduction.tCo,Prod.fst_add,Prod.snd_add,
    Prod.fst_sub,Prod.snd_sub] at crossPos ⊢
  change 0<(fracEven q).num*_-(fracEven q).den*_
  linarith only [crossPos]

/-- One physical point belongs to both comparison regions. -/
theorem anchor (w q : Word) (rq : (regsAt w).2=some q) (c : Site)
    (P : PartialOdometer) (corners : StdCorners P (vP1 w) (vP2 w)) :
    ∃ z : Site, z-(c+grandCorner w false) ∈ P.dom ∧ z-(c+grandCorner w true) ∈ top q := by
  have eqQ := ((parents_of_regs w).2 q rq).symm
  have ends := endpoints q
  change (parentsAt w).even=fracEven q at eqQ
  rw [←eqQ] at ends
  change vQ2 w+(1,-1) ∈ top q ∧ vQ1 w+vQ2 w+(1,-1) ∈ top q at ends
  cases o : W1Odd w
  · refine ⟨c+grandCorner w false+(vP1 w+vP2 w+(1,-1)),?_,?_⟩
    · simpa only [add_sub_cancel_left] using corners.cD
    · convert ends.1 using 1
      simp [grandCorner,relative,o]
      abel
  · refine ⟨c+grandCorner w false+(vP2 w+(1,-1)),?_,?_⟩
    · simpa only [add_sub_cancel_left] using corners.cY1i
    · convert ends.2 using 1
      simp [grandCorner,relative,o]
      abel

end FLatticePaper.Tiles.AltParentRetainedSites
