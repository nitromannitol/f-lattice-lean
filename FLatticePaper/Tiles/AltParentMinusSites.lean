import FLatticePaper.Tiles.AltParentMinusGeometry
import FLatticePaper.Tiles.AltParentSharedSites

/-! The negative even copy meets the alternate parent in an even grandparent or on a retained vertical side. -/

namespace FLatticePaper.Tiles.AltParentMinusSites

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily JointRot CorrectedCellsBands CorrectedPlacedDiagram CorrectedPlacementFrames
open LCorrecProps AltParentSharedSites AltParentMinusGeometry
open FLatticePaper.Tiles.SurgicalWeak (regsAt)
open FLatticePaper.Tiles.SiteStrings (hWordOf vWordOf)
open FLatticePaper.Tiles.StandardClause (fracOdd fracEven)

def negOff (one o : Bool) (x y u v : Site) : Site :=
  if one==o then x+u+u+(y+v) else y+v

/-- Relative to the alternate head, the odd and even common subtiles in this comparison. -/
def relative (one o even : Bool) (x y u v : Site) : Site :=
  if one then
    (if even then (if o then x else 0) else (if o then u+v else v))
  else
    (if even then (if o then y+y-u else x+y+y+u) else (if o then y-u else y+u+u))

abbrev negCorner (w : Word) (one : Bool) := negOff one (W1Odd w) (vP1 w) (vP2 w) (vQ1 w) (vQ2 w)
abbrev localCorner (w : Word) (one even : Bool) :=
  relative one (W1Odd w) even (vP1 w) (vP2 w) (vQ1 w) (vQ2 w)

def side (one o : Bool) : Side := if one==o then .vPlus else .vMinus
abbrev sideSites (p : Word) (one o : Bool) :=
  placedSites (sideString (hWordOf p false) (vWordOf p false) 0 (side one o))

private theorem locations (one o : Bool) (x y u v : Site) :
    let e : ℤ := if o then -1 else 1
    let F := AltParentMinusFrame.block one (x+u+u) (y+v) (if one then x+u else u) (if one then y+y+v else v) e
    let c := headOff one o x y u v
    F 0=⟨negOff one o x y u v,if one then x+u else u,if one then y+y+v else v,0,0⟩ ∧
    F 1=⟨c,x+u,y+v,0,0⟩ ∧ F 2=⟨c+(y+e • u),x+u,y+v,0,0⟩ ∧
    F 3=⟨c+relative one o false x y u v,x,y,0,0⟩ ∧ F 4=⟨c+relative one o true x y u v,u,v,0,0⟩ := by
  cases one <;> cases o
  all_goals
    intro e F c
    simp only [F,AltParentMinusFrame.block,AltParentMinusFrame.dirv0,AltParentMinusFrame.dirv1,AltParentMinusFrame.dirv2,AltParentMinusFrame.dirv3,AltParentMinusFrame.dirv4,AltParentMinusFrame.corner0,AltParentMinusFrame.corner1,AltParentMinusFrame.corner2,AltParentMinusFrame.corner3,AltParentMinusFrame.corner4,AltParentMinusFrame.sblock0,AltParentMinusFrame.sblock1,AltParentMinusFrame.sblock2,AltParentMinusFrame.sblock3,AltParentMinusFrame.sblock4,
      ↓reduceIte,Bool.false_eq_true]
    refine ⟨?_,?_,?_,?_,?_⟩
  all_goals dsimp [e,c,headOff,relative,negOff,CorrectedRegisterDiagram.orientation] <;> congr 1 <;> abel

private theorem centre (p : Word) :
    SiteStrings.halfTurnCentre (oddTile p)=texV1Odd (fracOdd p)+texV2 (fracOdd p)+(1,-1) := by
  rw [SiteHullOdd.centre_odd]
  ext <;> simp [SiteInduction.curO,fracOdd,texV1Odd,texV2] <;> ring

private theorem left_side (p : Word) (z : Site) (hz : z ∈ oddTile p)
    (bound : cross (z-cutoff (oddSite z)) (texV2 (fracOdd p))<0) :
    z ∈ placedSites (sideString (hWordOf p false) (vWordOf p false) 0 .vMinus) := by
  apply (StdPseudoAnchoredSets.placed_vRevStringAt_iff _ _).mpr
  apply List.mem_map.mpr
  refine ⟨(z.1+1,z.2+1),?_,?_⟩
  · apply SiteBoundaryCover.sv_hi_odd p z ((SubOddCopy.mem_oddTile_iff p z).mp hz)
    · intro h
      simp [cutoff,oddSite,h,cross,texV2] at bound
      change _<(fracOdd p).den+(fracOdd p).num
      dsimp only [SiteInduction.sCo]
      simp only [fracOdd,SiteInduction.curO] at bound ⊢
      linarith only [bound]
    · intro h
      have h' : (z.1+z.2)%2≠1 := by omega
      simp [cutoff,oddSite,h',cross,texV2] at bound
      change _<2*(fracOdd p).den
      dsimp only [SiteInduction.sCo]
      simp only [fracOdd,SiteInduction.curO] at bound ⊢
      linarith only [bound]
  · ext <;> simp

private theorem at_side (p : Word) (one o : Bool) (z : Site) (hz : z ∈ oddTile p)
    (bound : cross (reflect (AltParentMinusBounds.right one (if o then -1 else 1))
      (texV1Odd (fracOdd p)) (texV2 (fracOdd p)) z-cutoff (oddSite z)) (texV2 (fracOdd p))<0) :
    z ∈ sideSites p one o := by
  have reflected : SiteStrings.halfTurnCentre (oddTile p)-z ∈ oddTile p := MarksIn.halfTurn_oddTile p z hz
  have par : oddSite (SiteStrings.halfTurnCentre (oddTile p)-z)=oddSite z := by
    have eq : ((SiteStrings.halfTurnCentre (oddTile p)-z).1+(SiteStrings.halfTurnCentre (oddTile p)-z).2)%2=
        (z.1+z.2)%2 := by
      rw [SiteHullOdd.centre_odd]
      simp only [Prod.fst_sub,Prod.snd_sub]
      omega
    simp only [oddSite,eq]
  have hi : cross (SiteStrings.halfTurnCentre (oddTile p)-z-cutoff (oddSite z)) (texV2 (fracOdd p))<0 →
      z ∈ placedSites (sideString (hWordOf p false) (vWordOf p false) 0 .vPlus) := by
    intro h
    apply (ReflectedCoverConverse.vFwd_halfTurn_odd p z).mpr
    exact left_side p _ reflected (par.symm ▸ h)
  rw [centre] at hi
  cases one <;> cases o
  all_goals first | exact hi bound | exact left_side p z hz bound

theorem cover (w p q : Word) (one : Bool) (nonbase : ¬ IsBase w) (rp : (regsAt w).1=some p)
    (rq : (regsAt w).2=some q) (head : CorrectedAlternatePolygons.MixedAt w false) (z : Site)
    (hz : z-headCorner w one ∈ altOddT w)
    (sz : z-negCorner w one ∈ (if one then evenTile w else evenTile q)) :
    (z-(headCorner w one+localCorner w one false) ∈ oddTile p ∧
      z-(headCorner w one+localCorner w one false) ∈ sideSites p one (W1Odd w)) ∨
      z-(headCorner w one+localCorner w one true) ∈ evenTile q := by
  let t := w++[exit one]
  let e := -(parentsAt w).odd.det (parentsAt w).even
  let B := AltParentMinusFrame.block one (vP1 t) (vP2 t) (vQ1 t) (vQ2 t) e
  have geom : (B 0).mem z → ((B 1).mem z ∨ (B 2).mem z) →
      ((B 3).mem z ∧ cross (reflect (AltParentMinusBounds.right one e) (B 3).a (B 3).b (z-(B 3).c)-
         cutoff (oddSite (z-(B 3).c))) (B 3).b<0) ∨ (B 4).mem z := by
    cases w with
    | nil => exact (nonbase (Or.inl rfl)).elim
    | cons x xs => exact AltParentMinusGeometry.physical x xs one nonbase z
  have eP := (parents_of_regs w).1 p rp
  have eQ := (parents_of_regs w).2 q rq
  obtain ⟨a,b,u,v⟩ := axes_at w one
  have s : Band (if one then vP1 w+vQ1 w else vQ1 w) (if one then vP2 w+vP2 w+vQ2 w else vQ2 w) 0 0
      (z-negCorner w one) := by
    cases one
    · simpa only [vQ1,vQ2,←eQ,SiteInduction.curE,Bool.false_eq_true,↓reduceIte] using (even_band q _).mp sz
    · have h := (even_band w _).mp sz
      rw [show texV1Even (SiteInduction.curE w)=vQ1 t by
          simp [t,vQ1,exit,parentsAt_append_singleton,Parents.step,SiteInduction.curE],
        show texV2 (SiteInduction.curE w)=vQ2 t by
          simp [t,vQ2,exit,parentsAt_append_singleton,Parents.step,SiteInduction.curE]] at h
      rwa [u,v] at h
  obtain ⟨S,H,H',G,Q⟩ := locations one (W1Odd w) (vP1 w) (vP2 w) (vQ1 w) (vQ2 w)
  dsimp only [B] at geom
  rw [a,b,u,v,show e=if W1Odd w then -1 else 1 from phase_at w,S,H,H',G,Q] at geom
  have polys := (head _).mp hz
  change Band (vP1 w+vQ1 w) (vP2 w+vQ2 w) 0 0 (z-headCorner w one) ∨
    Band (vP1 w+vQ1 w) (vP2 w+vQ2 w) 0 0 (z-headCorner w one-(vP2 w+e • vQ1 w)) at polys
  rw [show e=if W1Odd w then -1 else 1 from phase_at w,sub_sub] at polys
  rcases geom s polys with ⟨g,bd⟩|q'
  · left
    have g' : z-(headCorner w one+localCorner w one false) ∈ oddTile p := by
      apply (odd_band _ _).mpr
      rw [show SiteInduction.curO p=(parentsAt w).odd from eP]
      exact g
    refine ⟨g',at_side p one (W1Odd w) _ g' ?_⟩
    rw [show fracOdd p=(parentsAt w).odd from eP]
    exact bd
  · right
    apply (even_band _ _).mpr
    rw [show SiteInduction.curE q=(parentsAt w).even from eQ]
    exact q'

/-- The endpoints of the two vertical strings in odd-grandparent coordinates. -/
private theorem ends (p : Word) :
    let X := texV1Odd (fracOdd p)
    let Y := texV2 (fracOdd p)
    let S := fun s => placedSites (sideString (hWordOf p false) (vWordOf p false) 0 s)
    (1,0) ∈ S .vMinus ∧ Y+(1,0) ∈ S .vMinus ∧ X-(0,1) ∈ S .vPlus ∧ X+Y-(0,1) ∈ S .vPlus := by
  intro X Y S
  obtain ⟨h₀,h₁⟩ := side_vMinus (vWordOf p false) Y (StringCorners.vertWord_head_last p).1
    (StringCorners.vertWord_head_last p).2 (StdCornerAnchors.stdAnchorY_odd p)
  refine ⟨h₀,h₁,?_,?_⟩
  · apply (ReflectedCoverConverse.vFwd_halfTurn_odd p _).mpr
    rw [centre]
    convert h₁ using 1 <;> (congr 1; all_goals (dsimp only [X,Y]; ext <;> simp <;> omega))
  · apply (ReflectedCoverConverse.vFwd_halfTurn_odd p _).mpr
    rw [centre]
    convert h₀ using 1 <;> (congr 1; all_goals (dsimp only [X,Y]; ext <;> simp))

/-- A common corner fixes the two constants, even when an odd subtile is replaced by an L. -/
theorem anchor (w p : Word) (one : Bool) (rp : (regsAt w).1=some p) (c : Site) (P Q : PartialOdometer)
    (pc : StdCorners P (vP1 w) (vP2 w)) (qc : StdCorners Q (vQ1 w) (vQ2 w)) :
    ∃ z : Site, (z-(c+localCorner w one false) ∈ P.dom ∧
      z-(c+localCorner w one false) ∈ sideSites p one (W1Odd w)) ∧ z-(c+localCorner w one true) ∈ Q.dom := by
  have ps := ends p
  have ep := (parents_of_regs w).1 p rp
  change fracOdd p=(parentsAt w).odd at ep
  dsimp only at ps
  rw [ep] at ps
  obtain ⟨p₀,p₁,p₂,p₃⟩ := ps
  cases one <;> cases o : W1Odd w
  · refine ⟨c+localCorner w false false+(vP1 w+vP2 w-(0,1)),⟨?_,?_⟩,?_⟩
    · convert pc.cD1 using 1
      ext <;> simp
      all_goals omega
    · simpa (config := {decide := true}) only [add_sub_cancel_left,sideSites,side,o,vP1,vP2,↓reduceIte] using p₃
    · convert qc.cXi using 1
      simp [localCorner,relative,o]
      abel
  · refine ⟨c+localCorner w false false+(vP2 w+(1,0)),⟨?_,?_⟩,?_⟩
    · simpa only [add_sub_cancel_left] using pc.cY1
    · simpa (config := {decide := true}) only [add_sub_cancel_left,sideSites,side,o,vP1,vP2,↓reduceIte] using p₁
    · convert qc.c1 using 1
      simp [localCorner,relative,o]
      abel
  · refine ⟨c+localCorner w true false+(1,0),⟨?_,?_⟩,?_⟩
    · simpa only [add_sub_cancel_left] using pc.c1
    · simpa (config := {decide := true}) only [add_sub_cancel_left,sideSites,side,o,vP1,vP2,↓reduceIte] using p₀
    · convert qc.cY1 using 1
      simp [localCorner,relative,o]
      abel
  · refine ⟨c+localCorner w true false+(vP1 w-(0,1)),⟨?_,?_⟩,?_⟩
    · simpa only [add_sub_cancel_left] using pc.cXi
    · simpa (config := {decide := true}) only [add_sub_cancel_left,sideSites,side,o,vP1,vP2,↓reduceIte] using p₂
    · convert qc.cD1 using 1
      simp [localCorner,relative,o]
      abel

end FLatticePaper.Tiles.AltParentMinusSites
