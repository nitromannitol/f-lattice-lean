import FLatticePaper.Tiles.AltParentSharedOneBounds
import FLatticePaper.Tiles.AltParentSharedTwoBounds
import FLatticePaper.Tiles.CorrectedAlternatePolygons
import FLatticePaper.Tiles.ReflectedCoverConverse
import FLatticePaper.Tiles.SiteBoundaryCover
import FLatticePaper.Tiles.WeakStepAssembly
import FLatticePaper.Tiles.AltBounds

/-! The two common grandparents at the actual offsets in the even alternate decomposition. -/

namespace FLatticePaper.Tiles.AltParentSharedSites

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily JointRot JointInduction CorrectedCellsBands CorrectedPlacedDiagram
open CorrectedRegisterDiagram CorrectedPlacementFrames LCorrecProps
open FLatticePaper.Tiles.SurgicalWeak (regsAt)
open FLatticePaper.Tiles.SiteStrings (hWordOf vWordOf)

def headOff (one o : Bool) (x y u v : Site) : Site :=
  if one then (if o then y+v+u else x+u+y+v) else (if o then u+u+v else v)
def stdOff (one o : Bool) (x u : Site) : Site :=
  if o then 0 else (if one then x+u+u else u)

/-- The odd and even grandparent corners in coordinates based at the head. -/
def relative (o second : Bool) (x y u v : Site) : Site :=
  if second then (if o then y-u-v else x+y+u-v) else (if o then 0 else u)

abbrev headCorner (w : Word) (one : Bool) := headOff one (W1Odd w) (vP1 w) (vP2 w) (vQ1 w) (vQ2 w)
abbrev stdCorner (w : Word) (one : Bool) := stdOff one (W1Odd w) (vP1 w) (vQ1 w)
abbrev grandCorner (w : Word) (second : Bool) :=
  relative (W1Odd w) second (vP1 w) (vP2 w) (vQ1 w) (vQ2 w)

private theorem sblock0 (one : Bool) (a b u v : Site) (prev : ℤ) :
    AltParentSharedFrame.block one a b u v prev 0 = (if one then ⟨if orientation one prev=1 then 0 else a,u,v,0,0⟩
      else ⟨if orientation one prev=1 then u else 0,a,b,0,0⟩) := rfl
private theorem sblock1 (one : Bool) (a b u v : Site) (prev : ℤ) :
    AltParentSharedFrame.block one a b u v prev 1 =
      ⟨if orientation one prev=1 then (if one then a+b-u else v) else (if one then b+u else u+u+v),
        if one then u else a-u,b,0,0⟩ := rfl
private theorem sblock2 (one : Bool) (a b u v : Site) (prev : ℤ) :
    AltParentSharedFrame.block one a b u v prev 2 =
      ⟨(if orientation one prev=1 then (if one then a+b-u else v) else (if one then b+u else u+u+v))+
        (if one then v-b else b-v)+prev • (if one then a-u else u),if one then u else a-u,b,0,0⟩ := rfl
private theorem sblock3 (one : Bool) (a b u v : Site) (prev : ℤ) :
    AltParentSharedFrame.block one a b u v prev 3 =
      ⟨(if orientation one prev=1 then (if one then a+b-u else v) else (if one then b+u else u+u+v))+
        (if prev=1 then (if one then a-u else u) else 0),if one then u+u-a else a-u-u,if one then v-b else b-v,0,0⟩ := rfl
private theorem sblock4 (one : Bool) (a b u v : Site) (prev : ℤ) :
    AltParentSharedFrame.block one a b u v prev 4 =
      ⟨(if orientation one prev=1 then (if one then a+b-u else v) else (if one then b+u else u+u+v))+
        (if prev=1 then (if one then u+u-a else a-u-u)+(if one then v-b else b-v)+(if one then a-u else u)-
            (if one then b+b-v else v)
          else (if one then v-b else b-v)-(if one then a-u else u)-(if one then b+b-v else v)),
        if one then a-u else u,if one then b+b-v else v,0,0⟩ := rfl

theorem locations (one o : Bool) (x y u v : Site) :
    let prev : ℤ := if o then -1 else 1
    let F := AltParentSharedFrame.block one (x+u+u) (y+v) (if one then x+u else u) (if one then y+y+v else v) prev
    let c := headOff one o x y u v
    F 0=⟨stdOff one o x u,if one then x+u else x+u+u,if one then y+y+v else y+v,0,0⟩ ∧
    F 1=⟨c,x+u,y+v,0,0⟩ ∧ F 2=⟨c+(y+prev • u),x+u,y+v,0,0⟩ ∧
    F 3=⟨c+relative o false x y u v,x,y,0,0⟩ ∧ F 4=⟨c+relative o true x y u v,u,v,0,0⟩ := by
  intro prev F c
  simp only [F,sblock0,sblock1,sblock2,sblock3,sblock4]
  cases one <;> cases o <;> refine ⟨?_,?_,?_,?_,?_⟩
  all_goals dsimp [prev,c,headOff,stdOff,relative,orientation] <;> congr 1 <;> abel

theorem phase_at (w : Word) : -(parentsAt w).odd.det (parentsAt w).even=if W1Odd w then -1 else 1 := by
    rcases AltBounds.phase_cases w with ⟨_,a⟩|⟨_,a⟩ <;> simp [W1Odd,SiteScope.det_parentsAt,a]

theorem axes_at (w : Word) (one : Bool) :
    let w' := w++[exit one]
    vP1 w'=vP1 w+vQ1 w+vQ1 w ∧ vP2 w'=vP2 w+vQ2 w ∧
      vQ1 w'=(if one then vP1 w+vQ1 w else vQ1 w) ∧
      vQ2 w'=(if one then vP2 w+vP2 w+vQ2 w else vQ2 w) := by
  intro w'
  cases one <;> refine ⟨?_,?_,?_,?_⟩
  all_goals ext <;> simp [w',exit,vP1,vP2,vQ1,vQ2,parentsAt_append_singleton,Parents.step,
      Parents.current,Parents.combine,texV1Odd,texV1Even,texV2] <;> ring

/-- Membership in the alternate and standard outer copies implies membership in
the odd grandparent or the even grandparent at its common offset. -/
theorem cover (w p q : Word) (one : Bool) (nonbase : ¬ IsBase w) (rp : (regsAt w).1=some p)
    (rq : (regsAt w).2=some q) (head : CorrectedAlternatePolygons.MixedAt w false) (z : Site)
    (hz : z-headCorner w one ∈ altOddT w)
    (sz : z-stdCorner w one ∈ (if one then evenTile w else oddTile w)) :
    z-(headCorner w one+grandCorner w false) ∈ oddTile p ∨ z-(headCorner w one+grandCorner w true) ∈ evenTile q := by
  let w' := w++[exit one]
  let prev := -(parentsAt w).odd.det (parentsAt w).even
  have phase := phase_at w
  have axes := axes_at w one
  have standard : Band (if one then vP1 w+vQ1 w else vP1 w+vQ1 w+vQ1 w)
      (if one then vP2 w+vP2 w+vQ2 w else vP2 w+vQ2 w) 0 0 (z-stdCorner w one) := by
    cases one
    · have S := (odd_band w _).mp sz
      rw [show texV1Odd (SiteInduction.curO w)=vP1 w' by
          simp [w',vP1,exit,parentsAt_append_singleton,Parents.step,SiteInduction.curO],
        show texV2 (SiteInduction.curO w)=vP2 w' by
          simp [w',vP2,exit,parentsAt_append_singleton,Parents.step,SiteInduction.curO],axes.1,axes.2.1] at S
      exact S
    · have S := (even_band w _).mp sz
      rw [show texV1Even (SiteInduction.curE w)=vQ1 w' by
          simp [w',vQ1,exit,parentsAt_append_singleton,Parents.step,SiteInduction.curE],
        show texV2 (SiteInduction.curE w)=vQ2 w' by
          simp [w',vQ2,exit,parentsAt_append_singleton,Parents.step,SiteInduction.curE],axes.2.2.1,axes.2.2.2] at S
      exact S
  have F : AltParentSharedFrame.Cover (fun i =>
      (AltParentSharedFrame.block one (vP1 w') (vP2 w') (vQ1 w') (vQ2 w') prev i).mem z) := by
    cases w with
    | nil => exact (nonbase (Or.inl rfl)).elim
    | cons x xs =>
      apply AltParentSharedFrame.physical x xs one nonbase z
      cases one
      · exact AltParentSharedTwoBounds.cover
      · exact AltParentSharedOneBounds.cover
  rw [axes.1,axes.2.1,axes.2.2.1,axes.2.2.2,show prev=(if W1Odd w then -1 else 1) from phase] at F
  obtain ⟨S,H,H',G,Z⟩ := locations one (W1Odd w) (vP1 w) (vP2 w) (vQ1 w) (vQ2 w)
  unfold AltParentSharedFrame.Cover at F
  beta_reduce at F
  rw [S,H,H',G,Z] at F
  have polygons := (head _).mp hz
  change Band (vP1 w+vQ1 w) (vP2 w+vQ2 w) 0 0 (z-headCorner w one) ∨
    Band (vP1 w+vQ1 w) (vP2 w+vQ2 w) 0 0 (z-headCorner w one-(vP2 w+prev • vQ1 w)) at polygons
  rw [show prev=(if W1Odd w then -1 else 1) from phase,sub_sub] at polygons
  rcases F standard polygons with atG|atZ
  · left
    apply (odd_band _ _).mpr
    rw [show SiteInduction.curO p=(parentsAt w).odd from (parents_of_regs w).1 p rp]
    exact atG
  · right
    apply (even_band _ _).mpr
    rw [show SiteInduction.curE q=(parentsAt w).even from (parents_of_regs w).2 q rq]
    exact atZ

/-- A positive grade after reflection places a site of the even grandparent on
the reversed horizontal string retained by its negative L-correction. -/
theorem mem_top_of_positive (q : Word) (z : Site) (hz : z ∈ evenTile q)
    (positive : 0 < SiteInduction.tCo (SiteInduction.curE q) (SiteStrings.halfTurnCentre (evenTile q)-z)) :
    z ∈ placedSites (sideString (hWordOf q true) (vWordOf q true) 0 .hMinus) := by
  apply (ReflectedCoverConverse.hRev_halfTurn_even q z).mpr
  apply (StdPseudoAnchoredSets.placed_hStringAt_iff _ _).mpr
  have inside : SiteStrings.halfTurnCentre (evenTile q)-z ∈ evenTile q := MarksIn.halfTurn_evenTile q z hz
  have n := (SiteHullEven.curE_pos_lt q).1
  exact SiteBoundaryCover.sh_hi_even q _ ((SubEvenCopy.mem_evenTile_iff q _).mp inside)
    (by omega) (fun _ => positive)

end FLatticePaper.Tiles.AltParentSharedSites
