import FLatticePaper.Tiles.AltParentLowerTests
import FLatticePaper.Tiles.AlternatePeriodComparison
import FLatticePaper.Tiles.CorrectedAlternatePolygons
import FLatticePaper.Tiles.WeakStepAssembly
import FLatticePaper.Tiles.AltBounds

/-! The lower even grandparent in a two exit from a non-base word. -/

namespace FLatticePaper.Tiles.AltParentLowerContact

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard SurgicalAlt SurgicalWeak SurgicalDict JointFamily JointGlue JointInduction JointRot TileCompatInputs
open CorrectedCellsBands CorrectedPlacedDiagram LCorrecProps CorrectedAlternatePolygons

private abbrev child (v : Word) := v++[Digit.two]
private def innerOff (v : Word) : Site := if W1Odd v then vP1 v else 0
private def headOff (v : Word) : Site :=
  if W1Odd v then vQ1 v+vQ1 v+vQ2 v else vQ2 v
private def standardOff (v : Word) : Site := if W1Odd v then vP1 (child v) else 0

private theorem axes (v : Word) :
    vP1 (child v)-vQ1 (child v)=vP1 v+vQ1 v ∧ vP2 (child v)=vP2 v+vQ2 v ∧
    vQ1 (child v)=vQ1 v ∧ vQ2 (child v)=vQ2 v := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals ext <;> simp [child,vP1,vP2,vQ1,vQ2,parentsAt_append_singleton,Parents.step,Parents.current,
    Parents.combine,texV1Odd,texV1Even,texV2] <;> ring

private theorem position (v : Word) : standardOff v+vQ2 v = headOff v+innerOff v := by
  obtain ⟨a,_,q,_⟩ := axes v
  rw [q] at a
  cases h : W1Odd v
  · simp [standardOff,innerOff,headOff,h]
  · simp only [standardOff,innerOff,headOff,h,if_true]
    have eq : vP1 (child v)=vP1 v+vQ1 v+vQ1 v := by rw [←a]; abel
    rw [eq]; abel

/-- Every point common to the alternate head and the first even copy also belongs to the
copy of the same grandparent inside the head. -/
theorem overlap (v u : Word) (hn : ¬ IsBase v) (hu : (regsAt v).2=some u) (hH : MixedAt v false)
    (z : Site) (hz : z-headOff v ∈ altOddT v) (hs : z-standardOff v ∈ evenTile u) :
    z-(headOff v+innerOff v) ∈ evenTile u := by
  have test : ∀ y, y∈evenTile u ↔ Band (vQ1 v) (vQ2 v) 0 0 y := by
    intro y
    simpa only [vQ1,vQ2,SiteInduction.curE,←(parents_of_regs v).2 u hu] using even_band u y
  obtain ⟨A,B,U,V⟩ := axes v
  let e := -(parentsAt v).odd.det (parentsAt v).even
  have ho : (e=1) ↔ W1Odd v=false := by
    rcases AltBounds.phase_cases v with ⟨_,p⟩|⟨_,p⟩ <;> simp [e,SiteScope.det_parentsAt,W1Odd,p]
  let F := AltParentLowerFrame.block .afterTwo (vP1 (child v)) (vP2 (child v)) (vQ1 (child v)) (vQ2 (child v)) e
  have cover : AltParentLowerFrame.Cover (fun i => (F i).mem z) := by
    cases v with
    | nil => exact (hn (Or.inl rfl)).elim
    | cons x xs => exact AltParentLowerFrame.physical .afterTwo x xs hn z AltParentLowerTests.cover
  have left : (F 0).mem z := by
    have t := (test _).mp hs
    cases h : W1Odd v <;> simpa [F,AltParentLowerFrame.block,Block.mem,U,V,ho,h,standardOff] using t
  have head := (hH (z-headOff v)).mp hz
  change Band (vP1 v+vQ1 v) (vP2 v+vQ2 v) 0 0 (z-headOff v) ∨
    Band (vP1 v+vQ1 v) (vP2 v+vQ2 v) 0 0 (z-headOff v-(vP2 v+e • vQ1 v)) at head
  have upper : (F 1).mem z ∨ (F 2).mem z := by
    have bv : vP2 (child v)-vQ2 (child v)=vP2 v := by rw [B,V]; abel
    change (AltParentLowerFrame.block .afterTwo _ _ _ _ e 1).mem z ∨ (AltParentLowerFrame.block .afterTwo _ _ _ _ e 2).mem z
    dsimp only [AltParentLowerFrame.block,Block.mem]
    rw [A,bv,U,V,B]
    cases h : W1Odd v <;> simpa [ho,h,headOff,← sub_sub] using head
  have found := cover left upper
  rw [←position]
  apply (test _).mpr
  cases h : W1Odd v <;>
    simpa [F,AltParentLowerFrame.block,Block.mem,U,V,ho,h,standardOff] using found

private abbrev oddPieces (D : JointData) (f : Word → JSlice) (v : Word) :=
  tileAltOddPieces D.S (fun u => (below f v u).tOdd) (fun u => (below f v u).tEven)
    (fun u => (below f v u).aOdd) (fun u => (below f v u).aEven) (fun u => (below f v u).lOdd) v
private abbrev evenPieces (D : JointData) (f : Word → JSlice) (w : Word) :=
  tileAltEvenPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven)
    (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lEven) w

private theorem entries (D : JointData) (f : Word → JSlice) (v u : Word) (hu : (regsAt v).2=some u) :
    (oddPieces D f v)[4]? = some (stdPiece (f u).tEven (innerOff v) 0) ∧
    (evenPieces D f (child v))[6]? = some (stdPiece (f v).aOdd (headOff v) (aQ2 v)) ∧
    (evenPieces D f (child v))[0]? = some (stdPiece (f u).tEven (standardOff v) 0) := by
  have lu := regsAt_lt v u (Or.inr hu)
  have lv : v.length < (child v).length := by simp [child]
  have r : regsAt (child v) = (some v,some u) := by rw [child,WeakStepPaper.regsAt_snoc]; simp [regStep,hu]
  have ph : W1Odd (child v)=W1Odd v := phase_snoc_two v
  have last : (child v).getLast?=some Digit.two := by simp [child]
  cases o : W1Odd v
  all_goals simp [oddPieces,evenPieces,tileAltOddPieces,tileAltEvenPieces,altTypeOf,last,r,ph,o,hu,regOdo,
    below_of_lt f v u lu,below_of_lt f (child v) u (lt_trans lu lv),below_of_lt f (child v) v lv,
    innerOff,headOff,standardOff,altP0Coeff,altP1Coeff,altQ0Coeff,altOff,altAff,coeffOff,coeffAffine,aQ2,
    vP1,vP2,vQ1,vQ2,child,parentsAt_append_singleton,Parents.step,Parents.current,Parents.combine,
    texV1Odd,texV1Even,texV2,offsetA,Prod.mk_add_mk,Prod.mk_zero_zero] <;> ring

/-- At a two exit, the seventh and zeroth entries agree up to a constant on their full
overlap whenever the preceding alternate tile has its two printed polygons. -/
theorem two_exit (D : JointData) (hS : D.S=WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hg : GoodBelow D f (child v).length) (hn : ¬ IsBase v)
    (hH : MixedAt v false) : PairCompat (evenPieces D f (child v)) 6 0 := by
  obtain ⟨_,⟨u,hu⟩⟩ := regs_some v hn
  have lv : v.length < (child v).length := by simp [child]
  have lu := lt_trans (regsAt_lt v u (Or.inr hu)) lv
  obtain ⟨_,_,tile,_⟩ := (hg v lv).1
  obtain ⟨_,pieces,_,_,_,_,_,_,_,_,dh,_⟩ := tile
  have domH : (f v).aOdd.dom=altOddT v := dh.trans (hB v).1
  have domG : (f u).tEven.dom=evenTile u := by
    rw [(WeakStepAssembly.slice_domains D f u (hg u lu).1).2,hS]; rfl
  obtain ⟨inner,atH,atS⟩ := entries D f v u hu
  obtain ⟨c,restrict⟩ := (pieces hn).2.2.1.2 _ (List.mem_of_getElem? inner)
  have self : LatticeSelfCompatible (f u).tEven (vQ2 v) (aQ2 v) := by
    simpa only [vQ2,aQ2,←(parents_of_regs v).2 u hu,LatticeSelfCompatible]
      using WeakStepAssembly.translation_v2 _ _ _ _ (hg u lu).2.2.1.2.1
  obtain ⟨K,step⟩ := self
  intro p q ip iq
  rw [atH,Option.some.injEq] at ip
  rw [atS,Option.some.injEq] at iq
  subst p; subst q
  refine ⟨c-K+dotS (aQ2 v) (headOff v+innerOff v),?_⟩
  intro z hp hq _ _
  have hm : z-headOff v ∈ (f v).aOdd.dom := JointRot.mem_placed.mp hp
  have sm : z-standardOff v ∈ (f u).tEven.dom := JointRot.mem_placed.mp hq
  have gm : z-(headOff v+innerOff v) ∈ (f u).tEven.dom :=
    domG.symm ▸ overlap v u hn hu hH z (domH ▸ hm) (domG ▸ sm)
  have onG : z-headOff v ∈ (stdPiece (f u).tEven (innerOff v) 0).placed := by
    apply JointRot.mem_placed.mpr
    exact (sub_sub z (headOff v) (innerOff v)).symm ▸ gm
  have H := restrict _ onG (by simp [stdPiece])
  change (f v).aOdd.val (z-headOff v) = (f u).tEven.val (z-headOff v-innerOff v)+dotS 0 (z-headOff v)+c at H
  have shift : z-(headOff v+innerOff v)+vQ2 v = z-standardOff v := by rw [←position]; abel
  have V := step _ gm (shift.symm ▸ sm)
  rw [shift] at V
  rw [sub_sub] at H
  change (f v).aOdd.val (z-headOff v)+dotS (aQ2 v) z-((f u).tEven.val (z-standardOff v)+dotS 0 z) = _
  simp only [dotS,Prod.fst_zero,Prod.snd_zero,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,zero_mul,add_zero] at V H ⊢
  linear_combination H-V

end FLatticePaper.Tiles.AltParentLowerContact
