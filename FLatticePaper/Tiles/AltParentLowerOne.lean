import FLatticePaper.Tiles.AltParentLowerOneHighTests
import FLatticePaper.Tiles.AltParentLowerOneLowTests
import FLatticePaper.Tiles.AlternatePeriodComparison
import FLatticePaper.Tiles.MixedOrientedCoverage
import FLatticePaper.Tiles.CorrectedAlternateFirstExits
import FLatticePaper.Tiles.WeakStepAssembly
import FLatticePaper.Tiles.AltBounds

/-! The lower standard odd copy against the alternate head at a one exit. -/

namespace FLatticePaper.Tiles.AltParentLowerOne

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard SurgicalAlt SurgicalWeak SurgicalDict JointFamily JointGlue JointInduction JointRot TileCompatInputs
open CorrectedCellsBands CorrectedPlacedDiagram LCorrecProps AltParentLowerFrame

private def headAt (o : Bool) (x y u v : Site) := if o then y+v+u else x+u+y+v
private def stdAt (o : Bool) (x u : Site) := if o then x+u else 0
private def insideHead (o : Bool) (x : Site) := if o then x else 0
private def insideStd (o : Bool) (x y u : Site) := if o then y else x+y+u

private theorem block_zero (up : Bool) (a b u v : Site) (e : ℤ) :
    block (.afterOne up) a b u v e 0 = ⟨if e=1 then 0 else a-u,a,b,0,0⟩ := rfl
private theorem block_one (up : Bool) (a b u v : Site) (e : ℤ) :
    block (.afterOne up) a b u v e 1 = ⟨if e=1 then a+b-u else b+u,a-u,b,0,0⟩ := rfl
private theorem block_two (up : Bool) (a b u v : Site) (e : ℤ) :
    block (.afterOne up) a b u v e 2 = ⟨(if e=1 then a+b-u else b+u)+(b-v)+e • u,a-u,b,0,0⟩ := rfl
private theorem block_three (up : Bool) (a b u v : Site) (e : ℤ) :
    block (.afterOne up) a b u v e 3 = ⟨if up then a+b-u else a+b-u-v,u,v,0,0⟩ := rfl

private theorem locations (o up : Bool) (x y u v : Site) :
    let e : ℤ := if o then -1 else 1
    let F := block (.afterOne up) (x+u+u) (y+v) u v e
    let h := headAt o x y u v
    let s := stdAt o x u
    F 0=⟨s,x+u+u,y+v,0,0⟩ ∧ F 1=⟨h,x+u,y+v,0,0⟩ ∧
    F 2=⟨h+(y+e • u),x+u,y+v,0,0⟩ ∧
    F 3=⟨if up then h+insideHead o x else s+insideStd o x y u,u,v,0,0⟩ := by
  intro e F h s
  simp only [F,block_zero,block_one,block_two,block_three]
  cases o <;> cases up
  all_goals refine ⟨?_,?_,?_,?_⟩
  all_goals dsimp [e,h,s,headAt,stdAt,insideStd,insideHead] <;> congr 1 <;> abel

private theorem cover (w g : Word) (hn : ¬IsBase w) (rg : (regsAt w).2=some g)
    (mixed : CorrectedAlternatePolygons.MixedAt w false) (z : Site) :
    let x := vP1 w
    let y := vP2 w
    let u := vQ1 w
    let v := vQ2 w
    let o := W1Odd w
    let h := headAt o x y u v
    let s := stdAt o x u
    z-h ∈ altOddT w → z-s ∈ oddTile w →
      z-(h+insideHead o x) ∈ evenTile g ∧ z-(s+insideStd o x y u) ∈ evenTile g := by
  intro x y u v o h s hHead hStd
  let t := w++[Digit.two]
  let e := -(parentsAt w).odd.det (parentsAt w).even
  have phase : e = if o then -1 else 1 := by
    rcases AltBounds.phase_cases w with ⟨_,ph⟩|⟨_,ph⟩ <;> simp [e,o,W1Odd,SiteScope.det_parentsAt,ph]
  have axes : vP1 t=x+u+u ∧ vP2 t=y+v ∧ vQ1 t=u ∧ vQ2 t=v := by
    refine ⟨?_,?_,?_,?_⟩
    all_goals ext <;> simp [x,y,u,v,t,vP1,vP2,vQ1,vQ2,parentsAt_append_singleton,
      Parents.step,Parents.current,Parents.combine,texV1Odd,texV1Even,texV2] <;> ring
  have odd : Band (x+u+u) (y+v) 0 0 (z-s) := by
    have h₀ := (odd_band w _).mp hStd
    have A : texV1Odd (SiteInduction.curO w)=x+u+u := by
      rw [←axes.1]; simp [t,vP1,parentsAt_append_singleton,Parents.step,SiteInduction.curO]
    have B : texV2 (SiteInduction.curO w)=y+v := by
      rw [←axes.2.1]; simp [t,vP2,parentsAt_append_singleton,Parents.step,SiteInduction.curO]
    rwa [A,B] at h₀
  have even (Z : Site) : Z∈evenTile g ↔ Band u v 0 0 Z := by
    simpa only [u,v,vQ1,vQ2,SiteInduction.curE,←(parents_of_regs w).2 g rg] using even_band g Z
  have head := (mixed _).mp hHead
  change Band (x+u) (y+v) 0 0 (z-h) ∨ Band (x+u) (y+v) 0 0 (z-h-(y+e • u)) at head
  have atBoth (up : Bool) :
      z-(if up then h+insideHead o x else s+insideStd o x y u) ∈ evenTile g := by
    let F := block (.afterOne up) (vP1 t) (vP2 t) (vQ1 t) (vQ2 t) e
    have C : Cover (fun i => (F i).mem z) := by
      cases w with
      | nil => exact (hn (Or.inl rfl)).elim
      | cons d ds =>
        cases up
        · exact physical (.afterOne false) d ds hn z AltParentLowerOneLowTests.cover
        · exact physical (.afterOne true) d ds hn z AltParentLowerOneHighTests.cover
    change Cover (fun i => (block (.afterOne up) (vP1 t) (vP2 t) (vQ1 t) (vQ2 t) e i).mem z) at C
    rw [axes.1,axes.2.1,axes.2.2.1,axes.2.2.2,phase] at C
    obtain ⟨S,H,H',G⟩ := locations o up x y u v
    unfold Cover at C
    beta_reduce at C
    rw [S,H,H',G] at C
    apply (even _).mpr
    apply C odd
    change Band (x+u) (y+v) 0 0 (z-h) ∨ Band (x+u) (y+v) 0 0 (z-(h+(y+(if o then -1 else 1 : ℤ) • u)))
    simpa only [phase,sub_sub] using head
  exact ⟨atBoth true,atBoth false⟩

private abbrev aPieces (D : JointData) (f : Word → JSlice) (w : Word) :=
  tileAltOddPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven)
    (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lOdd) w
private abbrev sPieces (D : JointData) (f : Word → JSlice) (w : Word) :=
  tileOddPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven)
    (fun u => (below f w u).lEven) w
private abbrev childPieces (D : JointData) (f : Word → JSlice) (w : Word) :=
  tileAltEvenPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven)
    (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lEven) w

private theorem entries (D : JointData) (f : Word → JSlice) (w g : Word) (rg : (regsAt w).2=some g) :
    let o := W1Odd w
    let c := headAt o (vP1 w) (vP2 w) (vQ1 w) (vQ2 w)
    let s := stdAt o (vP1 w) (vQ1 w)
    let p := insideHead o (vP1 w)
    let q := insideStd o (vP1 w) (vP2 w) (vQ1 w)
    let W := w++[Digit.one]
    (aPieces D f w)[4]?=some (stdPiece (f g).tEven p 0) ∧
    (sPieces D f w)[if o then 4 else 5]?=some (stdPiece (f g).tEven q (aP2 w)) ∧
    (childPieces D f W)[6]?=some (stdPiece (f w).aOdd c (aP2 w+aQ2 w)) ∧
    (childPieces D f W)[4]?=some (stdPiece (f w).tOdd s 0) := by
  have lg := regsAt_lt w g (Or.inr rg)
  have lw : w.length < (w++[Digit.one]).length := by simp
  have regs : regsAt (w++[Digit.one])=(some w,some w) := by rw [WeakStepPaper.regsAt_snoc]; rfl
  have ph : W1Odd (w++[Digit.one])= !W1Odd w := phase_snoc_one w
  dsimp only
  cases o : W1Odd w
  all_goals (simp [aPieces,sPieces,childPieces,tileOddPieces,tileAltOddPieces,tileAltEvenPieces,altTypeOf,
    regs,rg,regOdo,below_of_lt f w g lg,below_of_lt f (w++[Digit.one]) w lw,ph,o,headAt,stdAt,insideHead,insideStd,
    p0Aff,p0Off,offsetP0,altP0Coeff,altP1Coeff,altQ0Coeff,altOff,altAff,coeffOff,coeffAffine,aP2,aQ2,
    vP1,vP2,vQ1,vQ2,parentsAt_append_singleton,Parents.step,Parents.current,Parents.combine,texV1Odd,texV1Even,texV2,
    offsetA,pairAffine,Prod.mk_add_mk,Prod.mk_zero_zero]; ring)

/-- The seventh entry against the positive odd copy of the actual even alternate child
at every one exit from a non-base word. -/
theorem at_one_exit (D : JointData) (hS : D.S=WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (w : Word) (hg : GoodBelow D f (w++[Digit.one]).length) (hn : ¬IsBase w) :
    PairCompat (childPieces D f (w++[Digit.one])) 6 4 := by
  obtain ⟨_,⟨g,rg⟩⟩ := regs_some w hn
  have lw : w.length < (w++[Digit.one]).length := by simp
  have lg := lt_trans (regsAt_lt w g (Or.inr rg)) lw
  obtain ⟨_,_,tile,_⟩ := (hg w lw).1
  obtain ⟨_,pieces,_,_,_,_,_,_,_,_,dh,_⟩ := tile
  have domH : (f w).aOdd.dom=altOddT w := dh.trans (hB w).1
  have domS : (f w).tOdd.dom=oddTile w := by
    rw [(WeakStepAssembly.slice_domains D f w (hg w lw).1).1,hS]; rfl
  have domG : (f g).tEven.dom=evenTile g := by
    rw [(WeakStepAssembly.slice_domains D f g (hg g lg).1).2,hS]; rfl
  let o := W1Odd w
  let c := headAt o (vP1 w) (vP2 w) (vQ1 w) (vQ2 w)
  let d := stdAt o (vP1 w) (vQ1 w)
  let p := insideHead o (vP1 w)
  let q := insideStd o (vP1 w) (vP2 w) (vQ1 w)
  have off : c+p=d+q+vQ2 w := by
    cases phase : W1Odd w <;> simp [c,p,d,q,o,headAt,insideHead,stdAt,insideStd,phase] <;> abel
  have period : LatticeSelfCompatible (f g).tEven (vQ2 w) (aQ2 w) := by
    simpa only [vQ2,aQ2,←(parents_of_regs w).2 g rg,LatticeSelfCompatible]
      using WeakStepAssembly.translation_v2 _ _ _ _ (hg g lg).2.2.1.2.1
  obtain ⟨ip,iq,ih,is⟩ := entries D f w g rg
  have mixed := CorrectedAlternateRecursion.all_words CorrectedAlternateFirstExits.first MixedOrientedCoverage.mixed w hn false
  have comparison := AlternatePeriodComparison.adjacent_pieces (pieces hn).2.2.1 (pieces hn).1
    (stdPiece (f g).tEven p 0) (stdPiece (f g).tEven q (aP2 w))
    (List.mem_of_getElem? ip) (List.mem_of_getElem? iq) rfl rfl c d (aP2 w+aQ2 w) 0 (vQ2 w) (aQ2 w)
    period off (by change aP2 w+aQ2 w+0=0+aP2 w+aQ2 w; abel) (by
      intro z a b
      have h₁ : z-c ∈ (f w).aOdd.dom := mem_placed.mp a
      have h₂ : z-d ∈ (f w).tOdd.dom := mem_placed.mp b
      obtain ⟨left,right⟩ := cover w g hn rg mixed z (domH ▸ h₁) (domS ▸ h₂)
      refine ⟨mem_placed.mpr ?_,mem_placed.mpr ?_,by simp [stdPiece],by simp [stdPiece]⟩
      · change z-c-p ∈ (f g).tEven.dom
        rwa [domG,sub_sub]
      · change z-d-q ∈ (f g).tEven.dom
        rwa [domG,sub_sub])
  intro H S iH iS
  rw [ih,Option.some.injEq] at iH
  rw [is,Option.some.injEq] at iS
  subst H; subst S
  obtain ⟨k,hk⟩ := comparison
  exact ⟨k,fun z a b _ _ => hk z a b⟩

end FLatticePaper.Tiles.AltParentLowerOne
