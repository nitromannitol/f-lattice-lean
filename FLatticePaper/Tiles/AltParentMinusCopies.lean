import FLatticePaper.Tiles.AltParentMinusSites
import FLatticePaper.Tiles.AltParentSharedCopies

/-! Heights on the two subtiles shared with a horizontal-period translate of the standard parent. -/

namespace FLatticePaper.Tiles.AltParentMinusCopies

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily JointInduction JointGlue JointRot TileCompatInputs SurgicalDict SurgicalWeak SurgicalAlt
open CorrectedPlacementFrames AltParentMinusSites LCorrecProps
open FLatticePaper.Tiles.AltParentSharedSites (headCorner headOff)
open FLatticePaper.Tiles.AltParentSharedCopies (altE altO std headAff rise)

private def intermediate (f : Word → JSlice) (w : Word) (one : Bool) :=
  if one then (f w).tEven else (f w).tOdd
private def outer (f : Word → JSlice) (w q : Word) (one : Bool) :=
  if one then (f w).tEven else (f q).tEven
private def full (f : Word → JSlice) (p q : Word) (even : Bool) := if even then (f q).tEven else (f p).tOdd
private abbrev corrected (w : Word) (one head even : Bool) : Prop :=
  even=false ∧ w.getLast?=some Digit.two ∧ (head=true ∨ one=true)
private def inner (f : Word → JSlice) (w p q : Word) (one head even : Bool) :=
  if corrected w one head even then (f w.dropLast).lOdd one head else full f p q even
private def region (f : Word → JSlice) (w p q : Word) (one even : Bool) : Set Site :=
  if even then (f q).tEven.dom else {z | z ∈ (f p).tOdd.dom ∧ z ∈ sideSites p one (W1Odd w)}

private def firstPeriod (w : Word) (one : Bool) :=
  if one then vP1 w+vQ1 w else vP1 w+vQ1 w+vQ1 w
private def jCorner (w : Word) (one : Bool) :=
  headCorner w one+(if one then 0 else if W1Odd w then vP2 w-vQ1 w else vP2 w)
private def nextCorner (w : Word) (one : Bool) :=
  if one then negCorner w one else jCorner w one+(if W1Odd w then -(firstPeriod w one) else firstPeriod w one)

private def localAff (w : Word) (one even : Bool) :=
  if one then (if even then 0 else aQ2 w) else if even then aP2 w else 0
private def inHead (f : Word → JSlice) (w p q : Word) (one even : Bool) :=
  stdPiece (inner f w p q one true even) (localCorner w one even)
    (localAff w one even+(if one then 0 else aP2 w))
private def inJ (f : Word → JSlice) (w p q : Word) (one even : Bool) :=
  stdPiece (inner f w p q one false even) (headCorner w one+localCorner w one even-jCorner w one)
    (localAff w one even)
private def continued (f : Word → JSlice) (w q : Word) :=
  stdPiece (f q).tEven (negCorner w false-nextCorner w false) 0

private def hIdx (one even : Bool) : ℕ := if one then (if even then 4 else 2) else (if even then 5 else 1)
private def jIdx (one o even : Bool) : ℕ :=
  if one then (if even then 4 else 2) else (if even then (if o then 4 else 5) else 0)

set_option maxHeartbeats 400000 in
private theorem entries (D : JointData) (f : Word → JSlice) (w p q : Word) (one : Bool)
    (rp : (regsAt w).1=some p) (rq : (regsAt w).2=some q) :
    (∀ i, (altO D f w)[hIdx one i]?=some (inHead f w p q one i)) ∧
    (∀ i, (std D f w one)[jIdx one (W1Odd w) i]?=some (inJ f w p q one i)) ∧
    (std D f w false)[if W1Odd w then 3 else 2]?=some (continued f w q) ∧
    (altE D f (w++[exit one]))[6]?=some (stdPiece (f w).aOdd (headCorner w one) (headAff w one)) ∧
    (altE D f (w++[exit one]))[2]?=some (stdPiece (outer f w q one) (negCorner w one) (rise w)) := by
  have lp := regsAt_lt w p (Or.inl rp)
  have lq := regsAt_lt w q (Or.inr rq)
  have ld : w.dropLast.length<w.length := by simp only [List.length_dropLast]; omega
  have r : regsAt (w++[exit one])=(some w,if one then some w else some q) := by
    cases one <;> rw [WeakStepPaper.regsAt_snoc] <;> simp [exit,regStep,rq]
  have phase : W1Odd (w++[exit one])=if one then !W1Odd w else W1Odd w := by
    cases one
    · exact phase_snoc_two w
    · exact phase_snoc_one w
  cases one <;> cases o : W1Odd w <;> refine ⟨?_,?_,?_,?_,?_⟩
  all_goals try (intro i; cases i)
  all_goals by_cases hc : w.getLast?=some Digit.two
  all_goals simp_all [altO,AltParentSharedCopies.altE,std,tileAltOddPieces,tileAltEvenPieces,tileOddPieces,tileEvenPieces,
    inner,corrected,full,inHead,inJ,continued,outer,localAff,hIdx,jIdx,firstPeriod,jCorner,nextCorner,
    regOdo,below_of_lt f w p lp,below_of_lt f w q lq,below_of_lt f w w.dropLast ld,
    below_of_lt f (w++[Digit.one]) w (by simp),below_of_lt f (w++[Digit.two]) w (by simp),
    below_of_lt f (w++[Digit.two]) q (by simpa using lt_trans lq (show w.length<(w++[Digit.two]).length by simp)),
    altTypeOf,altP0Coeff,altP1Coeff,altQ0Coeff,altOff,altAff,coeffOff,coeffAffine,altShifts,
    q0Off,q0Aff,offsetQ0,p0Off,p0Aff,offsetP0,pairAffine,headAff,rise,headCorner,headOff,localCorner,
    relative,negCorner,negOff,aP2,aQ2,vP1,vP2,vQ1,vQ2,exit,parentsAt_append_singleton,
    Parents.step,Parents.current,Parents.combine,texV1Odd,texV1Even,texV2,offsetA,Prod.mk_add_mk,Prod.mk_zero_zero] <;>
    first | rfl | ring1 | (congr 1 <;> ext <;> simp <;> ring1)

private theorem local_values (D : JointData) (hL : D.lSides=paperLSides) (f : Word → JSlice)
    (w p q : Word) (one head even : Bool) (hn : ¬ IsBase w) (rp : (regsAt w).1=some p)
    (hg : GoodBelow D f (w++[exit one]).length) :
    ∃ k : ℤ, ∀ z ∈ region f w p q one even, z ∈ (inner f w p q one head even).dom ∧
      (inner f w p q one head even).val z=(full f p q even).val z+k := by
  by_cases hc : corrected w one head even
  · have hcopy := hc
    obtain ⟨hi,last,_⟩ := hcopy
    subst even
    have eqr : (regsAt w).1=some w.dropLast := by
      conv_lhs => rw [eq_dropLast_append last,WeakStepPaper.regsAt_snoc]
      rfl
    have pp : p=w.dropLast := Option.some.inj (rp.symm.trans eqr)
    subst p
    have ph : W1Odd w=W1Odd w.dropLast := by
      conv_lhs => rw [eq_dropLast_append last]
      exact phase_snoc_two w.dropLast
    have inSide : side one (W1Odd w) ∈ paperLSides true (W1Odd w.dropLast) one head := by
      rw [ph]
      cases (W1Odd w.dropLast) <;> cases one <;> cases head <;> decide
    have lt := regsAt_lt w w.dropLast (Or.inl rp)
    have L := (hg w.dropLast (lt_trans lt (show w.length<(w++[exit one]).length by simp))).1.2.2.2
    obtain ⟨k,hk⟩ := (L.1 one head (oddLDefined_dropLast hn last)).2.2
    rw [hL] at hk
    refine ⟨k,?_⟩
    intro z hz
    have sd : z ∈ sideSites w.dropLast one (W1Odd w) := hz.2
    obtain ⟨lz,_,v⟩ := hk _ inSide z sd
    simpa only [inner,if_pos hc,full,Bool.false_eq_true,if_false] using And.intro lz v
  · refine ⟨0,?_⟩
    intro z hz
    have h : z ∈ (full f p q even).dom := by
      cases even
      · exact hz.1
      · exact hz
    simpa [inner,hc] using h

private theorem neighboring (w : Word) (one : Bool) :
    nextCorner w one=jCorner w one+firstPeriod w one ∨
      jCorner w one=nextCorner w one+firstPeriod w one := by
  cases one <;> cases o : W1Odd w
  all_goals first
    | left; simp [nextCorner,jCorner,negCorner,negOff,headCorner,headOff,firstPeriod,o] <;> abel1
    | right; simp [nextCorner,jCorner,negCorner,negOff,headCorner,headOff,firstPeriod,o]; all_goals abel1

private theorem period_difference {J : PartialOdometer} {u v a : Site} (tr : TileTranslation J u v a)
    (c d t : Site) (adj : d=c+u ∨ c=d+u) :
    ∃ K : ℤ, ∀ z ∈ (stdPiece J c t).placed, z ∈ (stdPiece J d t).placed →
      pieceVal (stdPiece J c t) z-pieceVal (stdPiece J d t) z=K := by
  obtain ⟨α,β,_,h,_⟩ := tr
  have law (z : Site) (hz : z ∈ J.dom) (hy : z+u ∈ J.dom) :
      J.val (z+u)-J.val z-dotS 0 z=dotS α u := by
    have H := h z hz hy
    simp only [normed,dotS,Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero] at H ⊢
    linear_combination H
  rcases adj with hd|hc
  · exact ⟨dotS α u-dotS 0 d,fun z hz hy => AlternatePeriodComparison.placed_difference law
      (stdPiece J c t) (stdPiece J d t) rfl rfl hd (by simp [stdPiece]) z hz hy⟩
  · refine ⟨-(dotS α u-dotS 0 c),?_⟩
    intro z hz hy
    have H := AlternatePeriodComparison.placed_difference law (stdPiece J d t) (stdPiece J c t)
      rfl rfl hc (by simp [stdPiece]) z hy hz
    change _=dotS α u-dotS 0 c at H
    omega

private theorem on_continued (D : JointData) (f : Word → JSlice) (w q : Word) (one : Bool)
    (hw : RespectsPieces (f w).tOdd (std D f w false)) (hq : continued f w q ∈ std D f w false) :
    ∃ k : ℤ, ∀ z ∈ (stdPiece (outer f w q one) (negCorner w one) (rise w)).placed,
      z ∈ (stdPiece (intermediate f w one) (nextCorner w one) (rise w)).placed ∧
      pieceVal (stdPiece (intermediate f w one) (nextCorner w one) (rise w)) z-
        pieceVal (stdPiece (outer f w q one) (negCorner w one) (rise w)) z=k := by
  cases one
  · obtain ⟨b,hb⟩ := hw.2 (continued f w q) hq
    refine ⟨b,?_⟩
    intro z hz
    have zq : z-negCorner w false ∈ (f q).tEven.dom := mem_placed.mp hz
    let c := nextCorner w false
    have eq : z-c-(negCorner w false-c)=z-negCorner w false := by abel
    have m : z-c ∈ (continued f w q).placed := mem_placed.mpr (eq.symm ▸ zq)
    have val := hb _ m (by simp [continued,stdPiece])
    change (f w).tOdd.val (z-c)=(f q).tEven.val (z-c-(negCorner w false-c))+dotS 0 (z-c)+b at val
    rw [eq] at val
    constructor
    · apply mem_placed.mpr
      change z-c ∈ (f w).tOdd.dom
      rw [hw.1]
      exact JointGlue.mem_pieceUnion.mpr ⟨_,hq,m⟩
    · change (f w).tOdd.val (z-c)+dotS (rise w) z-((f q).tEven.val (z-negCorner w false)+dotS (rise w) z)=b
      simp [dotS] at val
      omega
  · exact ⟨0,fun z hz => ⟨hz,sub_self _⟩⟩

/-- At both exits the negative even copy has one additive difference against the alternate parent. -/
theorem at_exit (D : JointData) (hS : D.S=WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (hL : D.lSides=paperLSides) (f : Word → JSlice) (w : Word) (one : Bool)
    (hg : GoodBelow D f (w++[exit one]).length) (hn : ¬ IsBase w) :
    PairCompat (altE D f (w++[exit one])) 6 2 := by
  obtain ⟨⟨p,rp⟩,⟨q,rq⟩⟩ := regs_some w hn
  have lw : w.length<(w++[exit one]).length := by simp
  have lp := regsAt_lt w p (Or.inl rp)
  have lq := regsAt_lt w q (Or.inr rq)
  obtain ⟨_,_,tile,_⟩ := (hg w lw).1
  obtain ⟨_,parts,_,_,_,_,_,_,_,eve,had,_⟩ := tile
  have hDom := had.trans (hB w).1
  have oldP : (f p).tOdd.dom=oddTile p := by
    rw [(WeakStepAssembly.slice_domains D f p (hg p (lt_trans lp lw)).1).1,hS]; rfl
  have oldQ : (f q).tEven.dom=evenTile q := by
    rw [(WeakStepAssembly.slice_domains D f q (hg q (lt_trans lq lw)).1).2,hS]; rfl
  have dS : (outer f w q one).dom=(if one then evenTile w else evenTile q) := by
    rw [hS] at eve
    cases one <;> first | exact oldQ | exact eve
  obtain ⟨cornP,cornQ⟩ := stdCorners_reg D f w hn (fun u lt => (hg u (lt_trans lt lw)).1)
  simp only [rp,rq,regOdo,below_of_lt f w p lp,below_of_lt f w q lq] at cornP cornQ
  obtain ⟨pH,pJ,cont,H,S⟩ := entries D f w p q one rp rq
  have jStd : RespectsPieces (intermediate f w one) (std D f w one) := by
    cases one
    · exact (parts hn).1
    · exact (parts hn).2.1
  let c := headCorner w one
  let j := jCorner w one
  let R := fun (i : Bool) => {z : Site | z-(c+localCorner w one i) ∈ region f w p q one i}
  let J := stdPiece (intermediate f w one) j (rise w)
  let J' := stdPiece (intermediate f w one) (nextCorner w one) (rise w)
  let A := stdPiece (f w).aOdd c (headAff w one)
  let B := stdPiece (outer f w q one) (negCorner w one) (rise w)
  have vals (i : Bool) : ∃ k : ℤ, ∀ z ∈ R i, z ∈ J.placed ∧ pieceVal J z-pieceVal A z=k := by
    obtain ⟨bJ,jv⟩ := local_values D hL f w p q one false i hn rp hg
    obtain ⟨bH,hv⟩ := local_values D hL f w p q one true i hn rp hg
    apply AltParentLocalDifferences.from_subpieces jStd (parts hn).2.2.1
      (inJ f w p q one i) (inHead f w p q one i) (List.mem_of_getElem? (pJ i))
      (List.mem_of_getElem? (pH i)) rfl rfl j c (rise w) (headAff w one) (c+localCorner w one i)
      (show j+(c+localCorner w one i-j)=c+localCorner w one i by abel) rfl
      (show rise w+localAff w one i=headAff w one+(localAff w one i+(if one then 0 else aP2 w)) by
        cases one <;> (simp [headAff,rise]; all_goals abel))
      (region f w p q one i) (bJ-bH)
    intro x hx
    obtain ⟨j₁,j₂⟩ := jv x hx
    obtain ⟨h₁,h₂⟩ := hv x hx
    exact ⟨j₁,h₁,by change (inner f w p q one false i).val x-(inner f w p q one true i).val x=_; omega⟩
  choose k hk using vals
  obtain ⟨z₀,h₀,h₁⟩ := AltParentMinusSites.anchor w p one rp c (f p).tOdd (f q).tEven cornP cornQ
  have same := ((hk true z₀ h₁).2).symm.trans (hk false z₀ h₀).2
  have mixed := CorrectedAlternateRecursion.all_words CorrectedAlternateFirstExits.first MixedOrientedCoverage.mixed w hn false
  have cover (z : Site) (ha : z ∈ A.placed) (hb : z ∈ B.placed) : ∃ i, z ∈ R i := by
    have H' : z-c ∈ (f w).aOdd.dom := mem_placed.mp ha
    have S' : z-negCorner w one ∈ (outer f w q one).dom := mem_placed.mp hb
    rcases AltParentMinusSites.cover w p q one hn rp rq mixed z (by rw [hDom] at H'; exact H') (dS ▸ S') with ⟨g,l⟩|q'
    · exact ⟨false,oldP.symm ▸ g,l⟩
    · exact ⟨true,by simp only [R,Set.mem_setOf_eq,region,↓reduceIte,Finset.mem_coe,oldQ]; exact q'⟩
  have trans : ∃ b : ℤ, ∀ z ∈ J.placed, z ∈ J'.placed → pieceVal J z-pieceVal J' z=b := by
    have step := (hg w lw).2.2.1
    cases one
    · have tr := step.1
      have u : texV1Odd ((parentsAt w).current .odd)=firstPeriod w false := by
        ext <;> simp [firstPeriod,vP1,vQ1,Parents.current,Parents.combine,texV1Odd,texV1Even] <;> ring
      rw [u] at tr
      exact period_difference tr _ _ _ (neighboring w false)
    · have tr := step.2.1
      have u : texV1Even ((parentsAt w).current .even)=firstPeriod w true := by
        ext <;> simp [firstPeriod,vP1,vQ1,Parents.current,Parents.combine,texV1Odd,texV1Even]
      rw [u] at tr
      exact period_difference tr _ _ _ (neighboring w true)
  obtain ⟨t,ht⟩ := trans
  obtain ⟨b,hb⟩ := on_continued D f w q one (parts hn).1 (List.mem_of_getElem? cont)
  intro P Q eP eQ
  rw [H,Option.some.injEq] at eP
  rw [S,Option.some.injEq] at eQ
  subst P; subst Q
  refine ⟨t+b-k false,?_⟩
  intro z ha hs _ _
  obtain ⟨i,hi⟩ := cover z ha hs
  obtain ⟨jz,je⟩ := hk i z hi
  obtain ⟨jz',be⟩ := hb z hs
  have pe := ht z jz jz'
  have ki : k i=k false := by cases i <;> first | rfl | exact same
  change pieceVal J' z-pieceVal B z=b at be
  change pieceVal A z-pieceVal B z=_
  omega

end FLatticePaper.Tiles.AltParentMinusCopies
