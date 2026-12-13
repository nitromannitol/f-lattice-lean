import FLatticePaper.Tiles.AltParentRetainedSites
import FLatticePaper.Tiles.AltParentLocalDifferences
import FLatticePaper.Tiles.AlternatePeriodComparison
import FLatticePaper.Tiles.CorrectedAlternateFirstExits
import FLatticePaper.Tiles.MixedOrientedCoverage

/-! Local height agreement on the two common grandparents in Case 3. -/

namespace FLatticePaper.Tiles.AltParentSharedCopies

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily JointGlue JointRot JointInduction SurgicalDict SurgicalWeak SurgicalAlt TileCompatInputs
open CorrectedPlacementFrames AltParentSharedSites LCorrecProps

abbrev altO (D : JointData) (f : Word → JSlice) (w : Word) :=
  tileAltOddPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven)
    (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lOdd) w
abbrev std (D : JointData) (f : Word → JSlice) (w : Word) (one : Bool) := if one then
  tileEvenPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) (fun u => (below f w u).lOdd) w
  else tileOddPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) (fun u => (below f w u).lEven) w
abbrev altE (D : JointData) (f : Word → JSlice) (w : Word) :=
  tileAltEvenPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven)
    (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lEven) w

private abbrev transverse (w : Word) := vP2 w+vQ2 w
abbrev rise (w : Word) := aP2 w+aQ2 w
def headAff (w : Word) (one : Bool) := if one then rise w else aQ2 w
private def grand (f : Word → JSlice) (p q : Word) (second : Bool) :=
  if second then (f q).tEven else (f p).tOdd
private def aff (w : Word) (second : Bool) := if second then aP2 w+aP2 w else rise w
private def sourceOdo (f : Word → JSlice) (w : Word) (one : Bool) := if one then (f w).tEven else (f w).tOdd

private abbrev inHead (f : Word → JSlice) (w p q : Word) (i : Bool) :=
  stdPiece (grand f p q i) (transverse w+grandCorner w i) (aff w i)
private abbrev short (w : Word) (one i : Bool) : Prop := one=false ∧ i=true ∧ w.getLast?=some Digit.three

private def selected (f : Word → JSlice) (w p q : Word) (one i : Bool) :=
  if short w one i then (f w.dropLast).lEven false false else grand f p q i

private def region (f : Word → JSlice) (w p q : Word) (one i : Bool) : Set Site :=
  if short w one i then {x | x ∈ AltParentRetainedSites.top q} else (grand f p q i).dom

private abbrev inStd (f : Word → JSlice) (w p q : Word) (one i : Bool) :=
  stdPiece (selected f w p q one i) (headCorner w one+grandCorner w i-stdCorner w one)
    (headAff w one-rise w+aff w i)

private def idx (one odd second : Bool) : ℕ :=
  if one then (if second then 5 else 3) else (if second then (if odd then 5 else 4) else 1)

set_option maxHeartbeats 400000 in
private theorem entries (D : JointData) (f : Word → JSlice) (w p q : Word) (one : Bool)
    (rp : (regsAt w).1=some p) (rq : (regsAt w).2=some q) :
    (∀ i : Bool, (altO D f w)[if i then 5 else 3]?=some (inHead f w p q i)) ∧
    (∀ i : Bool, (std D f w one)[idx one (W1Odd w) i]?=some (inStd f w p q one i)) ∧
    (altE D f (w++[exit one]))[6]?=some (stdPiece (f w).aOdd (headCorner w one) (headAff w one)) ∧
    (altE D f (w++[exit one]))[if one then 0 else 4]?=some (stdPiece (sourceOdo f w one) (stdCorner w one) 0) := by
  have lp := regsAt_lt w p (Or.inl rp)
  have lq := regsAt_lt w q (Or.inr rq)
  have wd : w.dropLast.length<w.length := by simp only [List.length_dropLast]; omega
  have lw : w.length<(w++[exit one]).length := by simp
  have r : regsAt (w++[exit one])=(some w,if one then some w else some q) := by
    cases one <;> rw [WeakStepPaper.regsAt_snoc] <;> simp [exit,regStep,rq]
  have phase : W1Odd (w++[exit one])=if one then !W1Odd w else W1Odd w := by
    cases one
    · exact phase_snoc_two w
    · exact phase_snoc_one w
  cases one <;> cases o : W1Odd w <;> refine ⟨?_,?_,?_,?_⟩
  all_goals try (intro i; cases i)
  all_goals by_cases last : w.getLast?=some Digit.three
  all_goals simp_all [altO,altE,std,tileAltOddPieces,tileAltEvenPieces,tileOddPieces,tileEvenPieces,
    idx,sourceOdo,regOdo,short,selected,below_of_lt f w w.dropLast wd,below_of_lt f w p lp,below_of_lt f w q lq,
    below_of_lt f (w++[Digit.one]) w (by simp),below_of_lt f (w++[Digit.two]) w (by simp),
    below_of_lt f (w++[Digit.two]) q (by simpa using lt_trans lq (show w.length<(w++[Digit.two]).length by simp)),
    altTypeOf,altP0Coeff,altP1Coeff,altQ0Coeff,altOff,altAff,coeffOff,coeffAffine,altShifts,
    q0Off,q0Aff,offsetQ0,p0Off,p0Aff,offsetP0,pairAffine,grand,aff,headAff,inHead,inStd,
    headCorner,stdCorner,grandCorner,headOff,stdOff,relative,transverse,rise,aP2,aQ2,vP1,vP2,vQ1,vQ2,
    exit,parentsAt_append_singleton,Parents.step,Parents.current,Parents.combine,
    texV1Odd,texV1Even,texV2,offsetA,Prod.mk_add_mk,Prod.mk_zero_zero] <;> ring

private theorem common_corner (f : Word → JSlice) (w p q : Word) (c : Site)
    (P : StdCorners (f p).tOdd (vP1 w) (vP2 w)) (Q : StdCorners (f q).tEven (vQ1 w) (vQ2 w)) :
    ∃ z : Site, z-(c+grandCorner w false) ∈ (f p).tOdd.dom ∧ z-(c+grandCorner w true) ∈ (f q).tEven.dom := by
  cases o : W1Odd w
  · refine ⟨c+grandCorner w false+(vP1 w+vP2 w+(1,-1)),?_,?_⟩
    · simpa only [add_sub_cancel_left] using P.cD
    · convert Q.cY1i using 1
      simp [grandCorner,relative,o]
      abel
  · refine ⟨c+grandCorner w false+(vP2 w+(1,-1)),?_,?_⟩
    · simpa only [add_sub_cancel_left] using P.cY1i
    · convert Q.cD using 1
      simp [grandCorner,relative,o]
      abel

private theorem local_values (D : JointData) (f : Word → JSlice) (w p q : Word) (one i : Bool)
    (hn : ¬ IsBase w) (rq : (regsAt w).2=some q) (hg : GoodBelow D f (w++[exit one]).length)
    (sides : one=false → w.getLast?=some Digit.three → D.lSides=paperLSides) :
    ∃ k : ℤ, ∀ z ∈ region f w p q one i, z ∈ (grand f p q i).dom ∧
      z ∈ (selected f w p q one i).dom ∧ (grand f p q i).val z-(selected f w p q one i).val z=k := by
  by_cases hc : short w one i
  · obtain ⟨rfl,rfl,last⟩ := hc
    have eqr : (regsAt w).2=some w.dropLast := by
      conv_lhs => rw [eq_dropLast_append last,WeakStepPaper.regsAt_snoc]
      rfl
    have qq : q=w.dropLast := Option.some.inj (rq.symm.trans eqr)
    subst q
    have lq := regsAt_lt w w.dropLast (Or.inr rq)
    have L := (hg w.dropLast (lt_trans lq (show w.length<(w++[exit false]).length by simp))).1.2.2.2
    obtain ⟨k,hk⟩ := (L.2 false false (evenLDefined_dropLast hn last)).2.2
    rw [sides rfl last] at hk
    refine ⟨-k,?_⟩
    intro z hz
    have ztop : z ∈ AltParentRetainedSites.top w.dropLast := by simpa [region,short,last] using hz
    obtain ⟨lz,qz,v⟩ := hk .hMinus (by simp [paperLSides]) z ztop
    simpa [selected,short,last,grand] using And.intro qz (And.intro lz (show
      (f w.dropLast).tEven.val z-((f w.dropLast).lEven false false).val z= -k by omega))
  · refine ⟨0,?_⟩
    intro z hz
    have h : z ∈ (grand f p q i).dom := by simpa [region,hc] using hz
    simpa [selected,hc] using h

private theorem at_exit (D : JointData) (hS : D.S=WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (w : Word) (one : Bool) (hg : GoodBelow D f (w++[exit one]).length)
    (hn : ¬ IsBase w) (sides : one=false → w.getLast?=some Digit.three → D.lSides=paperLSides) :
    PairCompat (altE D f (w++[exit one])) 6 (if one then 0 else 4) := by
  obtain ⟨⟨p,rp⟩,⟨q,rq⟩⟩ := regs_some w hn
  have lw : w.length<(w++[exit one]).length := by simp
  have lp := regsAt_lt w p (Or.inl rp)
  have lq := regsAt_lt w q (Or.inr rq)
  obtain ⟨_,_,tile,_⟩ := (hg w lw).1
  obtain ⟨_,parts,_,_,_,_,_,_,domO,domE,domH,_⟩ := tile
  have standard : (sourceOdo f w one).dom=(if one then evenTile w else oddTile w) := by
    rw [hS] at domO domE
    cases one <;> assumption
  have head : (f w).aOdd.dom=altOddT w := domH.trans (hB w).1
  have oldP : (f p).tOdd.dom=oddTile p := by
    rw [(WeakStepAssembly.slice_domains D f p (hg p (lt_trans lp lw)).1).1,hS]; rfl
  have oldQ : (f q).tEven.dom=evenTile q := by
    rw [(WeakStepAssembly.slice_domains D f q (hg q (lt_trans lq lw)).1).2,hS]; rfl
  obtain ⟨cornP,cornQ⟩ := stdCorners_reg D f w hn (fun u lt => (hg u (lt_trans lt lw)).1)
  simp only [rp,rq,regOdo,below_of_lt f w p lp,below_of_lt f w q lq] at cornP cornQ
  obtain ⟨ip,iq,iH,iS⟩ := entries D f w p q one rp rq
  obtain ⟨_,_,_,_,self⟩ := (hg w lw).2
  have period : LatticeSelfCompatible (f w).aOdd (transverse w) (rise w) := by
    have v : texV2 ((parentsAt w).current .odd)=transverse w := by
      ext <;> simp [transverse,vP2,vQ2,Parents.current,Parents.combine,texV2] <;> ring
    have a : offsetA ((parentsAt w).current .odd).num ((parentsAt w).current .odd).den true=rise w := by
      ext <;> simp [rise,aP2,aQ2,Parents.current,Parents.combine,offsetA]
      all_goals ring
    rw [←v,←a]; exact self.1.2
  have respects : RespectsPieces (sourceOdo f w one) (std D f w one) := by
    cases one
    · exact (parts hn).1
    · exact (parts hn).2.1
  let c := headCorner w one
  let d := stdCorner w one
  let R := fun (i : Bool) => {z : Site | z-(c+grandCorner w i) ∈ region f w p q one i}
  have mixed := CorrectedAlternateRecursion.all_words CorrectedAlternateFirstExits.first MixedOrientedCoverage.mixed w hn false
  have values (i : Bool) : ∃ b : ℤ, ∀ z ∈ R i, z ∈ (stdPiece (f w).aOdd (c-transverse w) (headAff w one-rise w)).placed ∧
      pieceVal (stdPiece (f w).aOdd (c-transverse w) (headAff w one-rise w)) z-
        pieceVal (stdPiece (sourceOdo f w one) d 0) z=b := by
    obtain ⟨k,hk⟩ := local_values D f w p q one i hn rq hg sides
    exact AltParentLocalDifferences.from_subpieces (parts hn).2.2.1 respects (inHead f w p q i)
      (inStd f w p q one i) (List.mem_of_getElem? (ip i)) (List.mem_of_getElem? (iq i)) rfl rfl
      (c-transverse w) d (headAff w one-rise w) 0 (c+grandCorner w i)
      (show c-transverse w+(transverse w+grandCorner w i)=c+grandCorner w i by abel)
      (show d+(c+grandCorner w i-d)=c+grandCorner w i by abel)
      (show headAff w one-rise w+aff w i=0+(headAff w one-rise w+aff w i) by simp)
      (region f w p q one i) k hk
  have meet : ∃ z, z ∈ R false ∧ z ∈ R true := by
    by_cases hc : short w one true
    · obtain ⟨rfl,_,last⟩ := hc
      simpa [R,region,grand,short,last] using AltParentRetainedSites.anchor w q rq c (f p).tOdd cornP
    · have hc' : ¬(one=false ∧ w.getLast?=some Digit.three) := by simpa [short] using hc
      simpa [R,region,grand,short,hc'] using common_corner f w p q c cornP cornQ
  have comparison := AltParentLocalDifferences.translate (c:=c) (d:=d) (s:=headAff w one) (t:=0)
    period R values meet (by
      intro z left right
      have H : z-c ∈ (f w).aOdd.dom := mem_placed.mp left
      have S : z-d ∈ (sourceOdo f w one).dom := mem_placed.mp right
      by_cases hc : short w one true
      · obtain ⟨rfl,_,last⟩ := hc
        have keep := AltParentRetainedSites.cover w p q hn rp rq mixed z (head ▸ H)
          (by rw [standard] at S; simpa using S)
        simpa [R,region,short,last,grand,oldP] using keep
      · have keep := AltParentSharedSites.cover w p q one hn rp rq mixed z (head ▸ H) (standard ▸ S)
        have hc' : ¬(one=false ∧ w.getLast?=some Digit.three) := by simpa [short] using hc
        simpa [R,region,short,hc',grand,oldP,oldQ] using keep)
  intro H S eqH eqS
  rw [iH,Option.some.injEq] at eqH
  rw [iS,Option.some.injEq] at eqS
  subst H; subst S
  obtain ⟨K,agree⟩ := comparison
  exact ⟨K,fun z a b _ _ => agree z a b⟩

/-- Every one exit from a non-base predecessor has local agreement at entries six and zero. -/
theorem at_one_exit (D : JointData) (hS : D.S=WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (w : Word) (hg : GoodBelow D f (w++[Digit.one]).length) (hn : ¬ IsBase w) :
    PairCompat (altE D f (w++[Digit.one])) 6 0 :=
  at_exit D hS hB f w true hg hn (fun bad => by cases bad)

/-- At a two exit where the selected negative even grandparent is full, the seventh entry
agrees with the positive odd copy. -/
theorem at_two_exit_of_full (D : JointData) (hS : D.S=WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (w : Word) (hg : GoodBelow D f (w++[Digit.two]).length)
    (hn : ¬ IsBase w) (full : w.getLast? ≠ some Digit.three) :
    PairCompat (altE D f (w++[Digit.two])) 6 4 :=
  at_exit D hS hB f w false hg hn (fun _ last => (full last).elim)

/-- At every two exit the seventh entry agrees with the positive odd copy, including the shortened even grandparent. -/
theorem at_two_exit (D : JointData) (hS : D.S=WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (hL : D.lSides=paperLSides) (f : Word → JSlice) (w : Word)
    (hg : GoodBelow D f (w++[Digit.two]).length) (hn : ¬ IsBase w) :
    PairCompat (altE D f (w++[Digit.two])) 6 4 :=
  at_exit D hS hB f w false hg hn (fun _ _ => hL)

end FLatticePaper.Tiles.AltParentSharedCopies
