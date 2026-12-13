import FLatticePaper.Tiles.CorrectedHeadHeights
import FLatticePaper.Tiles.CorrectedFootSeparation
import FLatticePaper.Tiles.CorrectedAlternateFirstExits
import FLatticePaper.Tiles.MixedOrientedCoverage
import FLatticePaper.Tiles.WeakStepAssembly

/-! The two L entries of both corrected children at a non-base head register. -/

namespace FLatticePaper.Tiles.CorrectedRegularHeads

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalDict SurgicalWeak SurgicalAlt
open CorrectedEvenPlacement CorrectedHeadColumn CorrectedPlacementFrames CorrectedPlacedDiagram
open CorrectedPlacedSources CorrectedChildColumns CorrectedHeadHeights CorrectedFootSeparation
open LCorrecProps LCorrecRecursion

private abbrev count (v : Word) (long : Bool) := 2*length v-if long then 0 else 1

private theorem data (D : JointData) (hS : D.S=WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hg : GoodBelow D f (v++[Digit.three]).length) (hn : ¬IsBase (stemPrefix v)) :
    let t := stemPrefix v
    let O := fun u => (below f v u).tOdd
    let E := fun u => (below f v u).tEven
    let AO := fun u => (below f v u).aOdd
    let AE := fun u => (below f v u).aEven
    (regOdo D.S O E (regsAt t).1 true).dom=stemE t ∧
    (regOdo D.S O E (regsAt t).2 false).dom=bridgeE t ∧
    (regOdo D.S AO AE (regsAt t).1 true).dom=headE t := by
  intro t O E AO AE
  obtain ⟨⟨u,ru⟩,⟨w,rw'⟩⟩ := regs_some t hn
  have bound := stripTrailing_length_le .three v
  have lu := lt_of_lt_of_le (regsAt_lt t u (Or.inl ru)) bound
  have lw := lt_of_lt_of_le (regsAt_lt t w (Or.inr rw')) bound
  have lv : v.length<(v++[Digit.three]).length := by simp
  have u₀ := (hg u (lt_trans lu lv)).1
  have w₀ := (hg w (lt_trans lw lv)).1
  have od := (WeakStepAssembly.slice_domains D f u u₀).1
  have ev := (WeakStepAssembly.slice_domains D f w w₀).2
  rw [hS] at od ev
  obtain ⟨_,_,_,_,_,_,_,_,_,_,dom,_⟩ := u₀.2.2.1
  simp only [stemE,bridgeE,headE,ru,rw',regOdo,O,E,AO,below_of_lt f v u lu,below_of_lt f v w lw,domOdo]
  exact ⟨od,ev,dom.trans (hB u).1⟩

private theorem partition (D : JointData) (hS : D.S=WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hg : GoodBelow D f (v++[Digit.three]).length) (hv : EvenLDefined v)
    (hn : ¬IsBase (stemPrefix v)) (plus long : Bool) (z : Site) (hz : z ∈ (outer f v plus long).placed) :
    z-evenOff v plus long ∈ evenFoot v plus ∨ ∃ i<count v long, z ∈ (head D f v long plus i).placed := by
  obtain ⟨stem,bridge,_⟩ := data D hS hB f v hg hn
  let t := stemPrefix v
  have small : enlarged v=false := by
    cases d : enlarged v with
    | false => rfl
    | true =>
      simp only [enlarged,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at d
      exact (hn (Or.inr (Or.inr d.2))).elim
  have small' : (!(stripTrailing Digit.three v).isEmpty &&
      (stripTrailing Digit.three v).all (fun d => decide (d=Digit.two)))=false := small
  have lv : v.length<(v++[Digit.three]).length := by simp
  have L := (((hg v lv).1.2.2.2).2 plus long hv).1
  have inside : z-evenOff v plus long ∈ ((f v).lEven plus long).dom := mem_placed.mp hz
  rw [L.1,evenLPieces_split,mem_pieceUnion] at inside
  obtain ⟨p,member,placed⟩ := inside
  simp only [List.mem_append] at member
  rcases member with (st|mid)|hd
  · left
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp st
    unfold evenFoot
    apply mem_pieceUnion.mpr
    refine ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨j,hj,rfl⟩),mem_placed.mpr ?_⟩
    have atSite := mem_placed.mp placed
    change _ ∈ (regOdo D.S _ _ (regsAt (stemPrefix v)).1 true).dom at atSite
    rw [stem] at atSite
    exact atSite
  · left
    have singleton (S : WeakData) (O E : Word → PartialOdometer) :
        eMid S O E v plus=[stdPiece (regOdo S O E (regsAt t).2 false)
          (evenLInitOff v plus+altOff t ((trailingCount Digit.three v : ℤ) • (eK v plus).1+(eK v plus).2.1))
          (evenLInitAff v plus+altAff t ((trailingCount Digit.three v : ℤ) • (eK v plus).1+(eK v plus).2.1))] := by
      simp [t,eMid,stemPrefix,small']
    rw [singleton,List.mem_singleton] at mid
    subst p
    unfold evenFoot
    rw [singleton]
    apply mem_pieceUnion.mpr
    refine ⟨_,List.mem_append_right _ (List.mem_singleton.mpr rfl),mem_placed.mpr ?_⟩
    have atSite := mem_placed.mp placed
    change _ ∈ (regOdo D.S _ _ (regsAt t).2 false).dom at atSite
    rw [bridge] at atSite
    exact atSite
  · right
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
    refine ⟨i,List.mem_range.mp hi,mem_placed.mpr ?_⟩
    have atSite := mem_placed.mp placed
    let p := eHead D.S (fun u => (below f v u).tOdd) (fun u => (below f v u).tEven)
      (fun u => (below f v u).aOdd) (fun u => (below f v u).aEven) v plus i
    change z-(p.off+evenOff v plus long) ∈ p.odo.dom
    rw [show z-(p.off+evenOff v plus long)=z-evenOff v plus long-p.off by abel]
    exact atSite

private theorem end_mem (D : JointData) (hS : D.S=WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v w : Word) (one long high : Bool) (pre : stemPrefix v=w++[exit one])
    (hg : GoodBelow D f (v++[Digit.three]).length) (np : ¬ IsBase (stemPrefix v))
    (pair : HeadPair v one (-(parentsAt w).odd.det (parentsAt w).even)) (z : Site) :
    let g := periods v
    let e := -(parentsAt w).odd.det (parentsAt w).even
    let B := diagram g (length v) one e long
    let Z := z+g.origin (W1Odd v) long
    z ∈ (head D f v long true (if high then count v long else 0)).placed →
      (endBlock (B 7) high).mem Z ∨ (endBlock (B 8) high).mem Z := by
  intro g e B Z given
  let I := if high then count v long else 0
  let h := g.head (W1Odd v) (!one)
  let o := g.origin (W1Odd v) long
  let initial := (head D f v long true 0).off
  have phase : decide (CorrectedRegisterDiagram.orientation one e≠1)=W1Odd v := by
    rw [orientation_phase v w one pre]; cases W1Odd v <;> decide
  have two : decide ((stemPrefix v).getLast?=some Digit.two)= !one := by rw [pre]; cases one <;> simp [exit]
  have c : initial+o=h := by
    have atZero := head_offset v long
    rw [two] at atZero
    exact atZero
  have off : (head D f v long true I).off=initial+(I : ℤ) • g.b := (stride D f v long true I).1
  have H := mem_placed.mp given
  change z-(head D f v long true I).off ∈
    (regOdo D.S _ _ (regsAt (stemPrefix v)).1 true).dom at H
  rw [(data D hS hB f v hg np).2.2,off] at H
  have inside := (pair _).mp H
  change CorrectedCellsBands.Band (sibling g one) g.b 0 0 (z-(initial+(I : ℤ) • g.b)) ∨
    CorrectedCellsBands.Band (sibling g one) g.b 0 0 (z-(initial+(I : ℤ) • g.b)-gap g one e) at inside
  have eq (s : Site) : Z-(h+s+(I : ℤ) • g.b)=z-(initial+(I : ℤ) • g.b)-s := by
    rw [←c]; dsimp only [Z,o]; abel
  have placement (k : ℕ) (s : Site) (bk : B k=⟨h+s,sibling g one,g.b,0,count v long⟩) :
      (endBlock (B k) high).mem Z ↔ CorrectedCellsBands.Band (sibling g one) g.b 0 0 (z-(initial+(I : ℤ) • g.b)-s) := by
    rw [bk,←eq]
    cases high <;> simp [endBlock,Block.mem,I]
  have first := placement 7 0 (by simp [B,diagram,h,sibling,phase,count])
  have second := placement 8 (gap g one e) (by simp [B,diagram,h,sibling,gap,phase,count,add_assoc])
  rw [first,second,sub_zero]
  exact inside

/-- Every site common to the two signed L entries has a head of each sign.
The negative heads are numbered in the positive direction, from one through the terminal index. -/
private theorem support (D : JointData) (hS : D.S=WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (x : Digit) (xs v : Word) (one long : Bool) (nw : ¬IsBase (x::xs))
    (pre : stemPrefix v=(x::xs)++[exit one]) (hv : EvenLDefined v) (np : ¬IsBase (stemPrefix v))
    (hg : GoodBelow D f (v++[Digit.three]).length)
    (pair : HeadPair v one (-(parentsAt (x::xs)).odd.det (parentsAt (x::xs)).even)) (z : Site)
    (hp : z ∈ (outer f v true long).placed) (hn : z ∈ (outer f v false long).placed) :
    ∃ i<count v long, ∃ j, 0<j ∧ j≤count v long ∧
      z ∈ (head D f v long true i).placed ∧ z ∈ (head D f v long true j).placed := by
  let e := -(parentsAt (x::xs)).odd.det (parentsAt (x::xs)).even
  let B := diagram (periods v) (length v) one e long
  let Z := z+(periods v).origin (W1Odd v) long
  let m := count v long
  let P := fun i => z ∈ (head D f v long true i).placed
  have plus := partition D hS hB f v hg hv np true long z hp
  have minus := partition D hS hB f v hg hv np false long z hn
  have pos : (B 3).mem Z ∨ (B 5).mem Z ∨ ∃ i<m, P i := by
    rcases plus with s|s
    · exact (foot_at v (x::xs) one true long pre nw z s).elim Or.inl (Or.inr ∘ Or.inl)
    · exact Or.inr (Or.inr s)
  have neg : (B 4).mem Z ∨ (B 6).mem Z ∨ ∃ j, 0<j ∧ j≤m ∧ P j := by
    rcases minus with s|⟨i,hi,hz⟩
    · exact (foot_at v (x::xs) one false long pre nw z s).elim Or.inl (Or.inr ∘ Or.inl)
    · change i<m at hi
      refine Or.inr (Or.inr ⟨m-i,by omega,by omega,?_⟩)
      rw [reverse_frame D f v long i (by omega : i≤m)] at hz
      exact hz
  have ends := ends_at_word x xs v nw one long pre Z
  have upper (row : (B 3).mem Z ∨ (B 5).mem Z) : ¬P m := by
    intro hm
    have last := end_mem D hS hB f v (x::xs) one long true pre hg np pair z hm
    rcases row with a|a <;> rcases last with b|b
    · exact (ends 3 7 (Or.inl rfl) (Or.inl rfl)).1 a b
    · exact (ends 3 8 (Or.inl rfl) (Or.inr rfl)).1 a b
    · exact (ends 5 7 (Or.inr rfl) (Or.inl rfl)).1 a b
    · exact (ends 5 8 (Or.inr rfl) (Or.inr rfl)).1 a b
  have lower (row : (B 4).mem Z ∨ (B 6).mem Z) : ¬P 0 := by
    intro hm
    have first := end_mem D hS hB f v (x::xs) one long false pre hg np pair z hm
    rcases row with a|a <;> rcases first with b|b
    · exact (ends 3 7 (Or.inl rfl) (Or.inl rfl)).2 b a
    · exact (ends 3 8 (Or.inl rfl) (Or.inr rfl)).2 b a
    · exact (ends 5 7 (Or.inr rfl) (Or.inl rfl)).2 b a
    · exact (ends 5 8 (Or.inr rfl) (Or.inr rfl)).2 b a
  have sides := at_word x xs v nw one long pre Z
  rcases (or_assoc.mpr pos) with s|⟨i,hi,hp'⟩
  · rcases (or_assoc.mpr neg) with t|⟨j,hj,jm,hn'⟩
    · exact (sides s t).elim
    · have ne : j≠m := fun h => upper s (h ▸ hn')
      exact ⟨j,by omega,j,hj,jm,hn',hn'⟩
  · rcases (or_assoc.mpr neg) with t|⟨j,hj,jm,hn'⟩
    · have ne : i≠0 := fun h => lower t (h ▸ hp')
      exact ⟨i,hi,i,by omega,by omega,hp',hp'⟩
    · exact ⟨i,hi,j,hj,jm,hp',hn'⟩

private abbrev pieces (D : JointData) (f : Word → JSlice) (w : Word) (long : Bool) :=
  if long then tileAltEvenPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven)
    (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lEven) w
  else tileOddPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven)
    (fun u => (below f w u).lEven) w

private abbrev positiveIndex (w : Word) (long : Bool) : ℕ :=
  if long then 0 else if W1Odd w then 2 else 3
private abbrev negativeIndex (w : Word) (long : Bool) : ℕ :=
  if long then 3 else if W1Odd w then 5 else 4

private theorem entries (D : JointData) (f : Word → JSlice) (v : Word) (long : Bool) :
    let w := v++[Digit.three]
    (pieces D f w long)[positiveIndex w long]?=some (outer f v true long) ∧
    (pieces D f w long)[negativeIndex w long]?=some (outer f v false long) := by
  let w := v++[Digit.three]
  have lt : v.length < w.length := by simp [w]
  have last : w.getLast?=some Digit.three := by simp [w]
  have drop : w.dropLast=v := by simp [w]
  change (pieces D f w long)[positiveIndex w long]?=_ ∧ (pieces D f w long)[negativeIndex w long]?=_
  cases long <;> cases o : W1Odd w
  all_goals simp [pieces,tileOddPieces,tileAltEvenPieces,positiveIndex,negativeIndex,outer,evenOff,outerAff,
    ←show w=v++[Digit.three] from rfl,o,last,drop,below_of_lt f w v lt]

/-- In each child corrected after a three with a non-base head word, the two L entries in
the enclosing decomposition are compatible in both index orders. This covers both lengths
and both index pairs of the standard odd child. -/
theorem L_pair (D : JointData) (hS : D.S=WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v w : Word) (one long : Bool) (pre : stemPrefix v=w++[exit one])
    (nw : ¬IsBase w) (hg : GoodBelow D f (v++[Digit.three]).length) :
    let W := v++[Digit.three]
    TileCompatInputs.PairCompat (pieces D f W long) (positiveIndex W long) (negativeIndex W long) ∧
    TileCompatInputs.PairCompat (pieces D f W long) (negativeIndex W long) (positiveIndex W long) := by
  have np : ¬IsBase (stemPrefix v) := by
    rw [pre]
    rintro (h|h|h)
    · simp at h
    · exact nw (Or.inr (Or.inl (fun i hi => h i (List.mem_append_left _ hi))))
    · exact nw (Or.inr (Or.inr (fun i hi => h i (List.mem_append_left _ hi))))
  have last : exit one ≠ Digit.three := by cases one <;> decide
  have hv : EvenLDefined v := ⟨w,exit one,trailingCount .three v,last,
    by rw [←pre]; exact (strip_append_replicate .three v).symm⟩
  have reg : (regsAt (stemPrefix v)).1=some w := by rw [pre]; exact ConnectedAltL.regs_pre_fst w _ last
  have mixed := CorrectedAlternateRecursion.all_words CorrectedAlternateFirstExits.first MixedOrientedCoverage.mixed w nw false
  have pair := CorrectedAlternatePolygons.head v w one pre mixed
  obtain ⟨C,hC⟩ := head_difference D f v w long hg hv reg nw np hB mixed
  have values (z : Site) (plus : z ∈ (outer f v true long).placed) (minus : z ∈ (outer f v false long).placed) :
      pieceVal (outer f v true long) z-pieceVal (outer f v false long) z=C := by
    cases w with
    | nil => exact (nw (Or.inl rfl)).elim
    | cons x xs =>
      obtain ⟨i,hi,j,hj,mj,a,b⟩ := support D hS hB f x xs v one long nw pre hv np hg pair z plus minus
      exact hC i hi j hj mj z a b
  obtain ⟨a,b⟩ := entries D f v long
  constructor
  · intro p q ip iq
    rw [a,Option.some.injEq] at ip
    rw [b,Option.some.injEq] at iq
    subst p; subst q
    exact ⟨C,fun z hz hy _ _ => values z hz hy⟩
  · intro p q ip iq
    rw [b,Option.some.injEq] at ip
    rw [a,Option.some.injEq] at iq
    subst p; subst q
    exact ⟨-C,fun z hz hy _ _ => by have eq := values z hy hz; omega⟩

end FLatticePaper.Tiles.CorrectedRegularHeads
