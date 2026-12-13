import FLatticePaper.Tiles.AlternatePeriodComparison
import FLatticePaper.Tiles.CorrectedHeadColumn
import FLatticePaper.Tiles.AlternateHeadIntervals
import FLatticePaper.Tiles.ConnectedL

/-! The head heights of the ordinary and elongated corrections in the enclosing child. -/

namespace FLatticePaper.Tiles.CorrectedHeadHeights

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open CorrectedHeadColumn

private abbrev pre (v : Word) := stripTrailing .three v
private abbrev m (v : Word) (long : Bool) := 2*(trailingCount .three v+1) - if long then 0 else 1

/-- The affine factor of the signed even L entry in its enclosing tile. -/
def outerAff (v : Word) (plus long : Bool) : Site :=
  let w := v++[Digit.three]
  if long then
    if plus then altAff w (altQ0Coeff (W1Odd w) .dsQ1Plus)
    else altAff w (altQ0Coeff (W1Odd w) .dsQ1Minus)+aP2 w
  else p0Aff w (if plus then .q1DPlus else .q1DMinus)

private abbrev localHead (D : JointData) (f : Word → JSlice) (v : Word) :=
  eHead D.S (fun u => (below f v u).tOdd) (fun u => (below f v u).tEven)
    (fun u => (below f v u).aOdd) (fun u => (below f v u).aEven) v

/-- A head read in the coordinates of the enclosing corrected child. -/
def head (D : JointData) (f : Word → JSlice) (v : Word) (long plus : Bool) (i : ℕ) : Piece :=
  let h := localHead D f v plus i
  stdPiece h.odo (h.off+evenOff v plus long) (h.aff+outerAff v plus long)

/-- Offset and affine factor at index `i` relative to the first head of that sign. -/
theorem stride (D : JointData) (f : Word → JSlice) (v : Word) (long plus : Bool) (i : ℕ) :
    (head D f v long plus i).off = (head D f v long plus 0).off+
      (i : ℤ) • (if plus then vP2 (pre v) else -vP2 (pre v)) ∧
    (head D f v long plus i).aff = (head D f v long plus 0).aff+
      (i : ℤ) • (if plus then aP2 (pre v) else -aP2 (pre v)) := by
  cases plus <;> cases h : W1Odd v <;> cases s : decide ((pre v).getLast?=some Digit.two)
  all_goals constructor <;> apply Prod.ext
  all_goals simp [head,localHead,stdPiece,eHead,eK,evenKCoeff,pre,h,s,altOff,altAff,coeffOff,coeffAffine,vP2,aP2,offsetA]
  all_goals ring

set_option maxHeartbeats 400000 in
private theorem end_frame (D : JointData) (f : Word → JSlice) (v : Word) (long : Bool) :
    (head D f v long false 0).off = (head D f v long true (m v long)).off ∧
    (head D f v long false 0).aff = (head D f v long true (m v long)).aff := by
  let front := pre v
  let k := trailingCount .three v
  have ev : front++List.replicate k .three = v := strip_append_replicate _ _
  have ew : front++List.replicate (k+1) .three = v++[.three] := by rw [List.replicate_succ',←List.append_assoc,ev]
  have before := ev ▸ parents_append_threes front k
  have after := ew ▸ parents_append_threes front (k+1)
  have hw : W1Odd (v++[.three])=W1Odd v := phase_snoc_three v
  have n : (m v long : ℤ) = 2*(k : ℤ)+(if long then 2 else 1) := by cases long <;> dsimp [m,k] <;> omega
  obtain ⟨hs,ha⟩ := stride D f v long true (m v long)
  rw [hs,ha,n]
  cases h : W1Odd v <;> cases long <;> cases s : decide ((pre v).getLast?=some Digit.two)
  all_goals constructor <;> apply Prod.ext
  all_goals simp [head,localHead,stdPiece,eHead,eK,evenOff,outerAff,evenLInitOff,evenLInitAff,evenKCoeff,hw,h,s,
    pre,altQ0Coeff,altShifts,q0Off,p0Off,q0Aff,p0Aff,offsetQ0,offsetP0,altOff,altAff,coeffOff,coeffAffine,
    vP1,vP2,vQ1,vQ2,aP2,texV1Odd,texV1Even,texV2,offsetA,pairAffine,before,after,k,front]
  all_goals ring

/-- After reversing the negative head indices, the two placements have the same odometer,
offset and affine factor, including the two ends of the column. -/
theorem reverse_frame (D : JointData) (f : Word → JSlice) (v : Word) (long : Bool)
    (i : ℕ) (hi : i ≤ m v long) :
    head D f v long false i = head D f v long true (m v long-i) := by
  obtain ⟨off,aff⟩ := end_frame D f v long
  obtain ⟨o₁,a₁⟩ := stride D f v long false i
  obtain ⟨o₂,a₂⟩ := stride D f v long true (m v long-i)
  obtain ⟨o₃,a₃⟩ := stride D f v long true (m v long)
  simp only [Bool.false_eq_true,if_false,if_true,smul_neg,Nat.cast_sub hi,sub_smul] at o₁ a₁ o₂ a₂ o₃ a₃
  have oe : (head D f v long false i).off=(head D f v long true (m v long-i)).off := by
    rw [o₁,off,o₃,o₂]; abel
  have ae : (head D f v long false i).aff=(head D f v long true (m v long-i)).aff := by
    rw [a₁,aff,a₃,a₂]; abel
  exact congrArg₂ (stdPiece (localHead D f v true 0).odo) oe ae

private theorem register (v : Word) (hv : EvenLDefined v) : ∃ u, (regsAt (pre v)).1=some u := by
  obtain ⟨u,s,k,hs,rfl⟩ := hv
  refine ⟨u,?_⟩
  rw [pre,strip_of_defined .three s hs u k,regsAt_append_singleton]
  cases s <;> first | rfl | contradiction

/-- The shorter alternate tile supplies a single normalization of every head in the enclosing
child. The last positive index is the first physical head of the negative correction. -/
theorem normalized (D : JointData) (f : Word → JSlice) (v : Word) (long : Bool)
    (hg : GoodBelow D f (v++[Digit.three]).length) (hv : EvenLDefined v) :
    ∃ k : ℕ → ℤ, k 0=0 ∧ ∀ i z, z ∈ (head D f v long true i).placed →
      z ∈ (head D f v long true (i+1)).placed →
      pieceVal (head D f v long true i) z + k i =
        pieceVal (head D f v long true (i+1)) z + k (i+1) := by
  obtain ⟨u,hu⟩ := register v hv
  have lu := lt_of_lt_of_le (regsAt_lt (pre v) u (Or.inl hu)) (stripTrailing_length_le .three v)
  have lw : u.length < (v++[Digit.three]).length := lt_trans lu (by simp)
  obtain ⟨_,_,_,_,period⟩ := (hg u lw).2
  have H := period.1.2
  have ht : LatticeSelfCompatible (f u).aOdd (vP2 (pre v)) (aP2 (pre v)) := by
    simpa only [vP2,aP2,←(parents_of_regs _).1 _ hu] using H
  apply AlternatePeriodComparison.column ht (head D f v long true)
  · intro i
    change regOdo D.S _ _ (regsAt (pre v)).1 true = (f u).aOdd
    rw [hu]
    exact congrArg JSlice.aOdd (below_of_lt f v u lu)
  · intro i
    rw [(stride D f v long true (i+1)).1,(stride D f v long true i).1]
    simp only [if_true,Nat.cast_add,Nat.cast_one,add_smul,one_smul,add_assoc]
  · intro i
    rw [(stride D f v long true (i+1)).2,(stride D f v long true i).2]
    simp only [if_true,Nat.cast_add,Nat.cast_one,add_smul,one_smul,add_assoc]

/-- The signed L entry itself, with the offset and affine factor of the enclosing decomposition. -/
def outer (f : Word → JSlice) (v : Word) (plus long : Bool) : Piece :=
  stdPiece ((f v).lEven plus long) (evenOff v plus long) (outerAff v plus long)

private theorem on_head (D : JointData) (f : Word → JSlice) (v : Word) (plus long : Bool) (i : ℕ)
    (hv : EvenLDefined v) (hn : ¬IsBase (pre v)) (hJ : IsJointSlice D f v) (hi : i<m v long) :
    ∃ c : ℤ, ∀ z ∈ (head D f v long plus i).placed,
      pieceVal (outer f v plus long) z=pieceVal (head D f v long plus i) z+c := by
  have restrict := (hJ.2.2.2.2 plus long hv).1
  let p := localHead D f v plus i
  have member : p ∈ evenLPieces D.S (fun u => (below f v u).tOdd) (fun u => (below f v u).tEven)
      (fun u => (below f v u).aOdd) (fun u => (below f v u).aEven) v plus long := by
    rw [evenLPieces_split]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
  obtain ⟨c,hc⟩ := restrict.2 p member
  let o := evenOff v plus long
  have dbl : (!(pre v).isEmpty && (pre v).all (fun d => decide (d=Digit.two)))=false := by
    cases h : (!(pre v).isEmpty && (pre v).all (fun d => decide (d=Digit.two))) with
    | false => rfl
    | true =>
      simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
      exact (hn (Or.inr (Or.inr h.2))).elim
  have exc : p.exc=∅ := by
    change (if (!(pre v).isEmpty && (pre v).all (fun d => decide (d=Digit.two))) && i==0 then _ else ∅)=∅
    simp [dbl]
  refine ⟨c-dotS p.aff o,?_⟩
  intro z h
  have atSite : z-o ∈ p.placed := by
    apply mem_placed.mpr
    have point := mem_placed.mp h
    change z-(p.off+o) ∈ p.odo.dom at point
    rw [show z-o-p.off=z-(p.off+o) by abel]
    exact point
  have value := hc (z-o) atSite (by simp [exc])
  change ((f v).lEven plus long).val (z-o) = _ at value
  change ((f v).lEven plus long).val (z-o)+dotS (outerAff v plus long) z =
    p.odo.val (z-(p.off+o))+dotS (p.aff+outerAff v plus long) z+(c-dotS p.aff o)
  rw [value,show z-o-p.off=z-(p.off+o) by abel]
  simp only [dotS,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  ring

private theorem consecutive_anchors (D : JointData) (f : Word → JSlice) (u : Word) (hu : ¬ IsBase u)
    (hJ : IsJointSlice D f u) (prev : ∀ w, w.length<u.length → IsJointSlice D f w) :
    ∃ c : Site, c ∈ (f u).aOdd.dom ∧ c+(vP2 u+vQ2 u) ∈ (f u).aOdd.dom := by
  have h := ConnectedL.altO_sub D f u hu hJ
  have corner := (stdCorners_reg D f u hu prev).1.c0
  let c := altOff u (altP0Coeff (W1Odd u) .dsP1Plus)
  have off : c+(vP2 u+vQ2 u) = altOff u (altP0Coeff (W1Odd u) .dsP1Minus) +
      (altShifts (W1Odd u) (vP2 u) (vQ1 u)).1 := by
    cases o : W1Odd u <;> simp [c,o,altOff,altP0Coeff,altShifts,coeffOff] <;>
      first | abel1 | (apply Prod.ext <;> simp <;> ring)
  refine ⟨c,by simpa only [c,add_zero] using h.1 0 corner,?_⟩
  rw [off]
  simpa only [add_zero] using h.2.1 0 corner

/-- At a non-base register, a single difference holds between the two outer L odometers
at every point of the positive and negative head columns, including the two end indices. -/
theorem head_difference (D : JointData) (f : Word → JSlice) (v u : Word) (long : Bool)
    (hg : GoodBelow D f (v++[Digit.three]).length) (hv : EvenLDefined v)
    (reg : (regsAt (pre v)).1=some u) (nu : ¬ IsBase u) (np : ¬IsBase (pre v))
    (hB : PaperAltBdry D) (mixed : CorrectedAlternatePolygons.MixedAt u false) :
    ∃ C : ℤ, ∀ i<m v long, ∀ j, 0<j → j≤m v long → ∀ z ∈ (head D f v long true i).placed,
      z ∈ (head D f v long true j).placed →
      pieceVal (outer f v true long) z-pieceVal (outer f v false long) z=C := by
  let p := head D f v long true
  let b := vP2 u+vQ2 u
  have lu := lt_of_lt_of_le (regsAt_lt (pre v) u (Or.inl reg)) (stripTrailing_length_le .three v)
  have lv : v.length < (v++[Digit.three]).length := by simp
  have shorter := hg u (lt_trans lu lv)
  have step : vP2 (pre v)=b := by
    change texV2 (parentsAt (pre v)).odd = _
    rw [←(parents_of_regs (pre v)).1 u reg]
    ext <;> simp [b,vP2,vQ2,Parents.current,Parents.combine,texV2] <;> ring
  have placed (i : ℕ) (z : Site) : z ∈ (p i).placed ↔ z-(p 0).off-(i : ℤ) • b ∈ (f u).aOdd.dom := by
    have off := (stride D f v long true i).1
    simp only [if_true,step] at off
    have odo : (p i).odo=(f u).aOdd := by
      change regOdo D.S _ _ (regsAt (pre v)).1 true=_
      rw [reg]
      exact congrArg JSlice.aOdd (below_of_lt f v u lu)
    rw [mem_placed,odo,show (p i).off=(p 0).off+(i : ℤ) • b from off]
    rw [show z-((p 0).off+(i : ℤ) • b)=z-(p 0).off-(i : ℤ) • b by abel]
  obtain ⟨c,l,r⟩ := consecutive_anchors D f u nu shorter.1 (fun t ht => (hg t (lt_trans ht (lt_trans lu lv))).1)
  have meet (i : ℕ) (_ : i<m v long) : ∃ z, z ∈ (p i).placed ∧ z ∈ (p (i+1)).placed := by
    let z := (p 0).off+((i : ℤ)+1) • b+c
    refine ⟨z,(placed i z).mpr ?_,(placed (i+1) z).mpr ?_⟩
    · have pos : z-(p 0).off-(i : ℤ) • b=c+b := by dsimp [z]; rw [add_smul,one_smul]; abel
      rwa [pos]
    · have pos : z-(p 0).off-((i+1 : ℕ) : ℤ) • b=c := by dsimp [z]; abel
      rwa [pos]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,dom,_⟩ := shorter.1.2.2.1
  have eq := dom.trans (hB u).1
  have inter (z : Site) (i j l : ℕ) (ij : i≤j) (jl : j≤l)
      (hi : z ∈ (p i).placed) (hl : z ∈ (p l).placed) : z ∈ (p j).placed := by
    have left := (placed i z).mp hi
    have right := (placed l z).mp hl
    rw [eq] at left right
    apply (placed j z).mpr
    rw [eq]
    exact AlternateHeadIntervals.intermediate u nu mixed (z-(p 0).off) i j l
      (by exact_mod_cast ij) (by exact_mod_cast jl) left right
  obtain ⟨k,_,norm⟩ := normalized D f v long hg hv
  apply AlternatePeriodComparison.two_columns p k (m v long) _ _ norm meet inter
  · exact fun i hi => on_head D f v true long i hv np (hg v lv).1 hi
  · intro i pos hi
    have H := on_head D f v false long (m v long-i) hv np (hg v lv).1 (by omega)
    rw [reverse_frame D f v long (m v long-i) (by omega),Nat.sub_sub_self hi] at H
    exact H

end FLatticePaper.Tiles.CorrectedHeadHeights
