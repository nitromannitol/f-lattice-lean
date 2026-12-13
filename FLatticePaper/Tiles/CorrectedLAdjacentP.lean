import FLatticePaper.Tiles.CorrectedHeadHeights
import FLatticePaper.Tiles.CorrectedEvenRows
import FLatticePaper.Tiles.TileStepAssembly
import FLatticePaper.Tiles.LSidesEvenK

/-! The even L-correction of a word `v`, placed in a decomposition of the child `v 3`, together with the adjacent
copy of the odd parent, is a part of the even L-correction of `v 3` of the same sign: every piece moves up one place
under one translation and one affine shift, and the copy of the odd parent becomes the first stem. -/

namespace FLatticePaper.Tiles.CorrectedLAdjacentP

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily SurgicalWeak SurgicalAlt SurgicalDict
open CorrectedHeadColumn CorrectedEvenRows CorrectedHeadHeights
open FLatticePaper.Tiles.LCorrecRecursion (altOff_add altOff_smul)

/-- The affine factor of the copy of the odd parent adjacent to the first stem of the L entry. -/
def startAff (v : Word) (plus long : Bool) : Site :=
  let w := v++[Digit.three]
  if long then altAff w (altQ0Coeff (W1Odd w) (if plus then .p1Plus else .p1Minus))
  else p0Aff w (if plus then .p1Plus else .p1Minus)

/-- The L entry and the adjacent copy of the odd parent are one stem period apart. -/
theorem off_identity (v : Word) (plus long : Bool) :
    evenLInitOff v plus+evenOff v plus long =
      start v plus long+altOff (stripTrailing Digit.three v) (JointRot.eK v plus).1 := by
  let k := trailingCount Digit.three v
  have ev : stripTrailing Digit.three v++List.replicate k .three = v := JointRot.strip_append_replicate _ _
  obtain ⟨a,b,c,d⟩ := ev ▸ three_periods (stripTrailing Digit.three v) k
  have ew : stripTrailing Digit.three v++List.replicate (k+1) .three = v++[.three] := by
    rw [List.replicate_succ',←List.append_assoc,ev]
  obtain ⟨a',b',c',d'⟩ := ew ▸ three_periods (stripTrailing Digit.three v) (k+1)
  have hw : W1Odd (v++[.three])=W1Odd v := JointRot.phase_snoc_three v
  cases h : W1Odd v <;> cases plus <;> cases long
  all_goals apply Prod.ext
  all_goals simp [evenLInitOff,evenOff,start,JointRot.eK,evenKCoeff,hw,h,
    q0Off,p0Off,offsetQ0,offsetP0,altQ0Coeff,altShifts,altOff,coeffOff,b,c,d,a',b',c',d',k]
  all_goals ring

/-- The affine factor of the L entry and that of the adjacent copy of the odd parent. -/
theorem aff_identity (v : Word) (plus long : Bool) :
    evenLInitAff v plus+outerAff v plus long = startAff v plus long := by
  have hw : W1Odd (v++[.three])=W1Odd v := JointRot.phase_snoc_three v
  cases h : W1Odd v <;> cases plus <;> cases long
  all_goals apply Prod.ext
  all_goals simp [evenLInitAff,outerAff,startAff,hw,h,q0Aff,p0Aff,pairAffine,offsetA,aP2,altAff,altQ0Coeff,
    coeffAffine,parentsAt_append_singleton,Parents.step,Parents.current,Parents.combine]
  all_goals ring

private theorem altAff_add (w : Word) (x y : AltCoeff) : altAff w (x+y) = altAff w x+altAff w y := by
  unfold altAff coeffAffine
  ext <;> simp <;> ring

private theorem altAff_smul (w : Word) (m : ℤ) (x : AltCoeff) : altAff w (m • x) = m • altAff w x := by
  unfold altAff coeffAffine
  ext <;> simp <;> ring

private theorem altOff_zero (w : Word) : altOff w 0 = 0 := by
  unfold altOff coeffOff
  ext <;> simp

private theorem altAff_zero (w : Word) : altAff w 0 = 0 := by
  unfold altAff coeffAffine
  ext <;> simp

private theorem first_aff (w : Word) (o plus s2 : Bool) : altAff w (evenKCoeff o plus s2).1 = 0 := by
  cases o <;> cases plus <;> (unfold altAff coeffAffine; ext <;> simp [evenKCoeff])

/-- A piece moved by `s`, with affine factor raised by `a`; its exceptional points move with it. -/
def moved (s a : Site) (p : Piece) : Piece :=
  {odo := p.odo, off := p.off+s, aff := p.aff+a, exc := {x | x-s ∈ p.exc}}

private theorem exc_moved (A : Set Site) (D : Finset Site) (cw dw cv dv s : Site) (hc : cw=cv+s) (hd : dw=dv+s) :
    {x | x-cw+((0:ℤ),(1:ℤ)) ∈ A ∧ x ∈ D.image (·+dw)} =
      {x | x-s ∈ {y | y-cv+((0:ℤ),(1:ℤ)) ∈ A ∧ y ∈ D.image (·+dv)}} := by
  subst hc hd
  ext x
  simp only [Set.mem_setOf_eq,Finset.mem_image]
  rw [show x-(cv+s)=x-s-cv by abel]
  constructor
  · rintro ⟨h₁,y,hy,h⟩
    exact ⟨h₁,y,hy,by rw [←h]; abel⟩
  · rintro ⟨h₁,y,hy,h⟩
    refine ⟨h₁,y,hy,?_⟩
    rw [eq_sub_iff_add_eq] at h
    rw [←h]; abel

section
variable (S : WeakData) (pO pE aO aE : Word → PartialOdometer)

set_option maxHeartbeats 400000 in
/-- The even L-correction of `v 3`, short, is its first stem followed by the L-correction of `v` of the same sign,
moved by one translation and one affine shift, followed by further heads. -/
theorem snoc_three (v : Word) (plus long : Bool) :
    let w := v++[Digit.three]
    let s := evenLInitOff w plus-start v plus long+evenOff v plus long
    let a := evenLInitAff w plus-startAff v plus long+outerAff v plus long
    ∃ extra : List Piece, evenLPieces S pO pE aO aE w plus false =
      stdPiece (regOdo S pO pE (regsAt (stripTrailing Digit.three v)).1 true) (evenLInitOff w plus)
        (evenLInitAff w plus) :: ((evenLPieces S pO pE aO aE v plus long).map (moved s a)++extra) := by
  intro w s a
  have st : stripTrailing Digit.three w=stripTrailing Digit.three v := by
    simp only [w,JointRot.stripTrailing_snoc,↓reduceIte]
  have tc : trailingCount Digit.three w=trailingCount Digit.three v+1 := by
    simp only [w,JointRot.trailingCount_snoc,↓reduceIte]
  have ph : W1Odd w=W1Odd v := JointRot.phase_snoc_three v
  have so := off_identity v plus long
  have sa := aff_identity v plus long
  simp only [JointRot.eK] at so
  have hs : s=altOff (stripTrailing Digit.three v)
      (evenKCoeff (W1Odd v) plus (decide ((stripTrailing Digit.three v).getLast?=some Digit.two))).1+
      evenLInitOff w plus-evenLInitOff v plus := by
    have e : evenOff v plus long=start v plus long+altOff (stripTrailing Digit.three v)
        (evenKCoeff (W1Odd v) plus (decide ((stripTrailing Digit.three v).getLast?=some Digit.two))).1-
        evenLInitOff v plus := by
      rw [←so]; abel
    simp only [s,e]; abel
  have ha : a=evenLInitAff w plus-evenLInitAff v plus := by
    have e : outerAff v plus long=startAff v plus long-evenLInitAff v plus := by
      rw [←sa]; abel
    simp only [a,e]; abel
  have hr : 2*(trailingCount Digit.three v+1+1)-(if false=true then 0 else 1) =
      (2*(trailingCount Digit.three v+1)-(if long=true then 0 else 1))+(if long=true then 1 else 2) := by
    cases long <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega
  apply Exists.intro
  unfold evenLPieces
  dsimp only
  rw [st,tc,ph,hr,List.range_succ_eq_map (n := trailingCount Digit.three v+1),
    List.range_add (n := 2*(trailingCount Digit.three v+1)-(if long=true then 0 else 1))]
  simp only [List.map_cons,List.map_append,List.map_map,List.cons_append,List.append_assoc]
  congr 1
  · simp only [Nat.cast_zero,zero_smul,altOff_zero,altAff_zero,add_zero]
  congr 1
  · apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply,moved,stdPiece,Piece.mk.injEq]
    refine ⟨by first | rfl | trivial,?_,?_,?_⟩
    · (rw [hs]; simp only [altOff_add,altOff_smul,Nat.cast_succ,add_smul,one_smul]; abel)
    · (rw [ha]; simp only [altAff_smul,first_aff,smul_zero,add_zero]; abel)
    · ext x; simp
  congr 1
  · split_ifs
    · rfl
    · simp only [List.map_cons,List.map_nil,moved,stdPiece,List.cons.injEq,Piece.mk.injEq,and_true]
      refine ⟨by first | rfl | trivial,?_,?_,?_⟩
      · (rw [hs]; simp only [altOff_add,altOff_smul,Nat.cast_succ,add_smul,one_smul]; abel)
      · (rw [ha]; simp only [altAff_add,altAff_smul,first_aff,smul_zero,zero_add]; abel)
      · ext x; simp
  congr 1
  · split_ifs
    · simp only [List.map_cons,List.map_nil,moved,stdPiece,List.cons.injEq,Piece.mk.injEq,and_true]
      refine ⟨by first | rfl | trivial,?_,?_,?_⟩
      · (rw [hs]; simp only [altOff_add,altOff_smul,Nat.cast_succ,add_smul,one_smul]; abel)
      · (rw [ha]; simp only [altAff_add,altAff_smul,first_aff,smul_zero,zero_add]; abel)
      · ext x; simp
    · rfl
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,moved,Piece.mk.injEq]
  refine ⟨by first | rfl | trivial,?_,?_,?_⟩
  · (rw [hs]; simp only [altOff_add,altOff_smul,Nat.cast_succ,add_smul,one_smul]; abel)
  · (rw [ha]; simp only [altAff_add,altAff_smul,first_aff,smul_zero,zero_add]; abel)
  · split_ifs
    · exact exc_moved _ _ _ _ _ _ s (by (rw [hs]; simp only [altOff_add,altOff_smul,Nat.cast_zero,Nat.cast_succ,add_smul,one_smul,zero_add]; abel)) (by (rw [hs]; simp only [altOff_add,altOff_smul,Nat.cast_succ,add_smul,one_smul]; abel))
    · ext x; simp

/-- Each piece of the L-correction of `v`, placed at the L entry, is the next piece of the short L-correction of
`v 3` of the same sign, under one translation `t` and one affine shift `α`. -/
theorem embed (v : Word) (plus long : Bool) (i : ℕ) (hi : i < (evenLPieces S pO pE aO aE v plus long).length) :
    let w := v++[Digit.three]
    let t := evenLInitOff w plus-start v plus long
    let α := evenLInitAff w plus-startAff v plus long
    let p := (evenLPieces S pO pE aO aE v plus long).get ⟨i,hi⟩
    ∃ q, (evenLPieces S pO pE aO aE w plus false)[i+1]? = some q ∧ q.odo = p.odo ∧
      q.off = p.off+evenOff v plus long+t ∧ q.aff = p.aff+outerAff v plus long+α ∧
      ∀ y, y+evenOff v plus long+t ∈ q.exc → y ∈ p.exc := by
  dsimp only
  obtain ⟨extra,h⟩ := snoc_three S pO pE aO aE v plus long
  refine ⟨moved (evenLInitOff (v++[Digit.three]) plus-start v plus long+evenOff v plus long)
    (evenLInitAff (v++[Digit.three]) plus-startAff v plus long+outerAff v plus long)
    ((evenLPieces S pO pE aO aE v plus long).get ⟨i,hi⟩),?_,rfl,?_,?_,?_⟩
  · rw [h,List.getElem?_cons_succ,List.getElem?_append_left (by simpa using hi),List.getElem?_map,
      List.getElem?_eq_getElem hi]
    rfl
  · simp only [moved]; abel
  · simp only [moved]; abel
  · intro y hy
    simp only [moved,Set.mem_setOf_eq] at hy
    convert hy using 2
    abel

/-- The adjacent copy of the odd parent is the first stem of the short L-correction of `v 3`, under the same `t`
and `α`. -/
theorem embed_P (v : Word) (plus long : Bool) :
    let w := v++[Digit.three]
    ∃ q, (evenLPieces S pO pE aO aE w plus false)[0]? = some q ∧
      q.odo = regOdo S pO pE (regsAt (stripTrailing Digit.three v)).1 true ∧
      q.off = start v plus long+(evenLInitOff w plus-start v plus long) ∧
      q.aff = startAff v plus long+(evenLInitAff w plus-startAff v plus long) ∧ q.exc = ∅ := by
  dsimp only
  obtain ⟨extra,h⟩ := snoc_three S pO pE aO aE v plus long
  refine ⟨stdPiece (regOdo S pO pE (regsAt (stripTrailing Digit.three v)).1 true)
    (evenLInitOff (v++[Digit.three]) plus) (evenLInitAff (v++[Digit.three]) plus),?_,rfl,?_,?_,rfl⟩
  · rw [h]; rfl
  · simp only [stdPiece]; abel
  · simp only [stdPiece]; abel

end

/-- The pieces of the L-correction of `v` do not depend on the family off the words shorter than `v`. -/
theorem congr_family (S : WeakData) (pO pE aO aE pO' pE' aO' aE' : Word → PartialOdometer) (v : Word)
    (plus long : Bool)
    (h : ∀ u, u.length<v.length → pO u=pO' u ∧ pE u=pE' u ∧ aO u=aO' u ∧ aE u=aE' u) :
    evenLPieces S pO pE aO aE v plus long = evenLPieces S pO' pE' aO' aE' v plus long := by
  have lt (u : Word) (hu : (regsAt (stripTrailing Digit.three v)).1=some u ∨
      (regsAt (stripTrailing Digit.three v)).2=some u) : u.length<v.length :=
    lt_of_lt_of_le (JointInduction.regsAt_lt _ u hu) (JointRot.stripTrailing_length_le _ _)
  have e1 : regOdo S pO pE (regsAt (stripTrailing Digit.three v)).1 true =
      regOdo S pO' pE' (regsAt (stripTrailing Digit.three v)).1 true := by
    rcases hr : (regsAt (stripTrailing Digit.three v)).1 with _ | u
    · rfl
    · exact (h u (lt u (Or.inl hr))).1
  have e2 : regOdo S pO pE (regsAt (stripTrailing Digit.three v)).2 false =
      regOdo S pO' pE' (regsAt (stripTrailing Digit.three v)).2 false := by
    rcases hr : (regsAt (stripTrailing Digit.three v)).2 with _ | u
    · rfl
    · exact (h u (lt u (Or.inr hr))).2.1
  have e3 : regOdo S aO aE (regsAt (stripTrailing Digit.three v)).1 true =
      regOdo S aO' aE' (regsAt (stripTrailing Digit.three v)).1 true := by
    rcases hr : (regsAt (stripTrailing Digit.three v)).1 with _ | u
    · rfl
    · exact (h u (lt u (Or.inl hr))).2.2.1
  unfold evenLPieces
  dsimp only
  rw [e1,e2,e3]

/-- After a run of threes the odd register is that of the word before the run. -/
theorem regs_fst (v : Word) : (regsAt (v++[Digit.three])).1=(regsAt (stripTrailing Digit.three v)).1 := by
  rw [LSidesEvenK.regsAt_snoc_three]
  dsimp only
  conv_lhs => rw [←JointRot.strip_append_replicate Digit.three v]
  generalize trailingCount Digit.three v = k
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ',←List.append_assoc,LSidesEvenK.regsAt_snoc_three]
    exact ih

/-- The L entries and the adjacent copies of the odd parent in the corrected decompositions after a three. -/
theorem entries (D : JointData) (f : Word → JSlice) (v : Word) (plus long : Bool) :
    let w := v++[Digit.three]
    let ps := if long then TileStepAssembly.aEP D f w else TileStepAssembly.tOP D f w
    let iL := if long then (if plus then 0 else 3)
      else (if plus then (if W1Odd w then 2 else 3) else (if W1Odd w then 5 else 4))
    let iP := if long then (if plus then 4 else 5) else (if plus then 0 else 1)
    ps[iL]? = some (stdPiece ((f v).lEven plus long) (evenOff v plus long) (outerAff v plus long)) ∧
    ps[iP]? = some (stdPiece (regOdo D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven)
      (regsAt w).1 true) (start v plus long) (startAff v plus long)) := by
  dsimp only
  have lt : v.length<(v++[Digit.three]).length := by simp
  have last : (v++[Digit.three]).getLast?=some Digit.three := by simp
  have drop : (v++[Digit.three]).dropLast=v := by simp
  cases long <;> cases plus <;> cases o : W1Odd (v++[Digit.three])
  all_goals simp [TileStepAssembly.tOP,TileStepAssembly.aEP,tileOddPieces,tileAltEvenPieces,evenOff,outerAff,
    start,startAff,o,last,drop,JointRot.below_of_lt f _ v lt]

end FLatticePaper.Tiles.CorrectedLAdjacentP
