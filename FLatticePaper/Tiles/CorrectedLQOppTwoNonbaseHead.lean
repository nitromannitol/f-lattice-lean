import FLatticePaper.Tiles.CorrectedLQOppTwoNonbase
import FLatticePaper.Tiles.AltParentMinusCopies

/-! # The first short head after a nonbase two

The even-register branch of the first head is the inherited Case 3
intersection, translated into the frame of the short correction.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppTwoNonbaseHead

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly CorrectedHeadHeights CorrectedPlacementFrames
open AltParentSharedCopies AltParentSharedSites AltParentMinusSites

/-- The selected Q and P coordinates measured from the first positive head,
and the affine factor of the selected Q copy. -/
theorem head_coordinates (D : JointData) (f : Word → JSlice) (v : Word) :
    let u := v ++ [Digit.two]
    let H := head D f u false true 0
    let C := CorrectedHeadColumn.evenOff u true false +
      CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true
    H.off - (C + q0Off u .q1Plus) = headCorner v false - negCorner v false ∧
    H.off - (C + CorrectedLQOppStd2.pSubOff u true) =
      (if W1Odd v then vP1 u + vQ1 u - vP2 u else -vP1 u - vP2 u) ∧
    H.aff + aP2 v = p0Aff (u ++ [Digit.three]) .q1DMinus + q0Aff u .q1Plus := by
  dsimp only
  let u := v ++ [Digit.two]
  have hpre : stripTrailing Digit.three u = u := by
    simp [u, JointRot.stripTrailing_snoc]
  have hcount : trailingCount Digit.three u = 0 := by
    simp [u, JointRot.trailingCount_snoc]
  have hlast : u.getLast? = some Digit.two := by simp [u]
  have hp : W1Odd u = W1Odd v := ConnectedAltL.W1Odd_snoc_two v
  have hword : u ++ [Digit.three] = v ++ [Digit.two, Digit.three] := by
    simp [u, List.append_assoc]
  have hp3 : W1Odd (v ++ [Digit.two, Digit.three]) = W1Odd v :=
    hword ▸ (ConnectedAltL.W1Odd_snoc_three u).trans hp
  have hparents : parentsAt (v ++ [Digit.two, Digit.three]) =
      ((parentsAt v).step Digit.two).step Digit.three := by
    rw [← hword]
    exact (parentsAt_append_singleton u Digit.three).trans
      (congrArg (fun p => p.step Digit.three) (parentsAt_append_singleton v Digit.two))
  cases ho : W1Odd v <;> refine ⟨?_, ?_, ?_⟩ <;> apply Prod.ext
  all_goals simp [CorrectedHeadHeights.head, JointRot.eHead, JointRot.eK,
    stdPiece, hpre, hcount, hlast, hp, hp3, ho, hparents, evenKCoeff, evenLInitOff, evenLInitAff,
    CorrectedHeadColumn.evenOff, CorrectedHeadHeights.outerAff,
    CorrectedLQOppStd.oppStd, CorrectedLQOppStd2.pSubOff,
    q0Off, p0Off, q0Aff, p0Aff, offsetQ0, offsetP0,
    altOff, altAff, coeffOff, coeffAffine, pairAffine, offsetA,
    headCorner, headOff, negCorner, negOff, aP2, vP1, vP2, vQ1, vQ2,
    u, parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine,
    texV1Odd, texV1Even, texV2, Prod.mk_add_mk, Prod.mk_zero_zero] <;> ring

/-- The inherited alternate parent and the negative even-register entry at
the two exit, including their actual affine factors. -/
theorem inherited_entries (D : JointData) (f : Word → JSlice) (v q : Word)
    (hq : (regsAt v).2 = some q) :
    (AltParentSharedCopies.altE D f (v ++ [Digit.two]))[6]? =
      some (stdPiece (f v).aOdd (headCorner v false) (headAff v false)) ∧
    (AltParentSharedCopies.altE D f (v ++ [Digit.two]))[2]? =
      some (stdPiece (f q).tEven (negCorner v false) (rise v)) := by
  have lq : q.length < v.length := JointInduction.regsAt_lt v q (Or.inr hq)
  have lv : v.length < (v ++ [Digit.two]).length := by simp
  have lq' : q.length < (v ++ [Digit.two]).length := lt_trans lq lv
  have hv := below_of_lt f (v ++ [Digit.two]) v lv
  have hb := below_of_lt f (v ++ [Digit.two]) q lq'
  have hr : regsAt (v ++ [Digit.two]) = (some v, some q) := by
    rw [WeakStepPaper.regsAt_snoc]
    simp [regStep, hq]
  have hp : W1Odd (v ++ [Digit.two]) = W1Odd v := ConnectedAltL.W1Odd_snoc_two v
  cases ho : W1Odd v <;> constructor <;>
    simp [AltParentSharedCopies.altE, tileAltEvenPieces, hr, regOdo, hv, hb, hp, ho, altTypeOf,
      altP1Coeff, altQ0Coeff, altOff, altAff, coeffOff, coeffAffine, altShifts,
      headCorner, headOff, negCorner, negOff, headAff, rise, aP2, aQ2,
      vP1, vP2, vQ1, vQ2, parentsAt_append_singleton,
      Parents.step, Parents.current, Parents.combine, texV1Odd, texV1Even, texV2,
      offsetA, Prod.mk_add_mk, Prod.mk_zero_zero] <;>
    first | rfl | ring1 | (congr 1 <;> ext <;> simp <;> ring1)

/-- A nonbase predecessor excludes the double-two head exception. -/
theorem not_double (v : Word) (hv : ¬ IsBase v) :
    (stripTrailing Digit.three (v ++ [Digit.two])).all
      (fun d => decide (d = Digit.two)) = false := by
  rw [JointRot.stripTrailing_snoc]
  simp only [reduceCtorEq, if_false]
  apply Bool.eq_false_iff.mpr
  intro h
  rw [List.all_eq_true] at h
  apply hv
  right; right
  intro d hd
  exact of_decide_eq_true (h d (List.mem_append_left _ hd))

/-- On the actual first head, the even-register branch is compared with the
inherited negative even copy at its translated coordinate. -/
theorem head_even_branch (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v q : Word) (hv : ¬ IsBase v)
    (hq : (regsAt v).2 = some q)
    (hg : GoodBelow D f (v ++ [Digit.two] ++ [Digit.three]).length) :
    let u := v ++ [Digit.two]
    let H := head D f u false true 0
    let t := H.off - headCorner v false
    ∃ c : ℤ, ∀ z ∈ H.placed,
      z - t - negCorner v false ∈ (f q).tEven.dom →
      pieceVal (outer f u true false) z -
        ((f q).tEven.val (z - t - negCorner v false) +
          dotS (H.aff + aP2 v) z) = c := by
  dsimp only
  let u := v ++ [Digit.two]
  let H := head D f u false true 0
  let t := H.off - headCorner v false
  let A := stdPiece (f v).aOdd (headCorner v false) (headAff v false)
  let Q := stdPiece (f q).tEven (negCorner v false) (rise v)
  change ∃ c : ℤ, ∀ z ∈ H.placed,
    z - t - negCorner v false ∈ (f q).tEven.dom →
    pieceVal (outer f u true false) z -
      ((f q).tEven.val (z - t - negCorner v false) + dotS (H.aff + aP2 v) z) = c
  have hgood : GoodBelow D f (v ++ [Digit.two]).length := by
    intro x hx
    exact hg x (lt_trans hx (by simp))
  have hpair := AltParentMinusCopies.at_exit D hS hB hlS f v false (by simpa [exit] using hgood) hv
  have he := inherited_entries D f v q hq
  obtain ⟨c₁, hc₁⟩ := hpair A Q he.1 he.2
  have hn : ¬ IsBase (v ++ [Digit.two] ++ [Digit.three]) := by
    simpa [List.append_assoc] using
      CorrectedSixCopyAlternates.nonbase_append v [Digit.two, Digit.three] hv
  obtain ⟨c₂, hc₂⟩ := CorrectedLQOppTwo.head_value D f v hg hn (not_double v hv) true
  refine ⟨c₂ + c₁ - dotS (aP2 v) t, ?_⟩
  intro z hz hqz
  have hzH : z - H.off ∈ (f v).aOdd.dom := by
    have h := JointRot.mem_placed.mp hz
    rw [show H.odo = (f v).aOdd from CorrectedLQOppTwo.head_odo D f v true] at h
    exact h
  have hzA : z - t ∈ A.placed := by
    apply (LTransport.mem_placed_std _ _ _ _).2
    have heq : z - t - headCorner v false = z - H.off := by dsimp [t]; abel
    rw [heq]
    exact hzH
  have hzQ : z - t ∈ Q.placed := by
    exact (LTransport.mem_placed_std _ _ _ _).2 hqz
  have hcase := hc₁ (z - t) hzA hzQ (by simp [A, stdPiece]) (by simp [Q, stdPiece])
  have hhead := hc₂ z hz
  change pieceVal (outer f u true false) z = pieceVal H z + c₂ at hhead
  change (f v).aOdd.val (z - t - headCorner v false) + dotS (headAff v false) (z - t) -
    ((f q).tEven.val (z - t - negCorner v false) + dotS (rise v) (z - t)) = c₁ at hcase
  have heq : z - t - headCorner v false = z - H.off := by dsimp [t]; abel
  rw [heq] at hcase
  change pieceVal (outer f u true false) z =
    H.odo.val (z - H.off) + dotS H.aff z + c₂ at hhead
  rw [show H.odo = (f v).aOdd from CorrectedLQOppTwo.head_odo D f v true] at hhead
  simp only [headAff, rise, Bool.false_eq_true, if_false, dotS,
    Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hcase hhead ⊢
  linarith

/-- The even-register branch at the actual opposite-child offset and affine
factor. Its domain is the intersection with the first short head. -/
theorem head_opposite_even_branch (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v q : Word) (hv : ¬ IsBase v)
    (hq : (regsAt v).2 = some q)
    (hg : GoodBelow D f (v ++ [Digit.two] ++ [Digit.three]).length) :
    let u := v ++ [Digit.two]
    let H := head D f u false true 0
    let C := CorrectedHeadColumn.evenOff u true false +
      CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true
    ∃ c : ℤ, ∀ z ∈ H.placed,
      z - (C + q0Off u .q1Plus) ∈ (f q).tEven.dom →
      pieceVal (outer f u true false) z -
        ((f q).tEven.val (z - (C + q0Off u .q1Plus)) +
          dotS (p0Aff (u ++ [Digit.three]) .q1DMinus + q0Aff u .q1Plus) z) = c := by
  dsimp only
  let u := v ++ [Digit.two]
  let H := head D f u false true 0
  let C := CorrectedHeadColumn.evenOff u true false +
    CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true
  change ∃ c : ℤ, ∀ z ∈ H.placed,
    z - (C + q0Off u .q1Plus) ∈ (f q).tEven.dom →
    pieceVal (outer f u true false) z -
      ((f q).tEven.val (z - (C + q0Off u .q1Plus)) +
        dotS (p0Aff (u ++ [Digit.three]) .q1DMinus + q0Aff u .q1Plus) z) = c
  have hc := head_coordinates D f v
  change H.off - (C + q0Off u .q1Plus) = headCorner v false - negCorner v false ∧
    H.off - (C + CorrectedLQOppStd2.pSubOff u true) = _ ∧
    H.aff + aP2 v = p0Aff (u ++ [Digit.three]) .q1DMinus + q0Aff u .q1Plus at hc
  obtain ⟨c, hv'⟩ := head_even_branch D hS hB hlS f v q hv hq hg
  refine ⟨c, ?_⟩
  intro z hz hqz
  have heq : z - (H.off - headCorner v false) - negCorner v false =
      z - (C + q0Off u .q1Plus) := by
    have hoff : H.off - headCorner v false + negCorner v false =
        C + q0Off u .q1Plus := by
      calc
        _ = (C + q0Off u .q1Plus) +
            (H.off - (C + q0Off u .q1Plus) - (headCorner v false - negCorner v false)) := by abel
        _ = _ := by rw [hc.1, sub_self, add_zero]
    rw [← hoff]
    abel
  have h := hv' z hz (heq.symm ▸ hqz)
  rw [heq, hc.2.2] at h
  exact h

end FLatticePaper.Tiles.CorrectedLQOppTwoNonbaseHead
