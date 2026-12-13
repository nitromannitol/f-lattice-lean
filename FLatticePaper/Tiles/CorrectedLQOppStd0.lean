import FLatticePaper.Tiles.CorrectedLQOppStd

/-! # The short L entry of the odd standard decomposition against its opposite Q copy (after `1 3`)

As `CorrectedLQOppStd` with no threes before the last one: for `u` ending with a `1`, the short even L-correction of `u` has
three pieces, its first stem, its bridge and its head, and they are the odd copy, the even copy of the same sign and the
alternate parent of `aEP` of `u` moved by one translation and one affine change (`stem_off`, `bridge_off`, `head_off`), so the
L-correction is the alternate odometer of `u` up to that translate (`lShort_ext0`). The opposite copy is read on its sub-copy
`oppSub` (`OppSubStd`), the same translate of the Q entry of `aEP` of `u` adjacent to the other L entry (`sub_off`), so the
entries differ by a constant on their overlap (`opp_std0`). -/

namespace FLatticePaper.Tiles.CorrectedLQOppStd0

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo)
open FLatticePaper.Tiles.JointGlue (pieceVal)
open FLatticePaper.Tiles.JointInduction (GoodBelow)
open FLatticePaper.Tiles.Standard (IsBase oddTile evenTile)
open FLatticePaper.Tiles.TileCompatInputs (PairCompat)
open FLatticePaper.Tiles.TileStepAssembly (aEP tOP tEP)
open FLatticePaper.Tiles.LCorrecProps (evenLCells cellData domOdo)
open FLatticePaper.Tiles.CorrectedHeadColumn (evenOff)
open FLatticePaper.Tiles.CorrectedHeadHeights (outerAff)
open FLatticePaper.Tiles.CorrectedLQ (offQ affQ)
open FLatticePaper.Tiles.CorrectedLQOpp (oppOff oppAff oppSub)
open FLatticePaper.Tiles.CorrectedLQOppStd (oppStd oppOff_eq OppSubStd lIdx oIdx tOP_opp not_double)

/-! ### The entries of `aEP` after a `1` -/

/-- The offset of the odd copy of `aEP` of `u` at the first stem of `L^±`. -/
def startU (u : Word) (plus : Bool) : Site :=
  altOff u (SurgicalAlt.altQ0Coeff (W1Odd u) (if plus then .p1Plus else .p1Minus))

/-- Its affine factor. -/
def startAffU (u : Word) (plus : Bool) : Site :=
  altAff u (SurgicalAlt.altQ0Coeff (W1Odd u) (if plus then .p1Plus else .p1Minus))

/-- The coefficients of the alternate parent of `aEP` after a `1`. -/
def parC (o : Bool) : SurgicalAlt.AltCoeff := if o then (0, 1, 1, 0) else (1, 1, -1, 0)

/-- The offset of the Q entry of `aEP` of `u` (not corrected) of sign `±`, at the bridge of `L^±`. -/
def qOffU (u : Word) (plus : Bool) : Site :=
  if plus then altOff u (SurgicalAlt.altQ0Coeff (W1Odd u) .dsQ1Plus)
  else altOff u (SurgicalAlt.altQ0Coeff (W1Odd u) .dsQ1Minus) + (SurgicalDict.altShifts (W1Odd u) (vP2 u) (vQ1 u)).2

/-- Its affine factor. -/
def qAffU (u : Word) (plus : Bool) : Site :=
  if plus then altAff u (SurgicalAlt.altQ0Coeff (W1Odd u) .dsQ1Plus)
  else altAff u (SurgicalAlt.altQ0Coeff (W1Odd u) .dsQ1Minus) + aP2 u

theorem aEP_one (D : JointData) (f : Word → JSlice) (u u1 u2 : Word) (hr : regsAt u = (some u1, some u2))
    (hl1 : u1.length < u.length) (hl2 : u2.length < u.length) (h1 : u.getLast? = some Digit.one) (plus : Bool) :
    (aEP D f u)[if plus then 0 else 3]? = some (stdPiece (f u2).tEven (qOffU u plus) (qAffU u plus)) ∧
    (aEP D f u)[if plus then 2 else 1]? = some (stdPiece (f u2).tEven (offQ u (!plus)) (affQ u (!plus))) ∧
    (aEP D f u)[if plus then 4 else 5]? = some (stdPiece (f u1).tOdd (startU u plus) (startAffU u plus)) ∧
    (aEP D f u)[6]? = some (stdPiece (f u1).aOdd (altOff u (parC (W1Odd u))) (altAff u (parC (W1Odd u)))) := by
  have e1 : below f u u1 = f u1 := JointRot.below_of_lt f u u1 hl1
  have e2 : below f u u2 = f u2 := JointRot.below_of_lt f u u2 hl2
  cases plus <;> cases ho : W1Odd u <;>
    simp [aEP, tileAltEvenPieces, hr, regOdo, e1, e2, h1, SurgicalAlt.altTypeOf, SurgicalAlt.altP1Coeff, qOffU, qAffU,
      offQ, affQ, startU, startAffU, parC, ho]

/-! ### The offsets -/

section
variable (S : SurgicalWeak.WeakData) (pO pE aO aE : Word → PartialOdometer)

set_option maxHeartbeats 400000 in
/-- **The bridge of `L^±` is the even copy of `aEP` of the same sign**, moved by the translation of the first stem. -/
theorem bridge_off (u : Word) (h1 : u.getLast? = some Digit.one) (plus : Bool) :
    evenLInitOff u plus + altOff (stripTrailing Digit.three u)
        ((trailingCount Digit.three u : ℤ) • (JointRot.eK u plus).1 + (JointRot.eK u plus).2.1) =
      qOffU u plus + (evenLInitOff u plus - startU u plus) ∧
    evenLInitAff u plus + altAff (stripTrailing Digit.three u)
        ((trailingCount Digit.three u : ℤ) • (JointRot.eK u plus).1 + (JointRot.eK u plus).2.1) =
      qAffU u plus + (evenLInitAff u plus - startAffU u plus) := by
  have hst : stripTrailing Digit.three u = u := by
    rw [← List.dropLast_append_getLast? _ h1, JointRot.stripTrailing_snoc]; simp
  have hk : trailingCount Digit.three u = 0 := by
    rw [← List.dropLast_append_getLast? _ h1, JointRot.trailingCount_snoc]; simp
  have hs : decide (u.getLast? = some Digit.two) = false := by simp [h1]
  simp only [hst, hk, JointRot.eK, hs, Nat.cast_zero, zero_smul, zero_add, qOffU, qAffU, startU, startAffU, evenLInitOff,
    evenLInitAff, q0Off, q0Aff, altOff, altAff, vP1, vP2, vQ1, vQ2, aP2]
  cases plus <;> cases ho : W1Odd u
  all_goals constructor <;> apply Prod.ext
  all_goals simp [evenKCoeff, SurgicalAlt.altQ0Coeff, SurgicalDict.altShifts, SurgicalDict.offsetQ0, SurgicalAlt.coeffOff,
    SurgicalAlt.coeffAffine, pairAffine, offsetA, texV1Odd, texV1Even, texV2]
  all_goals ring

set_option maxHeartbeats 400000 in
/-- **The head of `L^±` is the alternate parent of `aEP`**, moved by the translation of the first stem. -/
theorem head_off (u : Word) (h1 : u.getLast? = some Digit.one) (plus : Bool) :
    (JointRot.eHead S pO pE aO aE u plus 0).off = altOff u (parC (W1Odd u)) + (evenLInitOff u plus - startU u plus) ∧
    (JointRot.eHead S pO pE aO aE u plus 0).aff = altAff u (parC (W1Odd u)) + (evenLInitAff u plus - startAffU u plus) := by
  have hst : stripTrailing Digit.three u = u := by
    rw [← List.dropLast_append_getLast? _ h1, JointRot.stripTrailing_snoc]; simp
  have hk : trailingCount Digit.three u = 0 := by
    rw [← List.dropLast_append_getLast? _ h1, JointRot.trailingCount_snoc]; simp
  have hs : decide (u.getLast? = some Digit.two) = false := by simp [h1]
  simp only [JointRot.eHead, hst, hk, JointRot.eK, hs, parC, startU, startAffU, evenLInitOff, evenLInitAff, q0Off, q0Aff,
    altOff, altAff, vP1, vP2, vQ1, vQ2]
  cases plus <;> cases ho : W1Odd u
  all_goals constructor <;> apply Prod.ext
  all_goals simp [evenKCoeff, SurgicalAlt.altQ0Coeff, SurgicalDict.offsetQ0, SurgicalAlt.coeffOff, SurgicalAlt.coeffAffine,
    pairAffine, offsetA, texV1Odd, texV1Even, texV2]
  all_goals ring

end

set_option maxHeartbeats 400000 in
/-- **The opposite sub-copy is a translate of the Q entry of `aEP` of `u`** adjacent to the other L entry (offsets). -/
theorem sub_off (u : Word) (plus : Bool) :
    q0Off u (oppSub plus) + oppOff (u ++ [Digit.three]) plus =
      offQ u (!plus) + (evenOff u plus false + (evenLInitOff u plus - startU u plus)) := by
  have o1 : W1Odd (u ++ [Digit.three]) = W1Odd u := ConnectedAltL.W1Odd_snoc_three u
  simp only [oppSub, oppOff, offQ, evenOff, startU, evenLInitOff, q0Off, p0Off, altOff, vP1, vP2, vQ1, vQ2, o1,
    parentsAt_append_singleton]
  cases plus <;> cases h : W1Odd u
  all_goals apply Prod.ext
  all_goals simp [SurgicalAlt.altQ0Coeff, SurgicalDict.altShifts, SurgicalDict.offsetQ0, SurgicalDict.offsetP0,
    SurgicalAlt.coeffOff, texV1Odd, texV1Even, texV2, Parents.step, Parents.current, Parents.combine]
  all_goals ring

set_option maxHeartbeats 400000 in
/-- **The opposite sub-copy is a translate of the Q entry of `aEP` of `u`** (affine factors). -/
theorem sub_aff (u : Word) (plus : Bool) :
    q0Aff u (oppSub plus) + oppAff (u ++ [Digit.three]) plus =
      affQ u (!plus) + (outerAff u plus false + (evenLInitAff u plus - startAffU u plus)) := by
  have o1 : W1Odd (u ++ [Digit.three]) = W1Odd u := ConnectedAltL.W1Odd_snoc_three u
  simp only [oppSub, oppAff, affQ, outerAff, startAffU, evenLInitAff, q0Aff, p0Aff, altAff, aP2, o1,
    parentsAt_append_singleton]
  cases plus <;> cases h : W1Odd u
  all_goals apply Prod.ext
  all_goals simp [SurgicalAlt.altQ0Coeff, SurgicalAlt.coeffAffine, pairAffine, offsetA, Parents.step, Parents.current,
    Parents.combine]
  all_goals ring

/-! ### The short L-correction after a `1` and the opposite copy -/

set_option maxHeartbeats 400000 in
/-- **The short L-correction of `u` (ending with a `1`) is the alternate odometer of `u`** translated by `t` and changed by
the affine factor `α`, up to a constant. -/
theorem lShort_ext0 (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (f : Word → JSlice) (u : Word) (hg : GoodBelow D f (u ++ [Digit.three]).length) (hnb : ¬ IsBase u)
    (hdef : EvenLDefined u) (h1 : u.getLast? = some Digit.one) (plus : Bool) :
    ∃ c : ℤ, ∀ y ∈ ((f u).lEven plus false).dom,
      y - (evenLInitOff u plus - startU u plus) ∈ (f u).aEven.dom ∧
      (f u).aEven.val (y - (evenLInitOff u plus - startU u plus)) =
        ((f u).lEven plus false).val y + dotS (-(evenLInitAff u plus - startAffU u plus)) y + c := by
  have lu : u.length < (u ++ [Digit.three]).length := by simp
  obtain ⟨hJu, -⟩ := hg u lu
  have hRu := (hJu.2.2.2.2 plus false hdef).1
  have hconn := ConnectedL.connEvenL_of D hS hA f u (fun x hx => (hg x (hx.trans lu)).1)
    (fun x hx => (hg x (hx.trans lu)).2.2.1) plus false hdef
  have hRG := ((hJu.2.2.1.2.1 hnb).2.2.2 : RespectsPieces (f u).aEven (aEP D f u))
  obtain ⟨⟨u1, hr1⟩, ⟨u2, hr2⟩⟩ := JointRot.regs_some u hnb
  have hr : regsAt u = (some u1, some u2) := Prod.ext hr1 hr2
  have hl1 : u1.length < u.length := JointInduction.regsAt_lt u u1 (Or.inl hr1)
  have hl2 : u2.length < u.length := JointInduction.regsAt_lt u u2 (Or.inr hr2)
  obtain ⟨hQ, -, hP, h6⟩ := aEP_one D f u u1 u2 hr hl1 hl2 h1 plus
  have hst : stripTrailing Digit.three u = u := by
    rw [← List.dropLast_append_getLast? _ h1, JointRot.stripTrailing_snoc]; simp
  have hk : trailingCount Digit.three u = 0 := by
    rw [← List.dropLast_append_getLast? _ h1, JointRot.trailingCount_snoc]; simp
  have hdouble := not_double u (by rw [hst]; exact h1)
  rw [hst] at hdouble
  have e1 : below f u u1 = f u1 := JointRot.below_of_lt f u u1 hl1
  have e2 : below f u u2 = f u2 := JointRot.below_of_lt f u u2 hl2
  refine CorrectedLQ.common_ext _ _ _ hRu hconn (JointGlue.evenLPieces_covered _ _ _ _ _ _ _ _) _ _ (fun p hp => ?_)
  rw [JointRot.evenLPieces_split] at hp
  simp only [hk, List.mem_append, List.mem_map, List.mem_range, JointRot.eMid, hst, hdouble, Bool.and_false,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, List.append_nil] at hp
  rcases hp with (⟨j, hj, rfl⟩ | rfl) | ⟨i, hi, rfl⟩
  · -- the first stem: the odd copy
    obtain rfl : j = 0 := by omega
    refine CorrectedLQ.transl_entry _ _ hRG _ _ (List.mem_of_getElem? hP) _ _ ?_ ?_ ?_ (fun _ _ _ => Set.notMem_empty _)
    · simp [JointRot.eStem, hst, hr1, regOdo, e1, stdPiece]
    · have z : altOff u 0 = 0 := by ext <;> simp [altOff, SurgicalAlt.coeffOff]
      simp only [JointRot.eStem, stdPiece, hst, Nat.cast_zero, zero_smul, z, add_zero]
      abel
    · have z : altAff u 0 = 0 := by ext <;> simp [altAff, SurgicalAlt.coeffAffine]
      simp only [JointRot.eStem, stdPiece, hst, Nat.cast_zero, zero_smul, z, add_zero]
      abel
  · -- the bridge: the even copy of the same sign
    obtain ⟨b1, b2⟩ := bridge_off u h1 plus
    rw [hst] at b1 b2
    refine CorrectedLQ.transl_entry _ _ hRG _ _ (List.mem_of_getElem? hQ) _ _ ?_ ?_ ?_ (fun _ _ _ => Set.notMem_empty _)
    · simp [hr2, regOdo, e2, stdPiece]
    · simp only [stdPiece]; rw [hk] at b1; exact b1
    · simp only [stdPiece]; rw [hk] at b2; exact b2
  · -- the head: the alternate parent
    obtain rfl : i = 0 := by omega
    obtain ⟨h1o, h1a⟩ := head_off D.S (fun x => (below f u x).tOdd) (fun x => (below f u x).tEven)
      (fun x => (below f u x).aOdd) (fun x => (below f u x).aEven) u h1 plus
    refine CorrectedLQ.transl_entry _ _ hRG _ _ (List.mem_of_getElem? h6) _ _ ?_ h1o h1a (fun _ _ _ => Set.notMem_empty _)
    simp [JointRot.eHead, hst, hr1, regOdo, e1, stdPiece]

set_option maxHeartbeats 400000 in
/-- **The short L entry of `tOP` against the opposite copy of `T(q_1)`**, after `1 3`. -/
theorem opp_std0 (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hB : PaperAltBdry D) (hgeo : OppSubStd) (f : Word → JSlice) (u : Word)
    (hg : GoodBelow D f (u ++ [Digit.three]).length) (hnb : ¬ IsBase u) (hn : ¬ IsBase (u ++ [Digit.three]))
    (hdef : EvenLDefined u) (h1 : u.getLast? = some Digit.one) (plus : Bool) :
    PairCompat (tOP D f (u ++ [Digit.three])) (lIdx (u ++ [Digit.three]) plus) (oIdx (u ++ [Digit.three]) plus) := by
  have lu : u.length < (u ++ [Digit.three]).length := by simp
  obtain ⟨hJu, -⟩ := hg u lu
  obtain ⟨⟨u1, hr1⟩, ⟨u2, hr2⟩⟩ := JointRot.regs_some u hnb
  have hr : regsAt u = (some u1, some u2) := Prod.ext hr1 hr2
  have hl1 : u1.length < u.length := JointInduction.regsAt_lt u u1 (Or.inl hr1)
  have hl2 : u2.length < u.length := JointInduction.regsAt_lt u u2 (Or.inr hr2)
  obtain ⟨hJu2, -⟩ := hg u2 (hl2.trans lu)
  have hrw : (regsAt (u ++ [Digit.three])).2 = some (u ++ [Digit.three]).dropLast := by
    rw [WeakStepPaper.regsAt_snoc]; simp [SurgicalWeak.regStep]
  obtain ⟨hpE, -⟩ := CorrectedLAdjacentP.entries D f u plus false
  simp only [Bool.false_eq_true, ↓reduceIte] at hpE
  have hqE := tOP_opp D f (u ++ [Digit.three]) (by simp) (by simp) hrw plus
  rw [List.dropLast_concat] at hqE
  obtain ⟨cL, hcL⟩ := lShort_ext0 D hS hA f u hg hnb hdef h1 plus
  have e2 : below f u u2 = f u2 := JointRot.below_of_lt f u u2 hl2
  have hRT := ((hJu.2.2.1.2.1 hnb).2.1 : RespectsPieces (f u).tEven (tEP D f u))
  have hRG := ((hJu.2.2.1.2.1 hnb).2.2.2 : RespectsPieces (f u).aEven (aEP D f u))
  have hY : stdPiece (f u2).tEven (q0Off u (oppSub plus)) (q0Aff u (oppSub plus)) ∈ tEP D f u := by
    cases plus <;> simp [tEP, tileEvenPieces, hr, regOdo, e2, oppSub]
  obtain ⟨cY, hcY⟩ := LTransport.transport_val _ _ hRT _ hY rfl (oppOff (u ++ [Digit.three]) plus)
    (oppAff (u ++ [Digit.three]) plus)
  obtain ⟨-, hEQ, -, -⟩ := aEP_one D f u u1 u2 hr hl1 hl2 h1 plus
  obtain ⟨κ, hκ⟩ := CorrectedLQ.transl_entry _ _ hRG _
    { stdPiece (f u2).tEven (q0Off u (oppSub plus)) (q0Aff u (oppSub plus)) with
      off := q0Off u (oppSub plus) + oppOff (u ++ [Digit.three]) plus
      aff := q0Aff u (oppSub plus) + oppAff (u ++ [Digit.three]) plus }
    (List.mem_of_getElem? hEQ) (evenOff u plus false + (evenLInitOff u plus - startU u plus))
    (outerAff u plus false + (evenLInitAff u plus - startAffU u plus)) rfl (sub_off u plus) (sub_aff u plus)
    (fun _ _ _ => Set.notMem_empty _)
  have hdL : ((f u).lEven plus false).dom = evenLCells u plus false := by
    have := CorrectedDomainsFamily.evenL_dom D hS hB f _ hg _ lu hdef plus false
    rwa [JointRot.below_of_lt f _ _ lu] at this
  have hdT : (f u).tEven.dom = evenTile u := CorrectedLQFam.tEven_dom D hS f u hJu
  have hdT2 : (f u2).tEven.dom = evenTile u2 := CorrectedLQFam.tEven_dom D hS f u2 hJu2
  have hst : stripTrailing Digit.three u = u := by
    rw [← List.dropLast_append_getLast? _ h1, JointRot.stripTrailing_snoc]; simp
  simp only [lIdx]
  intro p q hp hq
  rw [hpE, Option.some.injEq] at hp
  rw [hqE, Option.some.injEq] at hq
  subst hp hq
  refine ⟨κ - cY - cL - dotS (evenLInitAff u plus - startAffU u plus) (evenOff u plus false), fun x hx1 hx2 _ _ => ?_⟩
  have hy := (LTransport.mem_placed_std _ _ _ x).1 hx1
  have hq' := (LTransport.mem_placed_std _ _ _ x).1 hx2
  have e1 : x - evenOff u plus false - oppStd (u ++ [Digit.three]) plus = x - oppOff (u ++ [Digit.three]) plus := by
    rw [oppOff_eq]; abel
  have hs := hgeo u hdef hn (by rw [hst]; exact h1) plus _ (by rw [← hdL]; exact hy) (by rw [e1, ← hdT]; exact hq')
  rw [e1, hr2] at hs
  have hyY : x - oppOff (u ++ [Digit.three]) plus ∈
      (stdPiece (f u2).tEven (q0Off u (oppSub plus)) (q0Aff u (oppSub plus))).placed := by
    rw [LTransport.mem_placed_std, hdT2]; simpa [regOdo, domOdo] using hs
  have a := hcY x hyY
  have b := (hκ x ((CorrectedLQFam.mem_placed_mv _ _ _ x).2 hyY) (Set.notMem_empty _)).2
  have c := (hcL _ hy).2
  have ey : x - evenOff u plus false - (evenLInitOff u plus - startU u plus) =
      x - (evenOff u plus false + (evenLInitOff u plus - startU u plus)) := by abel
  rw [ey] at c
  simp only [pieceVal, stdPiece] at a b c ⊢
  simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg] at a b c ⊢
  linarith

end FLatticePaper.Tiles.CorrectedLQOppStd0
