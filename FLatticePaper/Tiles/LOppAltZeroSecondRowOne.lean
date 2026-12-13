import FLatticePaper.Tiles.LOppAltZeroRowOneValues

/-! # The second head at the first row-one register

The positive Case 3 interface is one first-period shift from the actual
second head. The reduction keeps the actual placed domains and both phases. -/

namespace FLatticePaper.Tiles.LOppAltZeroSecondRowOne

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict TileStepAssembly
open AltParentSharedSites AltParentMinusSites LOppAltZeroRowOne LOppAltZeroRowOneValues

/-- The signed first period separating the second head from the positive
Case 3 interface. -/
def periodShift (v : Word) : Site :=
  if W1Odd v then vP1 (v ++ [Digit.one]) else -vP1 (v ++ [Digit.one])

/-- Translation of the positive Case 3 interface into the row-one frame. -/
def positiveShift (v : Word) : Site :=
  caseShift v + vP2 (v ++ [Digit.one]) + periodShift v

/-- The first-period translate of the second head, placed at the positive
Case 3 head offset and with the second head's affine factor. -/
def periodHead (f : Word → JSlice) (v : Word) : Piece :=
  stdPiece (f v).aOdd (positiveShift v + headCorner v true)
    ((aP2 v + aQ2 v) + (aP2 v + aQ2 v))

/-- The alternate parent and positive even copy at an exit by `1`. -/
theorem positive_entries (D : JointData) (f : Word → JSlice) (v : Word) :
    let u := v ++ [Digit.one]
    (aEP D f u)[6]? = some (stdPiece (f v).aOdd (headCorner v true) (aP2 v + aQ2 v)) ∧
      (aEP D f u)[0]? = some (stdPiece (f v).tEven (stdCorner v true) 0) := by
  let u := v ++ [Digit.one]
  have hr : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hl : v.length < u.length := by simp [u]
  have hlast : u.getLast? = some Digit.one := by simp [u]
  have h := CorrectedLQOppStd0.aEP_one D f u v v hr hl hl hlast true
  have ph : W1Odd u = !W1Odd v := ConnectedAltL.W1Odd_snoc_one v
  have hd : CorrectedLQOppStd0.qOffU u true = stdCorner v true ∧
      CorrectedLQOppStd0.qAffU u true = 0 := by
    cases o : W1Odd v <;> constructor <;> apply Prod.ext
    all_goals simp [CorrectedLQOppStd0.qOffU, CorrectedLQOppStd0.qAffU, altOff, altAff,
      coeffOff, coeffAffine, altQ0Coeff, stdCorner, stdOff, ph, o, u, vP1, vP2, vQ1, vQ2,
      parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine,
      texV1Odd, texV1Even, texV2] <;> ring
  simp only [if_true] at h
  rw [hd.1, hd.2] at h
  exact ⟨(case_entries D f v).1, h.1⟩

/-- The offset and affine dictionary for the actual second head and
row-one register. The formulas hold in both phases. -/
theorem second_frames (D : JointData) (f : Word → JSlice) (v : Word) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true
    (H 1).off = caseShift v + headCorner v true + vP2 u ∧
      (H 1).aff = (aP2 v + aQ2 v) + (aP2 v + aQ2 v) ∧
      q0Off u .q1Plus + CorrectedLQ.offQ w false = positiveShift v + stdCorner v true ∧
      q0Aff u .q1Plus + CorrectedLQ.affQ w false = aP2 v + aQ2 v := by
  let u := v ++ [Digit.one]
  have hstrip : stripTrailing Digit.three u = u := by
    simp [u, JointRot.stripTrailing_snoc]
  have stride := CorrectedHeadHeights.stride D f u true true 1
  simp only [if_true, Nat.cast_one, one_smul, hstrip] at stride
  have off0 := (case_offsets D f v).1
  have aff0 := (case_affines D f v).1
  have vec := LOppAltZeroContact.child_transverse_affine v Digit.one (by decide)
  have axes := AltParentSharedSites.axes_at v true
  have hA : vP1 (v ++ [Digit.one]) = vP1 v + vQ1 v + vQ1 v := axes.1
  have hB : vP2 (v ++ [Digit.one]) = vP2 v + vQ2 v := axes.2.1
  refine ⟨?_, ?_, ?_, (case_affines D f v).2⟩
  · rw [stride.1, off0]
  · rw [stride.2, aff0, vec]
  · rw [(case_offsets D f v).2]
    cases h : W1Odd v <;>
      simp [positiveShift, periodShift, stdCorner, stdOff, negCorner, negOff, h, hA, hB] <;> abel

/-- The two head offsets differ by the signed first period of the inherited
alternate odometer. -/
theorem period_head_offsets (D : JointData) (f : Word → JSlice) (v : Word) :
    let H := CorrectedHeadHeights.head D f (v ++ [Digit.one]) true true 1
    let R := periodHead f v
    if W1Odd v then R.off = H.off + vP1 (v ++ [Digit.one])
    else H.off = R.off + vP1 (v ++ [Digit.one]) := by
  have h := (second_frames D f v).1
  cases o : W1Odd v <;> simp [periodHead, stdPiece, positiveShift, periodShift, o, h] <;> abel

/-- Membership in the additional first-period translate is the alternate
domain condition in the positive Case 3 frame. -/
theorem mem_period_head (f : Word → JSlice) (v : Word) (z : Site) :
    z ∈ (periodHead f v).placed ↔
      z - positiveShift v - headCorner v true ∈ (f v).aOdd.dom := by
  rw [JointRot.mem_placed]
  change z - (positiveShift v + headCorner v true) ∈ (f v).aOdd.dom ↔ _
  rw [sub_sub]

/-- Exact reduction of the actual second-head/row-one overlap to the
positive Case 3 frame. It uses no comparison with the first head. -/
theorem second_overlap_iff (D : JointData) (f : Word → JSlice) (v : Word) (z : Site) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true 1
    let Q := stdPiece (f v).tEven (q0Off u .q1Plus + CorrectedLQ.offQ w false)
      (q0Aff u .q1Plus + CorrectedLQ.affQ w false)
    z ∈ H.placed ∧ z ∈ Q.placed ↔
      z - (caseShift v + vP2 u) - headCorner v true ∈ (f v).aOdd.dom ∧
      z - positiveShift v - stdCorner v true ∈ (f v).tEven.dom := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let H := CorrectedHeadHeights.head D f u true true 1
  let Q := stdPiece (f v).tEven (q0Off u .q1Plus + CorrectedLQ.offQ w false)
    (q0Aff u .q1Plus + CorrectedLQ.affQ w false)
  have ho : H.odo = (f v).aOdd := LOppAltZeroHeadTrace.head_odo D f v Digit.one (by decide) 1
  have frames := second_frames D f v
  have eh : z - H.off = z - (caseShift v + vP2 u) - headCorner v true := by
    rw [frames.1]
    abel
  have eq : z - Q.off = z - positiveShift v - stdCorner v true := by
    change z - (q0Off u .q1Plus + CorrectedLQ.offQ w false) = _
    rw [frames.2.2.1]
    abel
  change z ∈ H.placed ∧ z ∈ Q.placed ↔
    z - (caseShift v + vP2 u) - headCorner v true ∈ (f v).aOdd.dom ∧
      z - positiveShift v - stdCorner v true ∈ (f v).tEven.dom
  rw [JointRot.mem_placed, JointRot.mem_placed, ho, eh, eq]
  rfl

/-- On the part of the second overlap also in the named first-period
translate, the positive Case 3 comparison and the inherited first-period law
give one value difference against the actual opposite entry. -/
theorem second_on_period_overlap (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (f : Word → JSlice) (v : Word) (hn : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true 1
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := stdPiece (f v).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
    (aEP D f w)[2]? = some P ∧
      ∃ C : ℤ, ∀ z ∈ H.placed, z ∈ Q.placed → z ∈ (periodHead f v).placed →
        pieceVal H z - pieceVal P z = C := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let H := CorrectedHeadHeights.head D f u true true 1
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let Q := stdPiece (f v).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
  let R := periodHead f v
  let t := positiveShift v
  let a := aP2 v + aQ2 v
  let A := stdPiece (f v).aOdd (headCorner v true) a
  let B := stdPiece (f v).tEven (stdCorner v true) 0
  have hu : u.length < w.length := by simp [w]
  have hv : v.length < w.length := by simp [u, w]
  have hgu : GoodBelow D f u.length := fun k hk => hg k (hk.trans hu)
  have hpos := AltParentSharedCopies.at_one_exit D hS hB f v hgu hn
  have entries := positive_entries D f v
  obtain ⟨C, hC⟩ := hpos A B entries.1 entries.2
  have hp : (regsAt u).1 = some v := ConnectedAltL.regs_pre_fst v Digit.one (by decide)
  have hperiod : LatticeSelfCompatible (f v).aOdd (vP1 u) 0 := by
    unfold vP1
    rw [← (JointRot.parents_of_regs u).1 v hp]
    exact (hg v hv).2.2.2.2.2.1.1
  obtain ⟨K, hK⟩ := hperiod
  have hreg := (LOppAltZeroRegister.even_register_exits v).1
  obtain ⟨he, T, hT⟩ := LOppAltZeroRegister.row_one_placed D f v Digit.one (by decide) hn v hreg hg
  have frames := second_frames D f v
  have ho : H.odo = (f v).aOdd := LOppAltZeroHeadTrace.head_odo D f v Digit.one (by decide) 1
  have hr : R.odo = (f v).aOdd := rfl
  have ha : R.aff = H.aff := by
    change a + a = H.aff
    exact frames.2.1.symm
  have hq : Q.off = t + stdCorner v true := frames.2.2.1
  have hqaff : Q.aff = a := frames.2.2.2
  refine ⟨he, C + dotS a t + (if W1Odd v then K else -K) - T, fun z hzH hzQ hzR => ?_⟩
  have hzA : z - t ∈ A.placed := by
    rw [JointRot.mem_placed]
    change z - t - headCorner v true ∈ (f v).aOdd.dom
    have h := JointRot.mem_placed.mp hzR
    change z - (t + headCorner v true) ∈ (f v).aOdd.dom at h
    convert h using 1
    all_goals abel
  have hzB : z - t ∈ B.placed := by
    rw [JointRot.mem_placed]
    change z - t - stdCorner v true ∈ (f v).tEven.dom
    have h := JointRot.mem_placed.mp hzQ
    change z - Q.off ∈ (f v).tEven.dom at h
    rw [hq] at h
    convert h using 1
    all_goals abel
  have hcase := hC (z - t) hzA hzB (by simp [A, stdPiece]) (by simp [B, stdPiece])
  have hrv : pieceVal R z = pieceVal A (z - t) + dotS a z + dotS a t := by
    have e : z - (t + headCorner v true) = z - t - headCorner v true := by abel
    change (f v).aOdd.val (z - (t + headCorner v true)) + dotS (a + a) z =
      (f v).aOdd.val (z - t - headCorner v true) + dotS a (z - t) + dotS a z + dotS a t
    rw [e]
    simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    ring
  have hqv : pieceVal Q z = pieceVal B (z - t) + dotS a z := by
    have e : z - (t + stdCorner v true) = z - t - stdCorner v true := by abel
    change (f v).tEven.val (z - Q.off) + dotS Q.aff z =
      (f v).tEven.val (z - t - stdCorner v true) + dotS 0 (z - t) + dotS a z
    rw [hq, hqaff, e]
    simp [dotS]
  have hrel : pieceVal R z - pieceVal Q z = C + dotS a t := by
    linarith only [hcase, hrv, hqv]
  have hper : pieceVal H z - pieceVal R z = if W1Odd v then K else -K := by
    cases o : W1Odd v
    · have hoff : H.off = R.off + vP1 u := by
        simpa only [o, Bool.false_eq_true, if_false] using period_head_offsets D f v
      have ha' : H.aff = R.aff + 0 := by simpa only [add_zero] using ha.symm
      have e := AlternatePeriodComparison.placed_difference hK R H hr ho hoff ha' z hzR hzH
      simp only [dotS, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero, sub_zero] at e
      simp only [Bool.false_eq_true, if_false]
      omega
    · have hoff : R.off = H.off + vP1 u := by
        simpa only [o, if_true] using period_head_offsets D f v
      have ha' : R.aff = H.aff + 0 := by simpa only [add_zero] using ha
      have e := AlternatePeriodComparison.placed_difference hK H R ho hr hoff ha' z hzH hzR
      simp only [dotS, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero, sub_zero] at e
      simp only [if_true]
      exact e
  have ht := hT z hzQ
  linarith only [hrel, hper, ht]

end FLatticePaper.Tiles.LOppAltZeroSecondRowOne
