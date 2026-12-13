import FLatticePaper.Tiles.LOppAltZeroRowOne
import FLatticePaper.Tiles.CorrectedLQOppStd0

/-! # Values at the first row-one overlap

The first head and the row-one register copy are a common translate of the
negative interface in Case 3, with the same affine factor on both pieces. -/

namespace FLatticePaper.Tiles.LOppAltZeroRowOneValues

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly AltParentSharedSites AltParentMinusSites LOppAltZeroRowOne

/-- The two Case 3 entries have the printed negative-interface placements
and the same affine factor at an exit by `1`. -/
theorem case_dictionary (v : Word) :
    let u := v ++ [Digit.one]
    altOff u (CorrectedLQOppStd0.parC (W1Odd u)) = headCorner v true ∧
      altAff u (CorrectedLQOppStd0.parC (W1Odd u)) = aP2 v + aQ2 v ∧
      CorrectedLQ.offQ u false = negCorner v true ∧
      CorrectedLQ.affQ u false = aP2 v + aQ2 v := by
  have ho : W1Odd (v ++ [Digit.one]) = !W1Odd v := ConnectedAltL.W1Odd_snoc_one v
  cases h : W1Odd v <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Prod.ext
  all_goals simp [CorrectedLQOppStd0.parC, CorrectedLQ.offQ, CorrectedLQ.affQ,
    altOff, altAff, coeffOff, coeffAffine, altQ0Coeff, headCorner, headOff, negCorner, negOff,
    ho, h, aP2, aQ2, vP1, vP2, vQ1, vQ2, parentsAt_append_singleton,
    Parents.step, Parents.current, Parents.combine, texV1Odd, texV1Even, texV2, offsetA] <;> ring

/-- The two entries used by the Case 3 negative-interface comparison. -/
theorem case_entries (D : JointData) (f : Word → JSlice) (v : Word) :
    let u := v ++ [Digit.one]
    (aEP D f u)[6]? = some (stdPiece (f v).aOdd (headCorner v true) (aP2 v + aQ2 v)) ∧
      (aEP D f u)[2]? = some (stdPiece (f v).tEven (negCorner v true) (aP2 v + aQ2 v)) := by
  let u := v ++ [Digit.one]
  have hr : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hl : v.length < u.length := by simp [u]
  have hlast : u.getLast? = some Digit.one := by simp [u]
  have h := CorrectedLQOppStd0.aEP_one D f u v v hr hl hl hlast true
  have hd := case_dictionary v
  simp only [if_true, Bool.not_true] at h
  rw [hd.1, hd.2.1] at h
  rw [hd.2.2.1, hd.2.2.2] at h
  exact ⟨h.2.2.2, h.2.1⟩

/-- The actual first head and row-one copy inherit the same affine factor
as the Case 3 pair. -/
theorem case_affines (D : JointData) (f : Word → JSlice) (v : Word) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    (CorrectedHeadHeights.head D f u true true 0).aff = aP2 v + aQ2 v ∧
      q0Aff u .q1Plus + CorrectedLQ.affQ w false = aP2 v + aQ2 v := by
  have hword : (v ++ [Digit.one]) ++ [Digit.three] = v ++ [Digit.one, Digit.three] := by
    simp [List.append_assoc]
  have hw : W1Odd (v ++ [Digit.one, Digit.three]) = W1Odd (v ++ [Digit.one]) :=
    hword ▸ ConnectedAltL.W1Odd_snoc_three (v ++ [Digit.one])
  have hparents : parentsAt (v ++ [Digit.one, Digit.three]) =
      ((parentsAt v).step Digit.one).step Digit.three := by
    rw [← hword, parentsAt_append_singleton, parentsAt_append_singleton]
  cases h : W1Odd (v ++ [Digit.one]) <;> constructor <;> apply Prod.ext
  all_goals simp [CorrectedHeadHeights.head, JointRot.eHead, JointRot.eK,
    JointRot.stripTrailing_snoc, JointRot.trailingCount_snoc, evenKCoeff, evenLInitAff,
    CorrectedHeadHeights.outerAff, CorrectedLQ.affQ, q0Aff, altAff, coeffAffine, altQ0Coeff,
    stdPiece, pairAffine, hw, h, hparents, aP2, aQ2, parentsAt_append_singleton, Parents.step, Parents.current,
    Parents.combine, offsetA] <;> ring

/-- The actual first head and row-one register have a constant difference on
their common placed domain, for both phases at exit `1`. -/
theorem first_head_row_one (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (hL : D.lSides = paperLSides) (f : Word → JSlice)
    (v : Word) (hn : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true 0
    let Q := stdPiece (f v).tEven (q0Off u .q1Plus + CorrectedLQ.offQ w false)
      (q0Aff u .q1Plus + CorrectedLQ.affQ w false)
    ∃ C : ℤ, ∀ z ∈ H.placed, z ∈ Q.placed → pieceVal H z - pieceVal Q z = C := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let H := CorrectedHeadHeights.head D f u true true 0
  let Q := stdPiece (f v).tEven (q0Off u .q1Plus + CorrectedLQ.offQ w false)
    (q0Aff u .q1Plus + CorrectedLQ.affQ w false)
  let A := stdPiece (f v).aOdd (headCorner v true) (aP2 v + aQ2 v)
  let B := stdPiece (f v).tEven (negCorner v true) (aP2 v + aQ2 v)
  let t := caseShift v
  have hu : u.length < w.length := by simp [w]
  have hgu : GoodBelow D f u.length := fun k hk => hg k (hk.trans hu)
  have pair := AltParentMinusCopies.at_exit D hS hB hL f v true hgu hn
  have entries := case_entries D f v
  obtain ⟨C, hC⟩ := pair A B entries.1 entries.2
  have ho : H.odo = (f v).aOdd := LOppAltZeroHeadTrace.head_odo D f v Digit.one (by decide) 0
  have hoff : H.off = t + headCorner v true := (case_offsets D f v).1
  have qoff : Q.off = t + negCorner v true := (case_offsets D f v).2
  have haff : H.aff = aP2 v + aQ2 v := (case_affines D f v).1
  have qaff : Q.aff = aP2 v + aQ2 v := (case_affines D f v).2
  refine ⟨C, fun z hzH hzQ => ?_⟩
  have hzA : z - t ∈ A.placed := by
    rw [JointRot.mem_placed] at hzH ⊢
    change z - t - headCorner v true ∈ (f v).aOdd.dom
    rw [ho, hoff] at hzH
    have e : z - t - headCorner v true = z - (t + headCorner v true) := by abel
    rwa [e]
  have hzB : z - t ∈ B.placed := by
    rw [JointRot.mem_placed] at hzQ ⊢
    change z - t - negCorner v true ∈ (f v).tEven.dom
    change z - Q.off ∈ (f v).tEven.dom at hzQ
    rw [qoff] at hzQ
    have e : z - t - negCorner v true = z - (t + negCorner v true) := by abel
    rwa [e]
  have h := hC (z - t) hzA hzB (by simp [A, stdPiece]) (by simp [B, stdPiece])
  have eh : pieceVal H z = pieceVal A (z - t) + dotS (aP2 v + aQ2 v) t := by
    have e : z - (t + headCorner v true) = z - t - headCorner v true := by abel
    change H.odo.val (z - H.off) + dotS H.aff z =
      (f v).aOdd.val (z - t - headCorner v true) + dotS (aP2 v + aQ2 v) (z - t) +
        dotS (aP2 v + aQ2 v) t
    rw [ho, hoff, haff, e]
    simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    ring
  have eq : pieceVal Q z = pieceVal B (z - t) + dotS (aP2 v + aQ2 v) t := by
    have e : z - (t + negCorner v true) = z - t - negCorner v true := by abel
    change (f v).tEven.val (z - Q.off) + dotS Q.aff z =
      (f v).tEven.val (z - t - negCorner v true) + dotS (aP2 v + aQ2 v) (z - t) +
        dotS (aP2 v + aQ2 v) t
    rw [qoff, qaff, e]
    simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    ring
  linarith only [h, eh, eq]

/-- The same comparison against entry 2 of the enclosing alternate
decomposition, restricted to the actual row-one register domain. -/
theorem first_head_opposite_on_row_one (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (hL : D.lSides = paperLSides) (f : Word → JSlice)
    (v : Word) (hn : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true 0
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := stdPiece (f v).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
    (aEP D f w)[2]? = some P ∧
      ∃ C : ℤ, ∀ z ∈ H.placed, z ∈ Q.placed → pieceVal H z - pieceVal P z = C := by
  have hreg := (LOppAltZeroRegister.even_register_exits v).1
  obtain ⟨he, T, hT⟩ := LOppAltZeroRegister.row_one_placed D f v Digit.one (by decide) hn v hreg hg
  obtain ⟨C, hC⟩ := first_head_row_one D hS hB hL f v hn hg
  refine ⟨he, C - T, fun z hzH hzQ => ?_⟩
  have h := hC z hzH hzQ
  have ht := hT z hzQ
  simp only [stdPiece] at h ht ⊢
  omega

/-- The second head inherits the comparison on the part of the row-one
overlap shared with the first head. -/
theorem second_head_on_shared_overlap (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (hL : D.lSides = paperLSides) (f : Word → JSlice)
    (v : Word) (hn : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := stdPiece (f v).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
    (aEP D f w)[2]? = some P ∧
      ∃ C : ℤ, ∀ z ∈ (H 0).placed, z ∈ (H 1).placed → z ∈ Q.placed →
        pieceVal (H 1) z - pieceVal P z = C := by
  obtain ⟨he, C, hC⟩ := first_head_opposite_on_row_one D hS hB hL f v hn hg
  obtain ⟨E, hE⟩ := LOppAltZeroContact.placed_head_difference D f v Digit.one (by decide) hg
  refine ⟨he, C - E, fun z hz0 hz1 hzQ => ?_⟩
  have h₀ := hC z hz0 hzQ
  have h₁ := hE z hz0 hz1
  omega

end FLatticePaper.Tiles.LOppAltZeroRowOneValues
