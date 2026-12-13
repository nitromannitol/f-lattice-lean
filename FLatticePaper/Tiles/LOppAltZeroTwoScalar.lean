import FLatticePaper.Tiles.LOppAltZeroTwoHorizontal
import FLatticePaper.Tiles.LOppAltZeroTwoPeriodIdentity

/-! # Scalar reduction of the second-entry comparison

The adjacent plain even donor cancels from the translated increment. Its
remaining discrepancy is a scalar depending on the actual reading constants.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoScalar

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open LCorrecProps CorrectedHeadHeights
open LOppAltZeroTwoSecondEntryValues LOppAltZeroTwoAdjacentPlain LOppAltZeroTwoHorizontal

set_option maxHeartbeats 400000 in
/-- The adjacent odd-register affine factor and the two even-child entry
factors combine to the odd child's transverse affine factor. -/
theorem entry_affine_identity (v : Word) :
    let u := v ++ [Digit.two]
    aP2 v + q0Aff u .p1DMinus - q0Aff u .q1Plus = aP2 u := by
  dsimp only
  have hp : W1Odd (v ++ [Digit.two]) = W1Odd v := ConnectedAltL.W1Odd_snoc_two v
  cases ho : W1Odd v <;> apply Prod.ext
  all_goals simp [q0Aff, aP2, pairAffine, offsetA, hp, ho,
    parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine] <;> ring

/-- The signed odd shift expressed as a translation of the physical point. -/
theorem signed_point_affine (v : Word) (C z : Site) :
    signedPoint v (z - (C + q0Off (v ++ [Digit.two]) .p1DMinus)) =
      z + (if W1Odd v then -vP1 (v ++ [Digit.two]) else vP1 (v ++ [Digit.two])) -
        (C + q0Off (v ++ [Digit.two]) .p1DMinus) := by
  cases ho : W1Odd v <;> simp [signedPoint, ho] <;> abel

/-- The second and fourth even-child entries have the even-parent affine
factor and zero affine factor, respectively. -/
theorem entry_affine_factors (v : Word) :
    let u := v ++ [Digit.two]
    q0Aff u .p1DMinus = aQ2 u ∧ q0Aff u .q1Plus = 0 := by
  dsimp only
  have hp : W1Odd (v ++ [Digit.two]) = W1Odd v := ConnectedAltL.W1Odd_snoc_two v
  cases ho : W1Odd v <;> constructor <;> apply Prod.ext
  all_goals simp [q0Aff, aQ2, pairAffine, offsetA, hp, ho]

/-- The physical affine factor of the opposite child is the odd child's
transverse affine factor. -/
theorem outer_affine_factor (D : JointData) (f : Word → JSlice) (v : Word) :
    CorrectedLQ.affQ ((v ++ [Digit.two]) ++ [Digit.three]) false = aP2 (v ++ [Digit.two]) := by
  have h := (LOppAltZeroTwoPeriodIdentity.affine_frame D f v).2
  have hp := (entry_affine_factors v).1
  rw [hp] at h
  exact add_right_cancel h

/-- The signed odd-period shift has affine increment `-2` in either phase. -/
theorem signed_shift_affine (v : Word) :
    dotS (aP2 v) (if W1Odd v then -vP1 (v ++ [Digit.two]) else vP1 (v ++ [Digit.two])) = -2 := by
  have hdet := AltParentSharedSites.phase_at v
  cases ho : W1Odd v <;>
    simp [ho, Fraction.det, dotS, aP2, vP1, texV1Odd, offsetA,
      parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine] at hdet ⊢ <;>
    nlinarith [hdet]

/-- The scalar comparison has the same normalized form in both phases. -/
theorem scalar_normal_form (D : JointData) (f : Word → JSlice) (v : Word)
    (b₀ b₁ k₂ k₄ c k : ℤ) :
    let u := v ++ [Digit.two]
    let B := vP2 u
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let H₀ := head D f u true true 0
    let po := q0Off u .p1DMinus
    let qa := q0Aff u .q1Plus
    let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
    (dotS (aP2 v) ((if W1Odd v then -vP1 u else vP1 u) - (C + po)) +
          dotS (a + qa) B + k + c + k₂ - k₄ = dotS H₀.aff B + b₁ - b₀) ↔
      k + c + k₂ - k₄ =
        dotS H₀.aff B + b₁ - b₀ + 2 + dotS (aP2 v) (C + po) - dotS (aP2 u) B := by
  dsimp only
  have hshift := signed_shift_affine v
  have hq := (entry_affine_factors v).2
  have ha := outer_affine_factor D f v
  rw [hq, add_zero, ha]
  simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    mul_add, mul_sub] at hshift ⊢
  constructor <;> intro h <;> linarith [hshift, h]

set_option maxHeartbeats 400000 in
/-- Once the plain even value has cancelled, the physical increment is
equivalent to a single equation in the reading constants. -/
theorem increment_iff_scalar (v : Word) (C a headAff z : Site)
    (Q L b₀ b₁ k₂ k₄ c k : ℤ)
    (hL : L = Q + dotS (aP2 v)
      (signedPoint v (z - (C + q0Off (v ++ [Digit.two]) .p1DMinus))) + k + c) :
    let u := v ++ [Digit.two]
    let B := vP2 u
    let po := q0Off u .p1DMinus
    let pa := q0Aff u .p1DMinus
    let qa := q0Aff u .q1Plus
    L + dotS (a + pa) z + k₂ - (Q + dotS (a + qa) (z - B) + k₄) =
        dotS headAff B + dotS (aP2 u) z + b₁ - b₀ ↔
      dotS (aP2 v) ((if W1Odd v then -vP1 u else vP1 u) - (C + po)) +
          dotS (a + qa) B + k + c + k₂ - k₄ =
        dotS headAff B + b₁ - b₀ := by
  dsimp only
  have hc := congrArg (fun p : Site => dotS p z) (entry_affine_identity v)
  rw [signed_point_affine v C z] at hL
  simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    mul_add, mul_sub, add_mul, sub_mul] at hc hL ⊢
  constructor <;> intro h <;> linarith [hc, hL, h]

set_option maxHeartbeats 400000 in
/-- The remaining second-entry comparison is equivalent to one scalar
equation, with the head, child, and plain-register reading constants kept
from their actual piece decompositions. -/
theorem remaining_comparison_scalar (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hB : PaperAltBdry D)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (v q : Word)
    (hv : ¬ IsBase v) (hq : (regsAt v).2 = some q)
    (hg : GoodBelow D f ((v ++ [Digit.two]) ++ [Digit.three]).length)
    (cShort : ℤ)
    (hshort : let u := v ++ [Digit.two]
      let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
      let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
      ∀ z ∈ (head D f u true true 0).placed, z - C ∈ (f u).tEven.dom →
        pieceVal (outer f u true true) z - ((f u).tEven.val (z - C) + dotS a z) = cShort) :
    let u := v ++ [Digit.two]
    let B := vP2 u
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
    let H₀ := head D f u true true 0
    let H₁ := head D f u true true 1
    let po := q0Off u .p1DMinus
    let pa := q0Aff u .p1DMinus
    let qo := q0Off u .q1Plus
    let qa := q0Aff u .q1Plus
    let P₂ := stdPiece ((f v).lOdd true false) po pa
    let Q₄ := stdPiece (f q).tEven qo qa
    ∃ b₀ b₁ k₂ k₄ c k : ℤ,
      (∀ z ∈ H₀.placed, pieceVal (outer f u true true) z = pieceVal H₀ z + b₀) ∧
      (∀ z ∈ H₁.placed, pieceVal (outer f u true true) z = pieceVal H₁ z + b₁) ∧
      (∀ z, z - C ∈ P₂.placed →
        (f u).tEven.val (z - C) + dotS a z =
          ((f v).lOdd true false).val (z - (C + po)) + dotS (a + pa) z + k₂) ∧
      (∀ z, z - C ∈ Q₄.placed →
        (f u).tEven.val (z - C) + dotS a z =
          (f q).tEven.val (z - (C + qo)) + dotS (a + qa) z + k₄) ∧
      (∀ z ∈ H₁.placed, z - C ∈ P₂.placed →
        let t := z - (C + po)
        let r := signedPoint v t - plainOffset v
        ((f v).lOdd true false).val t =
          (f q).tEven.val r + dotS (aP2 v) (signedPoint v t) + k + c) ∧
      ∀ z ∈ remainingEntryTwo D f v,
        (pieceVal (outer f u true true) z -
            ((f u).tEven.val (z - C) + dotS a z) = cShort ↔
          k + c + k₂ - k₄ =
            dotS H₀.aff B + b₁ - b₀ + 2 + dotS (aP2 v) (C + po) - dotS (aP2 u) B) := by
  dsimp only
  let u := v ++ [Digit.two]
  let B := vP2 u
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
  let H₀ := head D f u true true 0
  let H₁ := head D f u true true 1
  let po := q0Off u .p1DMinus
  let pa := q0Aff u .p1DMinus
  let qo := q0Off u .q1Plus
  let qa := q0Aff u .q1Plus
  let P₂ := stdPiece ((f v).lOdd true false) po pa
  obtain ⟨b₀, b₁, k₂, k₄, h₀, h₁, h₂, h₄, hinc⟩ :=
    remaining_comparison_iff_increment D f v q hv hq hg cShort hshort
  obtain ⟨c, k, hplain⟩ := second_entry_plain_values D hS hA hB hlS f v q hv hq hg
  refine ⟨b₀, b₁, k₂, k₄, c, k, h₀, h₁, h₂, h₄, ?_, ?_⟩
  · intro z hz hp
    exact (hplain z hz hp).2.2.1
  · intro z hz
    let t := z - (C + po)
    let r := signedPoint v t - plainOffset v
    have hp := hplain z hz.1 hz.2.1
    have hcomp := hinc z hz hp.2.2.2.2
    have he : (z - B) - (C + qo) =
        (if W1Odd v then r + vQ1 v else r - vQ1 v) :=
      translated_coordinate v C z
    have hvq : (f q).tEven.val ((z - B) - (C + qo)) = (f q).tEven.val r := by
      rw [he]
      exact hp.2.2.2.1
    rw [hvq] at hcomp
    exact (hcomp.trans (increment_iff_scalar v C a H₀.aff z ((f q).tEven.val r)
      (((f v).lOdd true false).val t) b₀ b₁ k₂ k₄ c k hp.2.2.1)).trans
        (scalar_normal_form D f v b₀ b₁ k₂ k₄ c k)

end FLatticePaper.Tiles.LOppAltZeroTwoScalar
