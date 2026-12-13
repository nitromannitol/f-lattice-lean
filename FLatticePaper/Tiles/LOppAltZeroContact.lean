import FLatticePaper.Tiles.CorrectedHeadHeights
import FLatticePaper.Tiles.CorrectedLQAltAll
import FLatticePaper.Tiles.CorrectedLDisjoint

/-! # Consecutive heads at an alternate zero-run exit

At a non-base predecessor, the first two positive heads share an unexceptional
site. The inherited correction normalizes both head values at that site. -/

namespace FLatticePaper.Tiles.LOppAltZeroContact

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict

/-- The family head of an even L-correction in the correction's own frame. -/
def localHead (D : JointData) (f : Word → JSlice) (u : Word) (i : ℕ) : Piece :=
  JointRot.eHead D.S (fun w => (below f u w).tOdd) (fun w => (below f u w).tEven)
    (fun w => (below f u w).aOdd) (fun w => (below f u w).aEven) u true i

/-- The transverse affine factor of the child is the sum of the two parent
factors at an exit by `1` or `2`. -/
theorem child_transverse_affine (v : Word) (s : Digit) (hs : s ≠ Digit.three) :
    aP2 (v ++ [s]) = aP2 v + aQ2 v := by
  have hr : (regsAt (v ++ [s])).1 = some v := ConnectedAltL.regs_pre_fst v s hs
  unfold aP2
  rw [← (JointRot.parents_of_regs (v ++ [s])).1 v hr]
  apply Prod.ext
  · simp [aQ2, offsetA, Parents.current, Parents.combine]
  · simp [aQ2, offsetA, Parents.current, Parents.combine]
    exact add_comm _ _

/-- The inherited alternate odd odometer has the period and affine factor of
the head column at a zero-run exit. -/
theorem head_register_period (D : JointData) (f : Word → JSlice) (v : Word) (s : Digit)
    (hs : s ≠ Digit.three) (hg : GoodBelow D f ((v ++ [s]) ++ [Digit.three]).length) :
    LatticeSelfCompatible (f v).aOdd (vP2 (v ++ [s])) (aP2 (v ++ [s])) := by
  have hv : v.length < ((v ++ [s]) ++ [Digit.three]).length := by simp
  have hr : (regsAt (v ++ [s])).1 = some v := ConnectedAltL.regs_pre_fst v s hs
  obtain ⟨_, _, _, _, period⟩ := (hg v hv).2
  have h := period.1.2
  simpa only [vP2, aP2, ← (JointRot.parents_of_regs (v ++ [s])).1 v hr] using h

/-- Consecutive placed heads have one difference on their common domain. -/
theorem placed_head_difference (D : JointData) (f : Word → JSlice) (v : Word) (s : Digit)
    (hs : s ≠ Digit.three) (hg : GoodBelow D f ((v ++ [s]) ++ [Digit.three]).length) :
    ∃ c : ℤ, ∀ z ∈ (CorrectedHeadHeights.head D f (v ++ [s]) true true 0).placed,
      z ∈ (CorrectedHeadHeights.head D f (v ++ [s]) true true 1).placed →
        pieceVal (CorrectedHeadHeights.head D f (v ++ [s]) true true 0) z -
          pieceVal (CorrectedHeadHeights.head D f (v ++ [s]) true true 1) z = c := by
  have hv : EvenLDefined (v ++ [s]) := ⟨v, s, 0, hs, by simp⟩
  obtain ⟨κ, hκ, hnorm⟩ := CorrectedHeadHeights.normalized D f (v ++ [s]) true hg hv
  refine ⟨κ 1, fun z hz₀ hz₁ => ?_⟩
  have h := hnorm 0 z hz₀ hz₁
  simp only [hκ, zero_add] at h
  omega

/-- The first two positive heads of a zero-run correction share an unexceptional
site. Their inherited values agree there, and each head has its own constant
relative to the correction on its entire placed set. -/
theorem first_heads_contact (D : JointData) (f : Word → JSlice) (v : Word) (s : Digit)
    (hs : s ≠ Digit.three) (hn : ¬ IsBase v)
    (hg : GoodBelow D f ((v ++ [s]) ++ [Digit.three]).length) :
    let u := v ++ [s]
    let P := localHead D f u
    ∃ z c : Site, ∃ b₀ b₁ K : ℤ,
      c ∈ (f v).aOdd.dom ∧ c + vP2 u ∈ (f v).aOdd.dom ∧
      z ∈ (P 0).placed ∧ z ∉ (P 0).exc ∧ z ∈ (P 1).placed ∧ z ∉ (P 1).exc ∧
      z - (P 0).off = c + vP2 u ∧ z - (P 1).off = c ∧
      (∀ x ∈ (P 0).placed, ((f u).lEven true true).val x = pieceVal (P 0) x + b₀) ∧
      (∀ x ∈ (P 1).placed, ((f u).lEven true true).val x = pieceVal (P 1) x + b₁) ∧
      pieceVal (P 0) z + b₀ = pieceVal (P 1) z + b₁ ∧
      (∀ x ∈ (f v).aOdd.dom, x + vP2 u ∈ (f v).aOdd.dom →
        (f v).aOdd.val (x + vP2 u) - (f v).aOdd.val x - dotS (aP2 u) x = K) ∧
      b₁ - b₀ = K - dotS (aP2 u) (P 1).off := by
  let u := v ++ [s]
  let P := localHead D f u
  change ∃ z c : Site, ∃ b₀ b₁ K : ℤ,
      c ∈ (f v).aOdd.dom ∧ c + vP2 u ∈ (f v).aOdd.dom ∧
      z ∈ (P 0).placed ∧ z ∉ (P 0).exc ∧ z ∈ (P 1).placed ∧ z ∉ (P 1).exc ∧
      z - (P 0).off = c + vP2 u ∧ z - (P 1).off = c ∧
      (∀ x ∈ (P 0).placed, ((f u).lEven true true).val x = pieceVal (P 0) x + b₀) ∧
      (∀ x ∈ (P 1).placed, ((f u).lEven true true).val x = pieceVal (P 1) x + b₁) ∧
      pieceVal (P 0) z + b₀ = pieceVal (P 1) z + b₁ ∧
      (∀ x ∈ (f v).aOdd.dom, x + vP2 u ∈ (f v).aOdd.dom →
        (f v).aOdd.val (x + vP2 u) - (f v).aOdd.val x - dotS (aP2 u) x = K) ∧
      b₁ - b₀ = K - dotS (aP2 u) (P 1).off
  have lu : u.length < (u ++ [Digit.three]).length := by simp
  have lv : v.length < u.length := by simp [u]
  have hv : EvenLDefined u := ⟨v, s, 0, hs, by simp [u]⟩
  have hstrip : stripTrailing Digit.three u = u := by
    simp [u, JointRot.stripTrailing_snoc, hs]
  have hcount : trailingCount Digit.three u = 0 := by
    simp [u, JointRot.trailingCount_snoc, hs]
  have hreg : (regsAt (stripTrailing Digit.three u)).1 = some v := by
    rw [hstrip]
    exact ConnectedAltL.regs_pre_fst v s hs
  have hnb : ¬ IsBase u := CorrectedLDisjoint.not_base_snoc v s hn
  have hdouble : (!(stripTrailing Digit.three u).isEmpty &&
      (stripTrailing Digit.three u).all (fun d => decide (d = Digit.two))) = false := by
    cases h : (!(stripTrailing Digit.three u).isEmpty &&
        (stripTrailing Digit.three u).all (fun d => decide (d = Digit.two))) with
    | false => rfl
    | true =>
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
      have hnu : IsBase u := Or.inr (Or.inr (by rw [← hstrip]; exact h.2))
      exact (hnb hnu).elim
  have hexc (i : ℕ) : (P i).exc = ∅ := by
    simp [P, localHead, JointRot.eHead, hdouble]
  have hJv := (hg v (lv.trans lu)).1
  have hprev : ∀ w : Word, w.length < v.length → IsJointSlice D f w :=
    fun w hw => (hg w ((hw.trans lv).trans lu)).1
  have hsub := ConnectedL.altO_sub D f v hn hJv
  have hcorner := (JointRot.stdCorners_reg D f v hn hprev).1.c0
  let c := altOff v (altP0Coeff (W1Odd v) .dsP1Plus)
  have hoff : c + (vP2 v + vQ2 v) =
      altOff v (altP0Coeff (W1Odd v) .dsP1Minus) +
        (altShifts (W1Odd v) (vP2 v) (vQ1 v)).1 := by
    cases o : W1Odd v <;> simp [c, o, altOff, altP0Coeff, altShifts, coeffOff] <;>
      first | abel1 | (apply Prod.ext <;> simp <;> ring)
  have hc : c ∈ (f v).aOdd.dom := by
    simpa only [c, add_zero] using hsub.1 0 hcorner
  have hstep : vP2 u = vP2 v + vQ2 v := by
    change texV2 (parentsAt u).odd = _
    have hreg' : (regsAt u).1 = some v := hstrip ▸ hreg
    rw [← (JointRot.parents_of_regs u).1 v hreg']
    ext <;> simp [vP2, vQ2, Parents.current, Parents.combine, texV2] <;> ring
  have hcB : c + vP2 u ∈ (f v).aOdd.dom := by
    rw [hstep, hoff]
    simpa only [add_zero] using hsub.2.1 0 hcorner
  have hodo (i : ℕ) : (P i).odo = (f v).aOdd := by
    change regOdo D.S (fun w => (below f u w).aOdd) (fun w => (below f u w).aEven)
      (regsAt (stripTrailing Digit.three u)).1 true = _
    rw [hreg]
    exact congrArg JSlice.aOdd (JointRot.below_of_lt f u v lv)
  have hstride : (P 1).off = (P 0).off + vP2 u := by
    have h := (CorrectedHeadHeights.stride D f u true true 1).1
    simp only [if_true, Nat.cast_one, one_smul, hstrip] at h
    change (P 1).off + CorrectedHeadColumn.evenOff u true true =
      ((P 0).off + CorrectedHeadColumn.evenOff u true true) + vP2 u at h
    rw [add_comm (P 1).off, add_comm (P 0).off, add_assoc] at h
    exact add_left_cancel h
  have hstrideAff : (P 1).aff = (P 0).aff + aP2 u := by
    have h := (CorrectedHeadHeights.stride D f u true true 1).2
    simp only [if_true, Nat.cast_one, one_smul, hstrip] at h
    change (P 1).aff + CorrectedHeadHeights.outerAff u true true =
      ((P 0).aff + CorrectedHeadHeights.outerAff u true true) + aP2 u at h
    rw [add_comm (P 1).aff, add_comm (P 0).aff, add_assoc] at h
    exact add_left_cancel h
  let z := (P 1).off + c
  have hz0 : z - (P 0).off = c + vP2 u := by dsimp [z]; rw [hstride]; abel
  have hz1 : z - (P 1).off = c := by dsimp [z]; abel
  have h0 : z ∈ (P 0).placed := by
    rw [JointRot.mem_placed, hodo, hz0]
    exact hcB
  have h1 : z ∈ (P 1).placed := by
    rw [JointRot.mem_placed, hodo, hz1]
    exact hc
  have hR := ((hg u lu).1.2.2.2.2 true true hv).1
  have hmem (i : ℕ) (hi : i < 2) : P i ∈
      evenLPieces D.S (fun w => (below f u w).tOdd) (fun w => (below f u w).tEven)
        (fun w => (below f u w).aOdd) (fun w => (below f u w).aEven) u true true := by
    dsimp only [P, localHead]
    rw [JointRot.evenLPieces_split]
    simp only [List.mem_append, List.mem_map, List.mem_range, hcount, if_true, Nat.sub_zero]
    exact Or.inr ⟨i, by omega, rfl⟩
  obtain ⟨b₀, hb₀⟩ := hR.2 (P 0) (hmem 0 (by omega))
  obtain ⟨b₁, hb₁⟩ := hR.2 (P 1) (hmem 1 (by omega))
  obtain ⟨K, hK⟩ := head_register_period D f v s hs hg
  have he0 : z ∉ (P 0).exc := by rw [hexc]; exact Set.notMem_empty _
  have he1 : z ∉ (P 1).exc := by rw [hexc]; exact Set.notMem_empty _
  have hvals : pieceVal (P 0) z + b₀ = pieceVal (P 1) z + b₁ := by
    have a := hb₀ z h0 he0
    have b := hb₁ z h1 he1
    change ((f u).lEven true true).val z = pieceVal (P 0) z + b₀ at a
    change ((f u).lEven true true).val z = pieceVal (P 1) z + b₁ at b
    exact a.symm.trans b
  have hplaced := AlternatePeriodComparison.placed_difference hK (P 0) (P 1)
    (hodo 0) (hodo 1) hstride hstrideAff z h0 h1
  refine ⟨z, c, b₀, b₁, K, hc, hcB, h0, he0, h1, he1, hz0, hz1, ?_, ?_, hvals, hK, ?_⟩
  · intro x hx
    exact hb₀ x hx (by rw [hexc]; exact Set.notMem_empty _)
  · intro x hx
    exact hb₁ x hx (by rw [hexc]; exact Set.notMem_empty _)
  · linarith only [hvals, hplaced]

end FLatticePaper.Tiles.LOppAltZeroContact
