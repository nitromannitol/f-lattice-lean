import FLatticePaper.Tiles.LOppAltZeroTwoThreeValues
import FLatticePaper.Tiles.LOppAltZeroTwoBaseHead
import FLatticePaper.Tiles.LOppAltZeroTwoThirdTransport
import FLatticePaper.Tiles.CorrectedLQOppTwoBaseThreePositive

/-! # The pure-three added-head frame

The actual elongated head and opposite copy are expressed in the base
ladder coordinates used for the overlap and value calculations.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoThreeFrame

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open CorrectedHeadHeights CorrectedLQOppStd2ThreeSelect

set_option maxHeartbeats 400000 in
/-- The positive added head and opposite copy in the pure-three frame. -/
theorem frame (D : JointData) (f : Word → JSlice) (m : ℕ) :
    let v := List.replicate (m + 1) Digit.three
    let u := v ++ [Digit.two]
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    let H := head D f u true true 1
    H.odo = (f v).aOdd ∧
      H.off = ((1, -1) : Site) + B d + B d ∧
      H.aff = ((1, 1 - d) : Site) + (1, -d) ∧
      CorrectedHeadColumn.evenOff u true true = 0 ∧ outerAff u true true = 0 ∧
      CorrectedLQ.offQ (u ++ [Digit.three]) false = A d + B d ∧
      CorrectedLQ.affQ (u ++ [Digit.three]) false = (1, -d) := by
  dsimp only
  let v := List.replicate (m + 1) Digit.three
  let u := v ++ [Digit.two]
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  let H := head D f u true true 1
  have hw : CorrectedLQOppStd2ThreeRegisters.word m 0 = u := by
    simp [CorrectedLQOppStd2ThreeRegisters.word, u, v]
  have hphase : W1Odd (u ++ [Digit.three]) = false := by
    rw [ConnectedAltL.W1Odd_snoc_three, ← hw]
    exact CorrectedLQOppStd2ThreeRegisters.phase m 0
  have ho : CorrectedHeadColumn.evenOff u true true = 0 := by
    simp [CorrectedHeadColumn.evenOff, hphase, altOff, altQ0Coeff, coeffOff]
  have ha : outerAff u true true = 0 := by
    simp [outerAff, hphase, altAff, altQ0Coeff, coeffAffine]
  have hs := LOppAltZeroTwoThirdTransport.first_heads_stride D f v
  have hbaseodo : (head D f u true true 0).odo = (f v).aOdd := by
    change (head D f u false true 0).odo = _
    exact CorrectedLQOppTwo.head_odo D f v true
  have hoff := CorrectedLQOppStd2ThreeOffsets.offsets m 0 0 0
  dsimp only at hoff
  rw [hw] at hoff
  have hhead0 : (head D f u true true 0).off = ((1, -1) : Site) + B d := by
    change ConnectedAltL.eHeadPos u true 0 + CorrectedHeadColumn.evenOff u true true = _
    rw [ho, add_zero, hoff.2.2.1]
    simp [d]
  have hB : vP2 u = B d := by
    have h := (CorrectedLQOppStd2ThreeRegisters.periods m 0).2.1
    simpa [hw, A, B, d] using h
  have hap : aP2 u = ((1, -d) : Site) := by
    have hvp := BaseTileProps.parents_three (m + 1)
    change parentsAt v = _ at hvp
    rw [show u = v ++ [Digit.two] from rfl, aP2, parentsAt_append_singleton, hvp]
    apply Prod.ext <;> simp [d, Parents.step, Parents.current, Parents.combine, offsetA]
    all_goals ring
  have hhAff := (CorrectedLQOppTwoBaseThreePositiveFrame.local_affines m).2
  rw [hw] at hhAff
  change TileHalfTurnL.eAffAt u true (TileHalfTurnL.eHeadC u true 0) = (1, 1 - d) at hhAff
  have hheadAff : (head D f u true true 0).aff = ((1, 1 - d) : Site) := by
    change TileHalfTurnL.eAffAt u true (TileHalfTurnL.eHeadC u true 0) + outerAff u true true = _
    rw [ha, add_zero, hhAff]
  have hOpp : CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true = A d + B d := hoff.2.2.2.1
  have hC : CorrectedLQ.offQ (u ++ [Digit.three]) false = A d + B d := by
    rw [LOppAltZeroTwoGeometry.opposite_offset u, ho, zero_add, hOpp]
  have hStd := CorrectedLQOppTwoBaseThreePositive.outer_frame m
  dsimp only at hStd
  rw [hw] at hStd
  change outerAff u true false = 0 ∧ CorrectedLQOpp.oppAff (u ++ [Digit.three]) true = (1, -d) ∧ _ at hStd
  have hAff := CorrectedLQOppAlt.rel_aff u true
  change CorrectedLQ.affQ (u ++ [Digit.three]) false =
    outerAff u true true + (CorrectedLQOpp.oppAff (u ++ [Digit.three]) true - outerAff u true false) at hAff
  rw [ha, hStd.1, hStd.2.1] at hAff
  refine ⟨?_, ?_, ?_, ho, ha, hC, ?_⟩
  · exact hs.1.trans hbaseodo
  · rw [hs.2.1, hhead0, hB]
  · rw [hs.2.2, hheadAff, hap]
  · change CorrectedLQ.affQ (u ++ [Digit.three]) false = ((1, -d) : Site)
    exact hAff

set_option maxHeartbeats 400000 in
/-- The first and added heads meet at the base-ladder normalization point. -/
theorem heads_contact (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (f : Word → JSlice) (n m : ℕ)
    (hg : GoodBelow D f n) (hm : m + 1 < n) :
    let v := List.replicate (m + 1) Digit.three
    let u := v ++ [Digit.two]
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    let z : Site := (2, 2 * d + 3)
    z ∈ (head D f u true true 0).placed ∧ z ∈ (head D f u true true 1).placed := by
  dsimp only
  let v := List.replicate (m + 1) Digit.three
  let u := v ++ [Digit.two]
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  let z : Site := (2, 2 * d + 3)
  let H0 := head D f u true true 0
  let H1 := head D f u true true 1
  have hd : 4 ≤ d := by dsimp [d]; omega
  have hf := frame D f m
  change H1.odo = (f v).aOdd ∧ H1.off = ((1, -1) : Site) + B d + B d ∧ _ at hf
  have hs := LOppAltZeroTwoThirdTransport.first_heads_stride D f v
  change H1.odo = H0.odo ∧ H1.off = H0.off + vP2 u ∧ _ at hs
  have hB : vP2 u = B d := by
    have hp := (CorrectedLQOppStd2ThreeRegisters.periods m 0).2.1
    simpa [CorrectedLQOppStd2ThreeRegisters.word, u, v, A, B, d] using hp
  have h0off : H0.off = ((1, -1) : Site) + B d := by
    have he := hs.2.1
    rw [hB] at he
    calc
      H0.off = H1.off - B d := eq_sub_of_add_eq he.symm
      _ = _ := by rw [hf.2.1]; abel
  have h0odo : H0.odo = (f v).aOdd := hs.1.symm.trans hf.1
  have hb := CorrectedLQOppTwoBaseThreeValues.family_base_values D hS hA f n m hg hm
  have hchart0 : ((d - 1, d + 2) : Site) ∈ PaperAltBase.ladderAltF d := by
    simp only [PaperAltBase.ladderAltF, PaperAltBase.boxF, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Icc, Prod.mk.injEq]
    omega
  have hchart1 : ((2 * d - 2, 1) : Site) ∈ PaperAltBase.ladderAltF d := by
    simp only [PaperAltBase.ladderAltF, PaperAltBase.boxF, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Icc, Prod.mk.injEq]
    omega
  have h0 : z ∈ H0.placed := by
    apply JointRot.mem_placed.mpr
    rw [h0odo, h0off]
    apply (hb.2.2.2.2.1 _).2
    have he : z - (((1, -1) : Site) + B d) - (1, 1) = (d - 1, d + 2) := by
      apply Prod.ext <;> simp [z, B] <;> ring
    rw [he]
    exact (PaperAltDomains.ladderAltF_iff d (by omega) _).1 hchart0
  have h1 : z ∈ H1.placed := by
    apply JointRot.mem_placed.mpr
    rw [hf.1, hf.2.1]
    apply (hb.2.2.2.2.1 _).2
    have he : z - (((1, -1) : Site) + B d + B d) - (1, 1) = (2 * d - 2, 1) := by
      apply Prod.ext <;> simp [z, B] <;> ring
    rw [he]
    exact (PaperAltDomains.ladderAltF_iff d (by omega) _).1 hchart1
  exact ⟨h0, h1⟩

end FLatticePaper.Tiles.LOppAltZeroTwoThreeFrame
