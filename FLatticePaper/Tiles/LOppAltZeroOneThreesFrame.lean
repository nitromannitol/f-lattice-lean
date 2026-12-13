import FLatticePaper.Tiles.LOppAltZeroOneThreesChart
import FLatticePaper.Tiles.LOppAltZeroOneTwosFrame
import FLatticePaper.Tiles.CorrectedLQThreesHeadFrame
import FLatticePaper.Tiles.LOppAltZeroRowOneValues

/-! # Physical positions after a pure-three exit by one

The base periods determine the positive correction and the six opposite
register-copy positions.
-/

namespace FLatticePaper.Tiles.LOppAltZeroOneThreesFrame

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly CorrectedHeadColumn CorrectedHeadHeights ConnectedAltL

set_option maxHeartbeats 400000 in
/-- The periods and actual positive correction and opposite-copy positions. -/
theorem positions (D : JointData) (f : Word → JSlice) (m : ℕ) :
    let v := List.replicate (m + 1) Digit.three
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    W1Odd u = true ∧
      vP1 u = (2 * d, 2) ∧ vP2 u = (1 - d, d + 1) ∧
      vQ1 u = (d + 1, 1) ∧ vQ2 u = (-d, d + 2) ∧
      evenOff u true true = (2 * d, 2) ∧
      eStemPos u true 0 + evenOff u true true = (2 * d, 2) ∧
      TileHalfTurnL.eBridgePos u true + evenOff u true true = (4 * d, 4) ∧
      (head D f u true true 0).off = (2 * d + 2, d + 4) ∧
      (head D f u true true 1).off = (d + 3, 2 * d + 5) ∧
      CorrectedLQ.offQ w false = (1 - d, d + 1) ∧
      CorrectedLQ.offQ w false + q0Off u .q1Plus = (d + 1, d + 3) ∧
      CorrectedLQ.offQ w false + q0Off u .p1DMinus = (2 - d, 2 * d + 4) := by
  let v := List.replicate (m + 1) Digit.three
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  have hstrip : stripTrailing Digit.three u = u := by simp [u, JointRot.stripTrailing_snoc]
  have hcount : trailingCount Digit.three u = 0 := by simp [u, JointRot.trailingCount_snoc]
  have hlast : u.getLast? = some Digit.one := by simp [u]
  have hphase : W1Odd u = true := by
    rw [show u = v ++ [Digit.one] from rfl, ConnectedAltL.W1Odd_snoc_one]
    simp [v, W1Odd, BaseTileProps.phase_three]
  have hphaseW : W1Odd w = true := by simp [w, ConnectedAltL.W1Odd_snoc_three, hphase]
  have hA : vP1 u = ((2 * d, 2) : Site) := by
    apply Prod.ext <;> simp [vP1, u, v, d, parentsAt_append_singleton,
      BaseTileProps.parents_three, Parents.step, Parents.current, Parents.combine, texV1Odd]
    all_goals ring
  have hB : vP2 u = ((1 - d, d + 1) : Site) := by
    apply Prod.ext <;> simp [vP2, u, v, d, parentsAt_append_singleton,
      BaseTileProps.parents_three, Parents.step, Parents.current, Parents.combine, texV2] <;>
      ring
  have hU : vQ1 u = ((d + 1, 1) : Site) := by
    apply Prod.ext <;> simp [vQ1, u, v, d, parentsAt_append_singleton,
      BaseTileProps.parents_three, Parents.step, Parents.current, Parents.combine, texV1Even]
    all_goals ring
  have hV : vQ2 u = ((-d, d + 2) : Site) := by
    apply Prod.ext <;> simp [vQ2, u, v, d, parentsAt_append_singleton,
      BaseTileProps.parents_three, Parents.step, Parents.current, Parents.combine, texV2] <;>
      ring
  have hp1 : vP1 w = vP1 u := by simp [vP1, w, parentsAt_append_singleton, Parents.step]
  have hp2 : vP2 w = vP2 u := by simp [vP2, w, parentsAt_append_singleton, Parents.step]
  have hO : evenOff u true true = vP1 u := by
    simp [evenOff, hphaseW, ← hp1, w, altOff, altQ0Coeff, coeffOff]
  have hC : CorrectedLQ.offQ w false = vP2 u := by
    simp [CorrectedLQ.offQ, hphaseW, altOff, altQ0Coeff, coeffOff, hp2]
  have hStem : eStemPos u true 0 = 0 := by
    simp [eStemPos, evenLInitOff, q0Off, offsetQ0, hphase, altOff, coeffOff]
  have hBridge : TileHalfTurnL.eBridgePos u true = vP1 u := by
    simp [TileHalfTurnL.eBridgePos, hstrip, hcount, hlast, hphase, evenKCoeff,
      evenLInitOff, q0Off, offsetQ0, altOff, coeffOff]
  have hHead (i : ℕ) : (head D f u true true i).off =
      ((d + 1, 1) : Site) + ((i : ℤ) + 1) • (1 - d, d + 1) + (2 * d, 2) := by
    have hh := (CorrectedLQThreesHeadFrame.exit_one (m + 1) 0 i).2.2.1
    simp only [List.replicate_zero, List.append_nil] at hh
    change eHeadPos u true i + evenOff u true true = _
    rw [hh, hO, hA]
    apply Prod.ext <;> simp [d]
  have hQ : q0Off u .q1Plus = vP1 u := by simp [q0Off, offsetQ0, hphase]
  have hP : q0Off u .p1DMinus = vQ1 u + vQ2 u := by simp [q0Off, offsetQ0, hphase]
  refine ⟨hphase, hA, hB, hU, hV, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hO, hA]
  · rw [hStem, hO, hA, zero_add]
  · rw [hBridge, hO, hA]
    apply Prod.ext <;> simp [d]
    all_goals ring
  · rw [hHead]
    apply Prod.ext <;> simp [d] <;> ring
  · rw [hHead]
    apply Prod.ext <;> simp [d] <;> ring
  · rw [hC, hB]
  · rw [hC, hQ, hA, hB]
    apply Prod.ext <;> simp [d] <;> ring
  · rw [hC, hP, hB, hU, hV]
    apply Prod.ext <;> simp [d] <;> ring

/-- The compared pieces occupy entries zero and two of the alternate
even decomposition. -/
theorem positive_entries (D : JointData) (f : Word → JSlice) (m : ℕ) :
    let v := List.replicate (m + 1) Digit.three
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    (aEP D f w)[0]? = some (outer f u true true) ∧
      (aEP D f w)[2]? = some
        (stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)) := by
  let v := List.replicate (m + 1) Digit.three
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  have hr1 : (regsAt u).1 = some v := by
    rw [show u = v ++ [Digit.one] from rfl, ConnectedAltL.regs_snoc_one]
  have hr : regsAt w = (some v, some u) := by
    rw [show w = u ++ [Digit.three] from rfl, WeakStepPaper.regsAt_snoc]
    simp [regStep, hr1]
  have hv : v.length < w.length := by simp [w, u]
  have hL := (CorrectedLQ.aEP_entries D f u v hr hv true).1
  have hQ := (CorrectedLQ.aEP_entries D f u v hr hv false).2
  change (aEP D f w)[0]? = some (outer f u true true) ∧ (aEP D f w)[2]? = some
    (stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false))
  constructor
  · simpa only [CorrectedLQ.offL, CorrectedLQ.affL, outer, evenOff, outerAff, if_true] using hL
  · exact hQ

set_option maxHeartbeats 400000 in
/-- The affine factors of the two heads and the selected standard copies. -/
theorem overlap_affines (D : JointData) (f : Word → JSlice) (m : ℕ) :
    let v := List.replicate (m + 1) Digit.three
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    (head D f u true true 0).aff = (1, -d) ∧
      (head D f u true true 1).aff = (2, -2 * d) ∧
      q0Aff u .q1Plus + CorrectedLQ.affQ w false = (1, -d) ∧
      q0Aff u .p1DMinus + CorrectedLQ.affQ w false = (2, -2 * d - 1) := by
  let v := List.replicate (m + 1) Digit.three
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  have hphase : W1Odd u = true := (positions D f m).1
  have hphaseW : W1Odd w = true := by simp [w, ConnectedAltL.W1Odd_snoc_three, hphase]
  have hvp := BaseTileProps.parents_three (m + 1)
  change parentsAt v = _ at hvp
  have hP : aP2 u = ((1, -d) : Site) := by
    apply Prod.ext <;>
      simp [aP2, u, hvp, parentsAt_append_singleton, Parents.step, Parents.current,
        Parents.combine, offsetA, d]
    all_goals ring
  have hQ : aQ2 u = ((1, -d - 1) : Site) := by
    apply Prod.ext <;>
      simp [aQ2, u, hvp, parentsAt_append_singleton, Parents.step, Parents.current,
        Parents.combine, offsetA, d]
    all_goals ring
  have hR : q0Aff u .p1DMinus = aQ2 u := by
    simp [q0Aff, pairAffine, hphase, aQ2, offsetA]
  have hO : CorrectedLQ.affQ w false = aP2 u := by
    simp [CorrectedLQ.affQ, hphaseW, altAff, altQ0Coeff, coeffAffine, aP2, offsetA,
      w, parentsAt_append_singleton, Parents.step]
  have hcase := LOppAltZeroRowOneValues.case_affines D f v
  change (head D f u true true 0).aff = aP2 v + aQ2 v ∧
    q0Aff u .q1Plus + CorrectedLQ.affQ w false = aP2 v + aQ2 v at hcase
  have hchild : aP2 u = aP2 v + aQ2 v :=
    LOppAltZeroContact.child_transverse_affine v Digit.one (by decide)
  rw [← hchild] at hcase
  change (head D f u true true 0).aff = ((1, -d) : Site) ∧
    (head D f u true true 1).aff = (2, -2 * d) ∧
    q0Aff u .q1Plus + CorrectedLQ.affQ w false = (1, -d) ∧
    q0Aff u .p1DMinus + CorrectedLQ.affQ w false = (2, -2 * d - 1)
  refine ⟨hcase.1.trans hP, ?_, hcase.2.trans hP, ?_⟩
  · rw [(LOppAltZeroActualInterface.interface_frames D f v).2.1, hP]
    apply Prod.ext <;> simp
    all_goals ring
  · rw [hR, hO, hP, hQ]
    apply Prod.ext <;> simp
    all_goals ring

end FLatticePaper.Tiles.LOppAltZeroOneThreesFrame
