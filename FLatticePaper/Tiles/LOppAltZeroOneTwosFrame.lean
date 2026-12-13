import FLatticePaper.Tiles.LOppAltZeroOneTwosChart
import FLatticePaper.Tiles.CorrectedLQOppStd0
import FLatticePaper.Tiles.CorrectedHeadHeights
import FLatticePaper.Tiles.LOppAltZeroActualInterface

/-! # Physical positions after a pure-two exit by one

The two register periods determine the actual stem, bridge, heads, and
opposite-register offsets in the alternate child.
-/

namespace FLatticePaper.Tiles.LOppAltZeroOneTwosFrame

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly CorrectedHeadColumn CorrectedHeadHeights ConnectedAltL

set_option maxHeartbeats 400000 in
/-- The actual positive correction and opposite-copy positions. -/
theorem positions (D : JointData) (f : Word → JSlice) (m : ℕ) :
    let v := List.replicate (m + 1) Digit.two
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let d : ℤ := 2 * (m + 1 : ℕ) + 3
    W1Odd u = true ∧
      vP1 u = (d + 1, d - 1) ∧ vP2 u = (-1, d) ∧
      vQ1 u = (d, d - 2) ∧ vQ2 u = (-2, 2 * d - 2) ∧
      evenOff u true true = (d + 1, d - 1) ∧
      eStemPos u true 0 + evenOff u true true = (d + 1, d - 1) ∧
      TileHalfTurnL.eBridgePos u true + evenOff u true true = (2 * d + 2, 2 * d - 2) ∧
      (head D f u true true 0).off = (2 * d, 3 * d - 3) ∧
      (head D f u true true 1).off = (2 * d - 1, 4 * d - 3) ∧
      CorrectedLQ.offQ w false = (-1, d) ∧
      CorrectedLQ.offQ w false + q0Off u .q1Plus = (d, 2 * d - 1) ∧
      CorrectedLQ.offQ w false + q0Off u .p1DMinus = (d - 3, 4 * d - 4) := by
  dsimp only
  let v := List.replicate (m + 1) Digit.two
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let d : ℤ := 2 * (m + 1 : ℕ) + 3
  have hstrip : stripTrailing Digit.three u = u := by simp [u, JointRot.stripTrailing_snoc]
  have hcount : trailingCount Digit.three u = 0 := by simp [u, JointRot.trailingCount_snoc]
  have hlast : u.getLast? = some Digit.one := by simp [u]
  have hpre : stripTrailing Digit.three u = LBaseHeads.twos (m + 1) ++ [Digit.one] := by
    simpa [u, v, LBaseHeads.twos] using hstrip
  have hphase : W1Odd u = true := (LBaseHeads.pre_facts u (m + 1) hpre).2.1
  have hphaseW : W1Odd w = true := by simp [w, ConnectedAltL.W1Odd_snoc_three, hphase]
  have haxes := LBaseHeads.pre_vecs u (m + 1) hpre
  rw [hstrip] at haxes
  have hA : vP1 u = ((d + 1, d - 1) : Site) := by
    rw [haxes.1]
    apply Prod.ext <;> simp [d] <;> ring
  have hB : vP2 u = ((-1, d) : Site) := by
    simpa [d, LBaseHeads.step] using haxes.2.1
  have hU : vQ1 u = ((d, d - 2) : Site) := by
    convert haxes.2.2.1 using 1
    simp [d]
    ring
  have hV : vQ2 u = ((-2, 2 * d - 2) : Site) := by
    convert haxes.2.2.2 using 1
    simp [d]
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
      vP1 u + ((-1, -1) : Site) + ((i : ℤ) + 1) • LBaseHeads.step (m + 1) + vP1 u := by
    change eHeadPos u true i + evenOff u true true = _
    rw [LBaseHeads.head_off u (m + 1) hpre true i, hBridge, hO]
    abel
  have hQ : q0Off u .q1Plus = vP1 u := by simp [q0Off, offsetQ0, hphase]
  have hP : q0Off u .p1DMinus = vQ1 u + vQ2 u := by simp [q0Off, offsetQ0, hphase]
  refine ⟨hphase, hA, hB, hU, hV, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hO, hA]
  · rw [hStem, hO, hA, zero_add]
  · rw [hBridge, hO, hA]
    apply Prod.ext <;> simp [d] <;> ring
  · rw [hHead, hA]
    apply Prod.ext <;> simp [LBaseHeads.step, d] <;> ring
  · rw [hHead, hA]
    apply Prod.ext <;> simp [LBaseHeads.step, d] <;> ring
  · rw [hC, hB]
  · rw [hC, hQ, hA, hB]
    apply Prod.ext <;> simp [d]
    all_goals ring
  · rw [hC, hP, hB, hU, hV]
    apply Prod.ext <;> simp [d] <;> ring

/-- The compared pieces occupy entries zero and two of the actual
alternate even decomposition. -/
theorem positive_entries (D : JointData) (f : Word → JSlice) (m : ℕ) :
    let v := List.replicate (m + 1) Digit.two
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    (aEP D f w)[0]? = some (outer f u true true) ∧
      (aEP D f w)[2]? = some
        (stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)) := by
  let v := List.replicate (m + 1) Digit.two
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
/-- The actual affine factors of the added head and the selected odd copy. -/
theorem odd_overlap_affines (D : JointData) (f : Word → JSlice) (m : ℕ) :
    let v := List.replicate (m + 1) Digit.two
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let j : ℤ := m + 1
    (head D f u true true 1).aff = (2 * (j + 1), -2 * (j + 2)) ∧
      q0Aff u .p1DMinus + CorrectedLQ.affQ w false = (3 * j + 2, -(3 * j + 5)) := by
  dsimp only
  let v := List.replicate (m + 1) Digit.two
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let j : ℤ := m + 1
  have hphase : W1Odd u = true := (positions D f m).1
  have hphaseW : W1Odd w = true := by simp [w, ConnectedAltL.W1Odd_snoc_three, hphase]
  have hvp := BaseTileProps.parents_two (m + 1)
  change parentsAt v = _ at hvp
  have hP : aP2 u = ((j + 1, -(j + 2)) : Site) := by
    apply Prod.ext <;>
      simp [aP2, u, hvp, parentsAt_append_singleton, Parents.step, Parents.current,
        Parents.combine, offsetA, j]
    all_goals ring
  have hQ : aQ2 u = ((2 * j + 1, -(2 * j + 3)) : Site) := by
    apply Prod.ext <;>
      simp [aQ2, u, hvp, parentsAt_append_singleton, Parents.step, Parents.current,
        Parents.combine, offsetA, j]
    all_goals ring
  have hR : q0Aff u .p1DMinus = aQ2 u := by
    simp [q0Aff, pairAffine, hphase, aQ2, offsetA]
  have hO : CorrectedLQ.affQ w false = aP2 u := by
    simp [CorrectedLQ.affQ, hphaseW, altAff, altQ0Coeff, coeffAffine, aP2, offsetA,
      w, parentsAt_append_singleton, Parents.step]
  change (head D f u true true 1).aff = ((2 * (j + 1), -2 * (j + 2)) : Site) ∧
    q0Aff u .p1DMinus + CorrectedLQ.affQ w false = ((3 * j + 2, -(3 * j + 5)) : Site)
  constructor
  · rw [(LOppAltZeroActualInterface.interface_frames D f v).2.1, hP]
    apply Prod.ext <;> simp <;> ring
  · rw [hR, hO, hP, hQ]
    apply Prod.ext <;> simp <;> ring

end FLatticePaper.Tiles.LOppAltZeroOneTwosFrame
