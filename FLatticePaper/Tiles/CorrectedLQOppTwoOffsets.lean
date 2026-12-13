import FLatticePaper.Tiles.CorrectedLQOppTwoPieces
import FLatticePaper.Tiles.CorrectedLQOppStd

/-! # Positive offsets after the first exit from twos

The short correction uses the positive odd period for its stems and bridge,
and the positive second odd period for its heads. The opposite displacement
and the selected even-register offset are expressed in the same frame.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppTwoOffsets

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily LCorrecProps ConnectedAltL SurgicalAlt SurgicalDict
open CorrectedLQOppTwoRegisters CorrectedLQOppTwoSelect
open CorrectedLQOppStd CorrectedLQOpp

/-- Positive offsets for the stems, bridge, heads, opposite tile and target register. -/
theorem offsets (m k t i : ℕ) :
    let w := word m k
    let d : ℤ := 2 * m + 3
    eStemPos w true t = (t : ℤ) • A d ∧
      TileHalfTurnL.eBridgePos w true = ((k : ℤ) + 1) • A d ∧
      eHeadPos w true i = U d k + ((i : ℤ) + 1) • B d ∧
      oppStd (w ++ [Digit.three]) true = B d - A d ∧
      q0Off w (oppSub true) = A d := by
  dsimp only
  let v := List.replicate m Digit.two
  let w := word m k
  let d : ℤ := 2 * m + 3
  change eStemPos w true t = (t : ℤ) • A d ∧
    TileHalfTurnL.eBridgePos w true = ((k : ℤ) + 1) • A d ∧
    eHeadPos w true i = U d k + ((i : ℤ) + 1) • B d ∧
    oppStd (w ++ [Digit.three]) true = B d - A d ∧ q0Off w (oppSub true) = A d
  have hpre : stripTrailing Digit.three w = v ++ [Digit.one] :=
    JointRot.strip_of_defined _ _ (by decide) v k
  have hcnt : trailingCount Digit.three w = k :=
    CorrectedLQThreesHeadFrame.trailing_count v Digit.one (by decide) k
  have hphase : W1Odd w = true := CorrectedLQOppTwoRegisters.phase m k
  have hp := JointRot.parents_append_threes (v ++ [Digit.one]) k
  change parentsAt w = _ at hp
  have hvp := BaseTileProps.parents_two m
  change parentsAt v = _ at hvp
  have hper := periods m k
  change vP1 w = A d ∧ vP2 w = B d ∧ vQ1 w = U d k ∧ vQ2 w = V d k at hper
  have hnext := periods m (k + 1)
  have hp1 : vP1 (w ++ [Digit.three]) = A d := by
    rw [← word_succ m k]
    exact hnext.1
  have hp2 : vP2 (w ++ [Digit.three]) = B d := by
    rw [← word_succ m k]
    exact hnext.2.1
  have hstem : eStemPos w true t = (t : ℤ) • A d := by
    unfold eStemPos
    simp only [evenLInitOff, if_true, q0Off]
    rw [hphase, hpre]
    simp only [altOff, vP1, vP2, vQ1, vQ2]
    rw [hp, parentsAt_append_singleton, hvp]
    apply Prod.ext
    all_goals simp [A, d, evenKCoeff, offsetQ0, coeffOff,
      Parents.step, Parents.current, Parents.combine, texV1Odd, texV1Even, texV2]
    all_goals ring_nf
    all_goals simp
  have hbridge : TileHalfTurnL.eBridgePos w true = ((k : ℤ) + 1) • A d := by
    unfold TileHalfTurnL.eBridgePos
    simp only [evenLInitOff, if_true, q0Off]
    rw [hcnt, hphase, hpre]
    simp only [altOff, vP1, vP2, vQ1, vQ2]
    rw [hp, parentsAt_append_singleton, hvp]
    apply Prod.ext
    all_goals simp [A, d, evenKCoeff, offsetQ0, coeffOff,
      Parents.step, Parents.current, Parents.combine, texV1Odd, texV1Even, texV2]
    all_goals ring_nf
    all_goals simp
  have hhead : eHeadPos w true i = U d k + ((i : ℤ) + 1) • B d := by
    have hf := LBaseHeads.head_off w m hpre true i
    rw [hf, hbridge]
    simp only [if_true]
    apply Prod.ext <;> simp [U, A, B, d, LBaseHeads.step] <;> ring
  have hopp : oppStd (w ++ [Digit.three]) true = B d - A d := by
    simp [oppStd, p0Off, offsetP0, W1Odd_snoc_three, hphase, hp1, hp2]
  have htarget : q0Off w (oppSub true) = A d := by
    simp [oppSub, q0Off, offsetQ0, hphase, hper.1]
  exact ⟨hstem, hbridge, hhead, hopp, htarget⟩

end FLatticePaper.Tiles.CorrectedLQOppTwoOffsets
