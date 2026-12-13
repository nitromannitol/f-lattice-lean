import FLatticePaper.Tiles.CorrectedLQOppStd2ThreePieces
import FLatticePaper.Tiles.CorrectedLQThreesHeadFrame

/-! # Positive offsets after a two following threes

The stems begin at the first even-parent period; the bridge begins at zero.
The heads, opposite displacement and selected subcopy offsets are given in the
same even-tile frame.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppStd2ThreeOffsets

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily LCorrecProps ConnectedAltL SurgicalAlt SurgicalDict
open CorrectedLQOppStd2ThreeRegisters CorrectedLQOppStd2ThreeSelect
open CorrectedLQOppStd CorrectedLQOpp CorrectedLQOppStd2

/-- Positive offsets of the correction pieces and selected subcopies. -/
theorem offsets (m k t i : ℕ) :
    let w := word m k
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    eStemPos w true t = U d k - (t : ℤ) • A d ∧
      TileHalfTurnL.eBridgePos w true = 0 ∧
      eHeadPos w true i = ((1, -1) : Site) + ((i : ℤ) + 1) • B d ∧
      oppStd (w ++ [Digit.three]) true = A d + B d ∧
      q0Off w (oppSub true) = 0 ∧ pSubOff w true = V d k := by
  dsimp only
  let v := List.replicate (m + 1) Digit.three
  let w := word m k
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  change eStemPos w true t = U d k - (t : ℤ) • A d ∧
    TileHalfTurnL.eBridgePos w true = 0 ∧
    eHeadPos w true i = ((1, -1) : Site) + ((i : ℤ) + 1) • B d ∧
    oppStd (w ++ [Digit.three]) true = A d + B d ∧
    q0Off w (oppSub true) = 0 ∧ pSubOff w true = V d k
  have hpre : stripTrailing Digit.three w = v ++ [Digit.two] :=
    JointRot.strip_of_defined _ _ (by decide) v k
  have hcnt : trailingCount Digit.three w = k :=
    CorrectedLQThreesHeadFrame.trailing_count v Digit.two (by decide) k
  have hphase : W1Odd w = false := CorrectedLQOppStd2ThreeRegisters.phase m k
  have hp := JointRot.parents_append_threes (v ++ [Digit.two]) k
  change parentsAt w = _ at hp
  have hvp := BaseTileProps.parents_three (m + 1)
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
  have hstem : eStemPos w true t = U d k - (t : ℤ) • A d := by
    unfold eStemPos
    simp only [evenLInitOff, if_true, q0Off]
    rw [hphase, hpre]
    simp only [altOff, vP1, vP2, vQ1, vQ2]
    rw [hp, parentsAt_append_singleton, hvp]
    apply Prod.ext
    all_goals simp [U, A, d, evenKCoeff, offsetQ0, coeffOff,
      Parents.step, Parents.current, Parents.combine, texV1Odd, texV1Even, texV2]
    all_goals ring_nf
  have hbridge : TileHalfTurnL.eBridgePos w true = 0 := by
    unfold TileHalfTurnL.eBridgePos
    simp only [evenLInitOff, if_true, q0Off]
    rw [hcnt, hphase, hpre]
    simp only [altOff, vP1, vP2, vQ1, vQ2]
    rw [hp, parentsAt_append_singleton, hvp]
    apply Prod.ext
    all_goals simp [evenKCoeff, offsetQ0, coeffOff,
      Parents.step, Parents.current, Parents.combine, texV1Odd, texV1Even, texV2]
    all_goals ring_nf
  have hhead : eHeadPos w true i = ((1, -1) : Site) + ((i : ℤ) + 1) • B d := by
    have hf := CorrectedLQThreesHeadFrame.exit_two (m + 1) k i
    exact hf.2.2.1
  have hopp : oppStd (w ++ [Digit.three]) true = A d + B d := by
    simp [oppStd, p0Off, offsetP0, W1Odd_snoc_three, hphase, hp1, hp2]
  have hselected := CorrectedLQOppStd2BaseFrame.selected_offsets w hphase
  have hq : q0Off w (oppSub true) = 0 := hselected.1
  have hp : pSubOff w true = V d k := by rw [hselected.2.2.1, hper.2.2.2]
  exact ⟨hstem, hbridge, hhead, hopp, hq, hp⟩

end FLatticePaper.Tiles.CorrectedLQOppStd2ThreeOffsets
