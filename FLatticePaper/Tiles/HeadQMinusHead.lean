import FLatticePaper.Tiles.EvenPlusBase
import FLatticePaper.Tiles.JointRot

/-! # The last minus head of the elongated even L-correction of `2^(m+1)`

For `w = 2^(m+1)` (no trailing three, `k = 0`) the last head of the elongated even L-correction of sign minus is `JointRot.eHead`
at index `lastIdx w = 1`. Writing `j = m+1` for the number of twos, its offset is `(2, 2-2j)` and its affine factor is `(1-j, j)`,
with odometer the alternate odometer of `2^m` (the same as for plus). These are the minus H1 values; they were checked against the
definitions of `evenKCoeff`, `evenLInitOff/Aff`, `altOff/altAff` for `m = 0, …, 6` before the Lean proof. The plus head of the same
word is `EvenPlusBase.PP4` (offset `(-1, 2m+5)`, affine `(m+2, -(m+3))`). -/

namespace FLatticePaper.Tiles.HeadQMinusHead

open FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.JointGlue
open FLatticePaper.Construction FLatticePaper.Tiles.Standard

theorem eHead_two_minus (S : FLatticePaper.Tiles.SurgicalWeak.WeakData) (pO pE aO aE : Word → PartialOdometer)
    (m : ℕ) :
    JointRot.eHead S pO pE aO aE (List.replicate (m + 1) Digit.two) false 1 =
      { odo := aO (List.replicate m Digit.two), off := (2, -2 * (m : ℤ)), aff := (-(m : ℤ), (m : ℤ) + 1) } := by
  have hstrip : stripTrailing Digit.three (List.replicate (m + 1) Digit.two) = List.replicate (m + 1) Digit.two := by
    simp [stripTrailing, trailingCount]
  have hk : trailingCount Digit.three (List.replicate (m + 1) Digit.two) = 0 := by
    simp [trailingCount]
  have hW : W1Odd (List.replicate (m + 1) Digit.two) = false := by
    simp [W1Odd, phase, List.count_replicate]
  have hr1 : (FLatticePaper.Tiles.SurgicalWeak.regsAt (List.replicate (m + 1) Digit.two)).1 =
      some (List.replicate m Digit.two) := by
    have := FLatticePaper.Tiles.SwapVacuousV27.regsAt_rep_two_fst [] m
    simpa using this
  have hlast : decide ((List.replicate (m + 1) Digit.two).getLast? = some Digit.two) = true := by
    rw [List.replicate_succ']
    simp
  unfold JointRot.eHead
  simp only [hstrip, hk, hW, hr1, hlast, JointRot.eK]
  simp [evenKCoeff, altOff, altAff, evenLInitOff, evenLInitAff, q0Off, q0Aff,
    FLatticePaper.Tiles.SurgicalDict.offsetQ0, pairAffine, offsetA,
    vP1, vP2, vQ1, vQ2, FLatticePaper.Tiles.BaseTileProps.parents_two,
    FLatticePaper.Tiles.SurgicalAlt.coeffOff, FLatticePaper.Tiles.SurgicalAlt.coeffAffine, texV1Odd, texV2,
    texV1Even, hW, aP2]
  simp only [FLatticePaper.Tiles.SurgicalWeak.regOdo]
  constructorm* _ ∧ _ <;> first | trivial | rfl | ring

end FLatticePaper.Tiles.HeadQMinusHead
