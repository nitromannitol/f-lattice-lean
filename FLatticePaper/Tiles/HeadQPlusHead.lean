import FLatticePaper.Tiles.EvenPlusBase
import FLatticePaper.Tiles.JointRot

/-! # The last plus head of the elongated even L-correction of `2^(m+1)` is `PP4`

For `w = 2^(m+1)` (no trailing three, `k = 0`) the last head of the elongated even L-correction of sign plus is the head piece
`JointRot.eHead` at index `lastIdx w = 1`. Its odometer, offset and affine are those of `EvenPlusBase.PP4` at `m`, the fifth piece
of `evenPieces_base_plus_elong`. The proof unfolds `eHead` with the same simp set as that list lemma. -/

namespace FLatticePaper.Tiles.HeadQPlusHead

open FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.JointGlue
open FLatticePaper.Construction FLatticePaper.Tiles.Standard

theorem eHead_two_plus (S : FLatticePaper.Tiles.SurgicalWeak.WeakData) (pO pE aO aE : Word → PartialOdometer)
    (m : ℕ) :
    JointRot.eHead S pO pE aO aE (List.replicate (m + 1) Digit.two) true 1 = EvenPlusBase.PP4 aO m := by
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
    texV1Even, hW]
  simp only [FLatticePaper.Tiles.SurgicalWeak.regOdo]
  unfold EvenPlusBase.PP4
  congr 1 <;> first | rfl | (ext <;> simp <;> ring)

end FLatticePaper.Tiles.HeadQPlusHead
