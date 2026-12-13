import FLatticePaper.Tiles.LStepBaseMinus
import FLatticePaper.Tiles.EvenBaseK0Unfold
import FLatticePaper.Tiles.CorrectedAdjacentPCompat
import FLatticePaper.Tiles.LStepSepEven

/-! # The even L-corrections at `2^(t+1) 3^k`, both signs: `BasePrefixAgreeInput`

The pieces of the even L-correction of either sign and length agree at `2^(t+1) 3^k` for every `k` (`evenBasePrefix`): at
`k = 0` by `EvenBaseK0Unfold.evenPs_two_plus_short`, `EvenBaseK0Unfold.evenPs_two_plus_elong` (`+`) and
`LStepBaseMinus.evenPs_two_minus` (`-`), and from `k` to `k + 1` by `LStepDouble.prefix_agree`, given the separations of the
new pieces (`LStepDouble.BaseStepSepInput`, proved in `LStepSepEven.baseStepSep`). The short corrections after at least
one `3` are `CorrectedAdjacentPCompat.BasePrefixAgreeInput` (`basePrefixAgree`, and `basePrefixAgree_paper` with the
separations discharged). -/

namespace FLatticePaper.Tiles.LStepBasePrefix

open FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.JointGlue (PiecesAgree)
open FLatticePaper.Tiles.JointInduction (GoodBelow)

/-- **The even L-corrections at `2^(t+1) 3^k` agree**, for either sign and length and every `k`. -/
theorem evenBasePrefix (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hsep : LStepDouble.BaseStepSepInput D) (plus elong : Bool)
    (f : Word → JSlice) (t k : ℕ)
    (hg : GoodBelow D f (List.replicate (t + 1) Digit.two ++ List.replicate k Digit.three).length) :
    ∃ κ : ℕ → ℤ, PiecesAgree
      (LStepAssembly.evenPs D f (List.replicate (t + 1) Digit.two ++ List.replicate k Digit.three) plus elong) κ := by
  cases plus
  · exact LStepBaseMinus.minus_prefix_agree D hS hA hsep elong f t k hg
  · cases elong
    · exact LStepDouble.prefix_agree D hS hA hsep true false
        (fun f t hG => EvenBaseK0Unfold.evenPs_two_plus_short D hS hA f t hG) f t k hg
    · exact LStepDouble.prefix_agree D hS hA hsep true true
        (fun f t hG => EvenBaseK0Unfold.evenPs_two_plus_elong D hS hA f t hG) f t k hg

/-- **`BasePrefixAgreeInput` for the text data**, given the separations of the new pieces. -/
theorem basePrefixAgree (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hsep : LStepDouble.BaseStepSepInput D) :
    CorrectedAdjacentPCompat.BasePrefixAgreeInput D :=
  fun f t k hg plus => evenBasePrefix D hS hA hsep plus false f t (k + 1) hg

/-- **The even L-corrections at `2^(t+1) 3^k` agree for the text data**, for either sign and length and every `k`. -/
theorem evenBasePrefix_paper (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (plus elong : Bool) (f : Word → JSlice) (t k : ℕ)
    (hg : GoodBelow D f (List.replicate (t + 1) Digit.two ++ List.replicate k Digit.three).length) :
    ∃ κ : ℕ → ℤ, PiecesAgree
      (LStepAssembly.evenPs D f (List.replicate (t + 1) Digit.two ++ List.replicate k Digit.three) plus elong) κ :=
  evenBasePrefix D hS hA (LStepSepEven.baseStepSep D) plus elong f t k hg

/-- **`BasePrefixAgreeInput` for the text data.** -/
theorem basePrefixAgree_paper (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) : CorrectedAdjacentPCompat.BasePrefixAgreeInput D :=
  basePrefixAgree D hS hA (LStepSepEven.baseStepSep D)

end FLatticePaper.Tiles.LStepBasePrefix
