import FLatticePaper.Tiles.HeadQPieces
import FLatticePaper.Tiles.EvenBaseK0Unfold

/-! # The plus last head against the adjacent Q copy at `2^(m+1) 3`, from `GoodBelow` alone

The head is `EvenPlusBase.PP4` over the alternate odometers of the family below `2^(m+1)` (`HeadQPlusHead.eHead_two_plus`, with
`offL` and `affL` zero for plus at `2^(m+1) 3`), and the Q copy is `HeadQPieces.hqPiece` over the even odometer of `2^(m+1)`. Both
base conditions come from `GoodBelow D f (m+2)`: `SwapBaseTiles.base_tiles_paper` for the standard odometers and
`ConnectedL.base_alt_cond` for the alternate ones at `2^m`. -/

namespace FLatticePaper.Tiles.HeadQPlusBase

open FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.JointGlue
open FLatticePaper.Tiles.JointInduction

/-- **The plus identity of `HeadQ` at `2^(m+1)`**, with the head and the Q copy read from the family below `2^(m+1)`. -/
theorem headQ_plus_two (D : JointData) (hS : D.S = FLatticePaper.Tiles.WeakStepPaper.paperS)
    (hA : D.altBase = FLatticePaper.Tiles.SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (m : ℕ)
    (hG : GoodBelow D f (m + 2)) :
    ∃ c : ℤ, ∀ x ∈ (EvenPlusBase.PP4 (fun v => (below f (List.replicate (m + 1) Digit.two) v).aOdd) m).placed,
      x ∈ (HeadQPieces.hqPiece (m + 1) (f (List.replicate (m + 1) Digit.two)).tEven true).placed →
        pieceVal (EvenPlusBase.PP4 (fun v => (below f (List.replicate (m + 1) Digit.two) v).aOdd) m) x -
          pieceVal (HeadQPieces.hqPiece (m + 1) (f (List.replicate (m + 1) Digit.two)).tEven true) x = c := by
  have hu : (List.replicate (m + 1) Digit.two).length < m + 2 := by
    simp only [List.length_replicate]
    omega
  have hb : FLatticePaper.Tiles.Standard.IsBase (List.replicate (m + 1) Digit.two) :=
    Or.inr (Or.inr fun d hd => List.eq_of_mem_replicate hd)
  have hPB := FLatticePaper.Tiles.SwapBaseTiles.base_tiles_paper D hS f (m + 2) hG _ hu hb
  have hlt : (List.replicate m Digit.two).length < m + 2 := by
    simp only [List.length_replicate]
    omega
  have hbm : FLatticePaper.Tiles.Standard.IsBase (List.replicate m Digit.two) :=
    Or.inr (Or.inr fun d hd => List.eq_of_mem_replicate hd)
  have hA' : FLatticePaper.Tiles.SurgicalAlt.PaperAltBaseCond (List.replicate m Digit.two)
      (below f (List.replicate (m + 1) Digit.two) (List.replicate m Digit.two)).aOdd
      (below f (List.replicate (m + 1) Digit.two) (List.replicate m Digit.two)).aEven := by
    rw [EvenBaseK0Unfold.below_two]
    exact FLatticePaper.Tiles.ConnectedL.base_alt_cond D hA f _ (hG _ hlt).1 hbm
  obtain ⟨c, hc⟩ := HeadQPieces.headQ_plus_base m
    (fun v => (below f (List.replicate (m + 1) Digit.two) v).aOdd)
    (fun v => (below f (List.replicate (m + 1) Digit.two) v).aEven) _ _ hA' hPB
  exact ⟨c, hc⟩

end FLatticePaper.Tiles.HeadQPlusBase
