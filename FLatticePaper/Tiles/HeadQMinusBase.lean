import FLatticePaper.Tiles.HeadQPieces
import FLatticePaper.Tiles.EvenBaseK0Unfold
import FLatticePaper.Tiles.HeadQMinusHead

/-! # The minus last head against the adjacent Q copy at `2^(m+1) 3`, from `GoodBelow` alone

The minus head of `HeadQ` is the piece `headPl` of `CorrectedLQFam`: the minus last head `eHead` of `HeadQMinusHead.eHead_two_minus`
(offset `(2, -2m)`, affine `(-m, m+1)` at `2^(m+1)`), translated by the minus entry correction `offL` and affine `affL` at
`2^(m+1) 3`. With `j = m+1`, these corrections are `(-3, 4j+1)` and `(2j, -(2j+2))`, so the head is `EvenPlusBase.PP4 aOdd m`
(offset `(-1, 2j+3)`, affine `(j+1, -(j+2))`). The Q copy is `HeadQPieces.hqPiece (m+1) E false`, and `HeadQRegion.headQ_minus`
gives the constant `-(2j+1)` on their overlap. -/

namespace FLatticePaper.Tiles.HeadQMinusBase

open FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.JointGlue
open FLatticePaper.Tiles.JointInduction FLatticePaper.Construction FLatticePaper.Tiles.Standard

/-- The minus entry offset `offL` at `2^(m+1) 3`: with `j` twos, `(-3, 4j+1)`. -/
theorem offL_minus_two (j : ℕ) :
    altOff (HeadQPieces.hqWord j) (FLatticePaper.Tiles.SurgicalAlt.altQ0Coeff (W1Odd (HeadQPieces.hqWord j)) .dsQ1Minus) +
      (FLatticePaper.Tiles.SurgicalDict.altShifts (W1Odd (HeadQPieces.hqWord j)) (vP2 (HeadQPieces.hqWord j))
        (vQ1 (HeadQPieces.hqWord j))).2 = (-3, 4 * (j : ℤ) + 1) := by
  ext <;> simp [HeadQPieces.hqW1Odd, altOff, FLatticePaper.Tiles.SurgicalAlt.altQ0Coeff,
    FLatticePaper.Tiles.SurgicalAlt.coeffOff, FLatticePaper.Tiles.SurgicalDict.altShifts, vP1, vP2, vQ1, vQ2,
    HeadQPieces.hqParents, texV1Odd, texV2, texV1Even] <;> ring

/-- The minus affine factor `affL` at `2^(m+1) 3`: with `j` twos, `(2j, -(2j+2))`. -/
theorem affL_minus_two (j : ℕ) :
    altAff (HeadQPieces.hqWord j) (FLatticePaper.Tiles.SurgicalAlt.altQ0Coeff (W1Odd (HeadQPieces.hqWord j)) .dsQ1Minus) +
      aP2 (HeadQPieces.hqWord j) = (2 * (j : ℤ), -(2 * (j : ℤ) + 2)) := by
  ext <;> simp [HeadQPieces.hqW1Odd, altAff, FLatticePaper.Tiles.SurgicalAlt.altQ0Coeff,
    FLatticePaper.Tiles.SurgicalAlt.coeffAffine, aP2, offsetA, HeadQPieces.hqParents] <;> ring

/-- **The minus identity of `HeadQ` at `2^(m+1) 3`**: the minus head `PP4 aOdd m` and the adjacent Q copy differ by the constant
`-(2(m+1)+1)` on their overlap. -/
theorem headQ_minus_base (m : ℕ) (aOdd aEven : Word → PartialOdometer) (O E : PartialOdometer)
    (hA : FLatticePaper.Tiles.SurgicalAlt.PaperAltBaseCond (List.replicate m Digit.two)
      (aOdd (List.replicate m Digit.two)) (aEven (List.replicate m Digit.two)))
    (hS : FLatticePaper.Tiles.SurgicalWeak.PaperBaseCond (List.replicate (m + 1) Digit.two) O E) :
    ∃ c : ℤ, ∀ x ∈ (EvenPlusBase.PP4 aOdd m).placed, x ∈ (HeadQPieces.hqPiece (m + 1) E false).placed →
      pieceVal (EvenPlusBase.PP4 aOdd m) x - pieceVal (HeadQPieces.hqPiece (m + 1) E false) x = c := by
  refine ⟨-(2 * (m : ℤ) + 3), fun x hH hQ => ?_⟩
  have hHp := (EvenPlusBase.PP4_placed aOdd aEven m hA x).mp hH
  have e1 : x - HeadQPieces.hqOffQ false (HeadQPieces.hqWord (m + 1)) + ((0 : ℤ), (1 : ℤ)) =
      (x.1 - 2 * ((m : ℤ) + 1) - 1, x.2 - 4 * ((m : ℤ) + 1)) := by
    rw [HeadQPieces.hqOffQ_minus]
    ext <;> first | (simp; done) | (simp; ring)
  have hQ' : (x.1 - 2 * ((m : ℤ) + 1) - 1, x.2 - 4 * ((m : ℤ) + 1)) ∈ nladderF (2 * ((m : ℤ) + 1) + 2) := by
    have h := (HeadQPieces.hq_placed m O E hS false x).mp hQ
    rw [e1] at h
    push_cast at h
    exact h
  have hH' : (x.1 + 1, x.2 - 2 * ((m : ℤ) + 1) - 2) ∈ paperNearStairAltTile (2 * ((m : ℤ) + 1) + 1) := by
    have e2 : x.2 - 2 * ((m : ℤ) + 1) - 2 = x.2 - 2 * (m : ℤ) - 4 := by ring
    have e3 : 2 * ((m : ℤ) + 1) + 1 = 2 * (m : ℤ) + 3 := by ring
    rw [e2, e3]
    exact hHp
  have k := HeadQRegion.headQ_minus ((m : ℤ) + 1) x.1 x.2 hH' hQ'
  have e2 : x.2 - 2 * ((m : ℤ) + 1) - 2 = x.2 - 2 * (m : ℤ) - 4 := by ring
  have e3 : 2 * ((m : ℤ) + 1) + 1 = 2 * (m : ℤ) + 3 := by ring
  rw [e2, e3] at k
  have hv := HeadQPieces.hq_val m O E hS false x hQ
  rw [e1, HeadQPieces.hqAffQ_minus] at hv
  push_cast at hv
  rw [EvenPlusBase.PP4_val aOdd aEven m hA x hH, hv]
  linear_combination k

/-- **The minus identity of `HeadQ` at `2^(m+1) 3`, from `GoodBelow` alone.** -/
theorem headQ_minus_two (D : JointData) (hS : D.S = FLatticePaper.Tiles.WeakStepPaper.paperS)
    (hA : D.altBase = FLatticePaper.Tiles.SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (m : ℕ)
    (hG : GoodBelow D f (m + 2)) :
    ∃ c : ℤ, ∀ x ∈ (EvenPlusBase.PP4 (fun v => (below f (List.replicate (m + 1) Digit.two) v).aOdd) m).placed,
      x ∈ (HeadQPieces.hqPiece (m + 1) (f (List.replicate (m + 1) Digit.two)).tEven false).placed →
        pieceVal (EvenPlusBase.PP4 (fun v => (below f (List.replicate (m + 1) Digit.two) v).aOdd) m) x -
          pieceVal (HeadQPieces.hqPiece (m + 1) (f (List.replicate (m + 1) Digit.two)).tEven false) x = c := by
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
  obtain ⟨c, hc⟩ := headQ_minus_base m
    (fun v => (below f (List.replicate (m + 1) Digit.two) v).aOdd)
    (fun v => (below f (List.replicate (m + 1) Digit.two) v).aEven) _ _ hA' hPB
  exact ⟨c, hc⟩

end FLatticePaper.Tiles.HeadQMinusBase
