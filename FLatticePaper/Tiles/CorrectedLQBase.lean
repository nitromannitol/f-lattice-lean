import FLatticePaper.Tiles.CorrectedLQFam
import FLatticePaper.Tiles.HeadQPlusBase
import FLatticePaper.Tiles.HeadQMinusBase
import FLatticePaper.Tiles.HeadQPlusHead
import FLatticePaper.Tiles.HeadQMinusHead

/-! # The last head against the adjacent Q copy at `2^j 3`

`CorrectedLQFam.HeadQBaseInput` for every joint data with the paper weak data and alternate base. At `u = 2^(m+1)` the last head
of the elongated even L-correction has index `1`; placed with the entry of `aEP` of `u 3`, it is the head `PP4` of the even base
for both signs (`HeadQPlusHead.eHead_two_plus`, `HeadQMinusHead.eHead_two_minus`, with the entry offsets at `2^(m+1) 3`), and its
difference with the adjacent Q copy is constant (`HeadQPlusBase.headQ_plus_two`, `HeadQMinusBase.headQ_minus_two`). -/

namespace FLatticePaper.Tiles.CorrectedLQBase

open FLatticePaper.Farey FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.CorrectedLQ (offL affL)
open FLatticePaper.Tiles.CorrectedLQFam (lastIdx famHead headPl HeadQ HeadQBaseInput)

theorem lastIdx_two (m : ℕ) : lastIdx (List.replicate (m + 1) Digit.two) = 1 := by
  have hk : trailingCount Digit.three (List.replicate (m + 1) Digit.two) = 0 := by simp [trailingCount]
  simp only [lastIdx, hk]

theorem piece_eq (p q : Piece) (h1 : p.odo = q.odo) (h2 : p.off = q.off) (h3 : p.aff = q.aff) (h4 : p.exc = q.exc) :
    p = q := by
  cases p; cases q; simp_all

/-- A piece moved by zero. -/
theorem mv_zero (p : Piece) : { p with off := p.off + 0, aff := p.aff + 0 } = p := by
  cases p; simp

/-- **The placed last head at `2^(m+1)`** is the head `PP4` of the even base, for both signs. -/
theorem headPl_two (D : JointData) (f : Word → JSlice) (m : ℕ) (plus : Bool) :
    headPl D f (List.replicate (m + 1) Digit.two) plus =
      EvenPlusBase.PP4 (fun v => (below f (List.replicate (m + 1) Digit.two) v).aOdd) m := by
  have hf : famHead D f (List.replicate (m + 1) Digit.two) plus =
      JointRot.eHead D.S (fun v => (below f (List.replicate (m + 1) Digit.two) v).tOdd)
        (fun v => (below f (List.replicate (m + 1) Digit.two) v).tEven)
        (fun v => (below f (List.replicate (m + 1) Digit.two) v).aOdd)
        (fun v => (below f (List.replicate (m + 1) Digit.two) v).aEven) (List.replicate (m + 1) Digit.two) plus 1 := by
    show JointRot.eHead _ _ _ _ _ _ plus (lastIdx _) = _
    rw [lastIdx_two]
  have hW : W1Odd (List.replicate (m + 1) Digit.two ++ [Digit.three]) = false := HeadQPieces.hqW1Odd (m + 1)
  unfold headPl
  rw [hf]
  cases plus
  · have h1 : offL (List.replicate (m + 1) Digit.two ++ [Digit.three]) false = (-3, 4 * ((m + 1 : ℕ) : ℤ) + 1) :=
      HeadQMinusBase.offL_minus_two (m + 1)
    have h2 : affL (List.replicate (m + 1) Digit.two ++ [Digit.three]) false =
        (2 * ((m + 1 : ℕ) : ℤ), -(2 * ((m + 1 : ℕ) : ℤ) + 2)) :=
      HeadQMinusBase.affL_minus_two (m + 1)
    rw [HeadQMinusHead.eHead_two_minus, h1, h2]
    refine piece_eq _ _ rfl ?_ ?_ rfl
    · ext <;> simp [EvenPlusBase.PP4]; ring
    · ext <;> simp [EvenPlusBase.PP4] <;> ring
  · have h1 : offL (List.replicate (m + 1) Digit.two ++ [Digit.three]) true = 0 := by
      simp [offL, hW, altOff, SurgicalAlt.altQ0Coeff, SurgicalAlt.coeffOff]
    have h2 : affL (List.replicate (m + 1) Digit.two ++ [Digit.three]) true = 0 := by
      simp [affL, hW, altAff, SurgicalAlt.altQ0Coeff, SurgicalAlt.coeffAffine]
    rw [HeadQPlusHead.eHead_two_plus, h1, h2]
    exact mv_zero _

/-- **`HeadQBaseInput`** for every joint data with the paper weak data and alternate base. -/
theorem headQBaseInput (D : JointData) : HeadQBaseInput D := by
  intro hS hA _ f j hj hG plus
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  unfold HeadQ
  rw [headPl_two]
  cases plus
  · exact HeadQMinusBase.headQ_minus_two D hS hA f m hG
  · exact HeadQPlusBase.headQ_plus_two D hS hA f m hG

end FLatticePaper.Tiles.CorrectedLQBase
