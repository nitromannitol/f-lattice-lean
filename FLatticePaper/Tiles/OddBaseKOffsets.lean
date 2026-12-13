import FLatticePaper.Tiles.TripleBaseProof
import FLatticePaper.Tiles.JointRot

/-! # Offsets and coefficients of the odd L-correction at `3^j 2^k`

For the word `w = 3^j 2^k` with `j` threes and `k` twos (`j = 0` allowed), the trailing run of twos is `k`, the stripped word is
`3^j`, and `W1Odd w = false`. Then the initial offset and affine of the odd L-correction at plus are zero, and the coefficient table
`oddKCoeff false true` is independent of `k`. -/

namespace FLatticePaper.Tiles.OddBaseKOffsets

open FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Tiles.JointFamily FLatticePaper.Construction

/-- The trailing count of twos of `3^j 2^k` is `k`. -/
theorem trailingCount_two_append (j k : ℕ) :
    trailingCount Digit.two (List.replicate j Digit.three ++ List.replicate k Digit.two) = k := by
  induction k with
  | zero => simp [TripleBaseProof.tb_trail]
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, JointRot.trailingCount_snoc]
    simp [ih]

/-- The word `3^j 2^k` with its trailing twos stripped is `3^j`. -/
theorem stripTrailing_two_append (j k : ℕ) :
    stripTrailing Digit.two (List.replicate j Digit.three ++ List.replicate k Digit.two) =
      List.replicate j Digit.three := by
  induction k with
  | zero => simp [TripleBaseProof.tb_strip]
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, JointRot.stripTrailing_snoc]
    simp [ih]

/-- `W1Odd (3^j 2^k) = false`. -/
theorem W1Odd_three_two_append (j k : ℕ) :
    W1Odd (List.replicate j Digit.three ++ List.replicate k Digit.two) = false := by
  rw [JointRot.W1Odd_append_replicate _ k Digit.two (by decide)]
  exact TripleBaseProof.tb_W1 j

/-- The initial offset of the odd L-correction of `3^j 2^k` at plus is zero, for every `k`. -/
theorem oddLInitOff_three_two_plus (j k : ℕ) :
    oddLInitOff (List.replicate j Digit.three ++ List.replicate k Digit.two) true = (0, 0) := by
  simp [oddLInitOff, p0Off, FLatticePaper.Tiles.SurgicalDict.offsetP0, W1Odd_three_two_append]
  rfl

/-- The initial affine factor of the odd L-correction of `3^j 2^k` at plus is zero, for every `k`. -/
theorem oddLInitAff_three_two_plus (j k : ℕ) :
    oddLInitAff (List.replicate j Digit.three ++ List.replicate k Digit.two) true = (0, 0) := by
  simp [oddLInitAff, p0Aff, pairAffine, W1Odd_three_two_append]

/-- The coefficient table of the odd L-correction at plus, with `W1Odd` false: the same for every `k`. -/
theorem oddKCoeff_three_two_plus (j k : ℕ) :
    oddKCoeff (W1Odd (List.replicate j Digit.three ++ List.replicate k Digit.two)) true =
      ((0, 0, 0, 1), (0, 0, 0, 1), (0, 1, 0, -1), (0, 0, 1, 0)) := by
  rw [W1Odd_three_two_append]
  rfl

end FLatticePaper.Tiles.OddBaseKOffsets
