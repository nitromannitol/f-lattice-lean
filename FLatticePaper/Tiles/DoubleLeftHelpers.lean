import FLatticePaper.Tiles.DoubleLeftStrings
import FLatticePaper.Tiles.DoubleLeftValues
import FLatticePaper.Tiles.LSidesOddV
import FLatticePaper.Tiles.LSidesOddH
import FLatticePaper.Tiles.WeakStepPaper
import FLatticePaper.Tiles.SpecialCells
import FLatticePaper.Tiles.BaseTwoOdd

/-! # Helpers for `DoubleLeftBaseInput`: base data of `2^k`, parents, words and memberships -/

namespace FLatticePaper.Tiles.DoubleLeftHelpers

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles FLatticePaper.Tiles.SiteStrings
open FLatticePaper.Tiles.Standard FLatticePaper.Tiles.SurgicalWeak FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.DoubleLeftStrings FLatticePaper.Tiles.DoubleLeftValues

theorem mem_nstairN (d : ℤ) (y : ℤ × ℤ) : y ∈ nstairN d ↔ (y.1, y.2 + 1) ∈ nstairF d := by
  unfold nstairN shift
  constructor
  · intro h
    obtain ⟨a, ha, hay⟩ := Finset.mem_image.1 h
    rw [← hay]
    simpa using ha
  · intro h
    exact Finset.mem_image.2 ⟨(y.1, y.2 + 1), h, by simp⟩

theorem mem_nladderN (d : ℤ) (y : ℤ × ℤ) : y ∈ nladderN d ↔ (y.1, y.2 + 1) ∈ nladderF d := by
  unfold nladderN shift
  constructor
  · intro h
    obtain ⟨a, ha, hay⟩ := Finset.mem_image.1 h
    rw [← hay]
    simpa using ha
  · intro h
    exact Finset.mem_image.2 ⟨(y.1, y.2 + 1), h, by simp⟩

/-- The odd base data of `2^k`: `O` is the near stair `nstairN (2k+3)` with the near stair values. -/
theorem odd_data (k : ℕ) (O E : PartialOdometer)
    (h : SurgicalWeak.PaperBaseCond (List.replicate k Digit.two) O E) :
    O.dom = nstairN (2 * (k : ℤ) + 3) ∧
      ∀ x ∈ O.dom, O.val x = paperNearStairValue (2 * (k : ℤ) + 3) (x + ((0 : ℤ), (1 : ℤ))) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨h0, h1, -, -⟩ := h.1 rfl
    simpa using And.intro h0 h1
  · obtain ⟨h0, h1, -, -⟩ := h.2.2 k hk rfl
    exact ⟨h0, h1⟩

/-- The even base data of `2^k` (`k ≥ 1`): `E` is the near ladder `nladderN (2k+2)`. -/
theorem even_data (k : ℕ) (hk : 1 ≤ k) (O E : PartialOdometer)
    (h : SurgicalWeak.PaperBaseCond (List.replicate k Digit.two) O E) :
    E.dom = nladderN (2 * (k : ℤ) + 2) ∧
      ∀ x ∈ E.dom, E.val x = paperNearLadderValue (2 * (k : ℤ) + 2) (x + ((0 : ℤ), (1 : ℤ))) := by
  obtain ⟨-, -, h2, h3⟩ := h.2.2 k hk rfl
  exact ⟨h2, h3⟩

theorem texV2_even (m : ℕ) :
    texV2 (parentsAt (List.replicate (m + 1) Digit.two)).even = ((0 : ℤ), (2 : ℤ)) := by
  rw [FLatticePaper.Tiles.SpecialCells.parents_twos]
  simp [texV2]

theorem texV2_odd (m : ℕ) :
    texV2 (parentsAt (List.replicate (m + 1) Digit.two)).odd = (-1, 2 * (m : ℤ) + 3) := by
  rw [FLatticePaper.Tiles.SpecialCells.parents_twos]
  simp [texV2]
  ring

theorem aQ2_eq (m : ℕ) : aQ2 (List.replicate (m + 1) Digit.two) = ((1 : ℤ), (-1 : ℤ)) := by
  unfold aQ2 offsetA
  rw [FLatticePaper.Tiles.SpecialCells.parents_twos]

theorem aP2_eq (m : ℕ) : aP2 (List.replicate (m + 1) Digit.two) = ((m : ℤ) + 1, -((m : ℤ) + 2)) := by
  unfold aP2 offsetA
  rw [FLatticePaper.Tiles.SpecialCells.parents_twos]
  simp
  ring

/-- Moving a letter of a run past the run. -/
theorem rep_comm (m : ℕ) (a : Letter) (X : List Letter) :
    List.replicate m a ++ a :: X = a :: (List.replicate m a ++ X) := by
  induction m with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

/-- The reversed vertical word of `2^k` (odd child): `q^(k+1) p`. -/
theorem odd_rev (k : ℕ) :
    (vWordOf (List.replicate k Digit.two) false).reverse = List.replicate (k + 1) Letter.q ++ [Letter.p] := by
  rw [FLatticePaper.Tiles.BaseTwoOdd.wv_two]
  simp [FLatticePaper.Tiles.BaseTwoOdd.W2, List.reverse_cons, List.reverse_replicate]

/-- The reversed vertical word of `2^(m+1)` (even child): `q^(m+2) p q^(m+1) p`. -/
theorem even_rev (m : ℕ) :
    (vWordOf (List.replicate (m + 1) Digit.two) true).reverse =
      List.replicate (m + 1 + 1) Letter.q ++ [Letter.p] ++ Letter.q :: (List.replicate m Letter.q ++ [Letter.p]) := by
  have h1 : vWordOf (List.replicate (m + 1) Digit.two) true =
      (quadAt [] (List.replicate (m + 1) Digit.three)).childP.map swapLetter := by
    unfold vWordOf
    simp [FLatticePaper.Tiles.AltRotStep.swapW_replicate_two]
  rw [h1, (FLatticePaper.Tiles.RegisterLink.quad_threes (m + 1)).1]
  simp [List.map_append, List.map_replicate, swapLetter, List.reverse_append, List.reverse_replicate,
    List.replicate_succ]
  have h2 : List.replicate m Letter.q ++ [Letter.q, Letter.p] =
      Letter.q :: (List.replicate m Letter.q ++ [Letter.p]) := rep_comm m Letter.q [Letter.p]
  rw [h2, rep_comm, rep_comm]

end FLatticePaper.Tiles.DoubleLeftHelpers
