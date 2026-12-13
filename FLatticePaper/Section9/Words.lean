import FLatticePaper.Section9.StandardExtension
import FLatticePaper.Tiles.GlueWords

/-! # Word and child bookkeeping for Section 9

Every reduced interior fraction is a child of some word; the digit interchange `swapW` exchanges the two children up to
rotation, keeps the length and the number of ones (hence the first orientation); and every word is a word without a
final three followed by a run of threes. -/

namespace FLatticePaper.Section9

open Farey Tiles Tiles.Standard Tiles.StandardClause

/-- Every reduced interior fraction is the odd or the even child of some word. -/
theorem exists_child_word {fraction : Fraction} (hint : fraction.Interior) (hred : fraction.Reduced) :
    ∃ w : Word, fraction = fracOdd w ∨ fraction = fracEven w := by
  obtain ⟨⟨w, p⟩, hb, -⟩ := existsUnique_birth fraction hint hred
  refine ⟨w, ?_⟩
  cases p with
  | odd => exact Or.inl hb.symm
  | even => exact Or.inr hb.symm

/-- The odd child of the swapped word is the rotation of the even child. -/
theorem fracOdd_swapW (w : Word) : fracOdd (swapW w) = (fracEven w).rotate := by
  unfold fracOdd fracEven
  rw [parentsAt_swapW]
  exact ((parentsAt_valid w).rotate_current_even).symm

/-- The even child of the swapped word is the rotation of the odd child. -/
theorem fracEven_swapW (w : Word) : fracEven (swapW w) = (fracOdd w).rotate := by
  unfold fracOdd fracEven
  rw [parentsAt_swapW]
  exact ((parentsAt_valid w).rotate_current_odd).symm

/-- The digit interchange keeps the length of a word. -/
theorem length_swapW (w : Word) : (swapW w).length = w.length :=
  List.length_map ..

/-- The digit interchange keeps the number of ones of a word. -/
theorem count_one_swapW (w : Word) : (swapW w).count Digit.one = w.count Digit.one :=
  GlueWords.count_one_swapW w

/-- Every word is a word without a final three followed by a run of threes. -/
theorem exists_threeRun_suffix (w : Word) :
    ∃ (w0 : Word) (N : ℕ), w = w0 ++ List.replicate N Digit.three ∧ w0.getLast? ≠ some Digit.three := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[], 0, rfl, by simp⟩
  | append_singleton v d ih =>
    by_cases hd : d = Digit.three
    · obtain ⟨w0, N, hv, hw0⟩ := ih
      refine ⟨w0, N + 1, ?_, hw0⟩
      rw [hv, hd, List.replicate_succ', List.append_assoc]
    · exact ⟨v ++ [d], 0, by simp, by simpa using hd⟩

end FLatticePaper.Section9
