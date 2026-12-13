import FLatticePaper.Section9.Words
import FLatticePaper.Tiles.BottomEdges
import FLatticePaper.Plane.Induction.OddStep

/-! # Reduction of the odometer theorem to the even children of non-base words

By the quarter turn (`Induction.odometersTheorem_of_even`) the odometer theorem follows from its even fractions. Every
reduced interior even fraction is the even child of a word. The even children of the base words `[]`, `3^k`, `2^k` are
`1/(2k+3)` and `R(1/(2k+2))`, the base fractions of Section 6, where the theorem holds
(`odometersTheoremAt_base`). So it suffices to prove `OdometersTheoremAt (fracEven w)` at every non-base word. -/

namespace FLatticePaper.Section9

open Farey Tiles Tiles.Standard Tiles.StandardClause

/-- The odd child of a word is an odd fraction. -/
theorem fracOdd_odd (w : Word) : (fracOdd w).Odd :=
  (parentsAt_valid w).current_odd_parity

/-- Every reduced interior even fraction is the even child of a word. -/
theorem exists_even_child_word {fraction : Fraction} (hint : fraction.Interior) (hred : fraction.Reduced)
    (heven : fraction.Even) : ∃ w : Word, fraction = fracEven w := by
  obtain ⟨w, h | h⟩ := exists_child_word hint hred
  · have hodd := fracOdd_odd w
    rw [← h] at hodd
    unfold Fraction.Odd at hodd
    unfold Fraction.Even at heven
    omega
  · exact ⟨w, h⟩

/-- The even child of a base word is a base fraction `1/d` or `R(1/d)` with `d ≥ 3`. -/
theorem fracEven_of_isBase {w : Word} (hw : IsBase w) :
    ∃ d : ℤ, 3 ≤ d ∧ (fracEven w = ⟨1, d⟩ ∨ fracEven w = Fraction.rotate ⟨1, d⟩) := by
  rcases hw with rfl | h3 | h2
  · refine ⟨3, le_rfl, Or.inl ?_⟩
    have h := parentsAt_replicate_three 0
    simp only [List.replicate_zero] at h
    simp [fracEven, h, Parents.current, Parents.combine]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, w = List.replicate n Digit.three :=
      ⟨w.length, List.eq_replicate_iff.2 ⟨rfl, h3⟩⟩
    refine ⟨2 * (n : ℤ) + 3, by omega, Or.inl ?_⟩
    rw [fracEven, parentsAt_replicate_three]
    simp only [Parents.current, Parents.combine]
    congr 1
    ring
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, w = List.replicate n Digit.two :=
      ⟨w.length, List.eq_replicate_iff.2 ⟨rfl, h2⟩⟩
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · refine ⟨3, le_rfl, Or.inl ?_⟩
      rw [fracEven, parentsAt_replicate_two]
      simp [Parents.current, Parents.combine]
    · refine ⟨2 * (n : ℤ) + 2, by omega, Or.inr ?_⟩
      have hodd : ((1 : ℤ) + (2 * (n : ℤ) + 2)) % 2 = 1 := by omega
      rw [Fraction.rotate, if_pos hodd, fracEven, parentsAt_replicate_two]
      simp only [Parents.current, Parents.combine]
      congr 1
      ring

/-- The odometer theorem at the even child of a base word. -/
theorem odometersTheoremAt_fracEven_of_isBase {w : Word} (hw : IsBase w) : OdometersTheoremAt (fracEven w) := by
  obtain ⟨d, hd, h | h⟩ := fracEven_of_isBase hw <;> rw [h]
  · exact (odometersTheoremAt_base hd).1
  · exact (odometersTheoremAt_base hd).2

/-- **Reduction.** The odometer theorem follows from its instances at the even children of non-base words. -/
theorem odometersTheorem_of_nonbase_even (h : ∀ w : Word, ¬ IsBase w → OdometersTheoremAt (fracEven w)) :
    OdometersTheorem := by
  apply Induction.odometersTheorem_of_even
  intro fraction hint hred heven
  obtain ⟨w, rfl⟩ := exists_even_child_word hint hred heven
  by_cases hw : IsBase w
  · exact odometersTheoremAt_fracEven_of_isBase hw
  · exact h w hw

end FLatticePaper.Section9
