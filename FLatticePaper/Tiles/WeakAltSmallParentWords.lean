import FLatticePaper.Tiles.SiteStrings

/-! Horizontal words along the denominator-two parent families. -/

namespace FLatticePaper.Tiles.WeakAltSmallParentWords

open FLatticePaper.Farey FLatticePaper.Tiles SiteStrings

/-- The fixed three-letter block in both phase recurrences. -/
def block : BinaryWord := [Letter.q, Letter.q, Letter.p]

/-- Even-first child words append one `qqp` block at each `three` step. -/
theorem even_quad (r : ℕ) :
    (quadAt [] (Digit.two :: List.replicate r Digit.three)).parentP = block ∧
    (quadAt [] (Digit.two :: List.replicate r Digit.three)).childQ =
      [Letter.q, Letter.q, Letter.q, Letter.p] ++ (List.replicate r block).flatten := by
  induction r with
  | zero => simp [quadAt, initialQuad, WordQuad.step, childWords, block]
  | succ r ih =>
    have hw : Digit.two :: List.replicate (r + 1) Digit.three =
        (Digit.two :: List.replicate r Digit.three) ++ [Digit.three] := by
      simp [List.replicate_succ']
    have hc : ((Digit.two :: List.replicate r Digit.three) ++ [Digit.three]).count Digit.one = 0 := by
      simp [List.count_replicate]
    rw [hw, quadAt_append_singleton]
    simp only [WordQuad.step, List.nil_append, childWords, hc, Nat.zero_mod, if_true, ih.1, ih.2]
    refine ⟨trivial, ?_⟩
    simp [List.replicate_succ', List.flatten_append]

/-- Odd-first child words prepend one `qqp` block at each `three` step. -/
theorem odd_quad (r : ℕ) :
    (quadAt [] (Digit.one :: List.replicate r Digit.three)).parentP = block ∧
    (quadAt [] (Digit.one :: List.replicate r Digit.three)).childQ =
      (List.replicate (r + 1) block).flatten ++ [Letter.q, Letter.p] := by
  induction r with
  | zero => simp [quadAt, initialQuad, WordQuad.step, childWords, block]
  | succ r ih =>
    have hw : Digit.one :: List.replicate (r + 1) Digit.three =
        (Digit.one :: List.replicate r Digit.three) ++ [Digit.three] := by
      simp [List.replicate_succ']
    have hc : ((Digit.one :: List.replicate r Digit.three) ++ [Digit.three]).count Digit.one = 1 := by
      simp [List.count_replicate]
    rw [hw, quadAt_append_singleton]
    simp only [WordQuad.step, List.nil_append, childWords, hc, Nat.reduceMod, reduceCtorEq, if_false, ih.1, ih.2]
    refine ⟨trivial, ?_⟩
    simp [List.replicate_succ, List.flatten_cons, List.append_assoc]

/-- Horizontal word of the even register's source in the even-first family. -/
theorem even_word (r : ℕ) :
    hWordOf (Digit.two :: List.replicate r Digit.three) true =
      [Letter.q, Letter.q, Letter.q, Letter.p] ++ (List.replicate r block).flatten :=
  (even_quad r).2

/-- Horizontal word of the even register's source in the odd-first family. -/
theorem odd_word (r : ℕ) :
    hWordOf (Digit.one :: List.replicate r Digit.three) true =
      (List.replicate (r + 1) block).flatten ++ [Letter.q, Letter.p] :=
  (odd_quad r).2

end FLatticePaper.Tiles.WeakAltSmallParentWords
