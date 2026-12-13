import FLatticePaper.Tiles.LOppAltZeroSigned
import FLatticePaper.Tiles.LOppAltZeroTwoPositivePair
import FLatticePaper.Tiles.CorrectedLQAltAll

/-! # The nonbase signed alternate opposite pair after a two

The zero-run branch with a nonbase predecessor follows from the positive
comparison and the half-turn of the actual alternate pieces.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoSigned

open FLatticePaper.Farey FLatticePaper.Tiles Standard
open JointFamily JointInduction TileStepAssembly TileCompatInputs

/-- The zero-run half turn gives both signs after a final two. -/
theorem signed_after_two (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f ((v ++ [Digit.two]) ++ [Digit.three]).length)
    (hp : PairCompat (aEP D f ((v ++ [Digit.two]) ++ [Digit.three])) 0 2) (plus : Bool) :
    PairCompat (aEP D f ((v ++ [Digit.two]) ++ [Digit.three]))
      (if plus then 0 else 3) (if plus then 2 else 1) := by
  let u := v ++ [Digit.two]
  have hn : ¬ IsBase (u ++ [Digit.three]) := by
    rintro (he | hthree | htwo)
    · simp [u] at he
    · exact (by decide : Digit.two ≠ Digit.three) (hthree Digit.two (by simp [u]))
    · exact (by decide : Digit.three ≠ Digit.two) (htwo Digit.three (by simp [u]))
  have hdef : EvenLDefined u := ⟨v, Digit.two, 0, by decide, by simp [u]⟩
  exact LOppAltZeroSigned.signed_of_positive D hS hA f u hg hn hdef (by simp [u]) hp plus

/-- Both alternate opposite comparisons after a nonbase predecessor and a two. -/
theorem signed_pair (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hB : PaperAltBdry D)
    (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f ((v ++ [Digit.two]) ++ [Digit.three]).length) (plus : Bool) :
    PairCompat (aEP D f ((v ++ [Digit.two]) ++ [Digit.three]))
      (if plus then 0 else 3) (if plus then 2 else 1) :=
  signed_after_two D hS hA f v hg
    (LOppAltZeroTwoPositivePair.positive_pair D hS hA hB hAnc hlS f v hv hg) plus

/-- The zero-run exit-two branch when the predecessor is not a base word. -/
theorem exit_two_nonbase (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hB : PaperAltBdry D)
    (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (u : Word)
    (hg : GoodBelow D f (u ++ [Digit.three]).length)
    (hlast : u.getLast? = some Digit.two) (hv : ¬ IsBase u.dropLast) (plus : Bool) :
    PairCompat (aEP D f (u ++ [Digit.three]))
      (if plus then 0 else 3) (if plus then 2 else 1) := by
  obtain ⟨v, rfl⟩ : ∃ v : Word, u = v ++ [Digit.two] :=
    ⟨u.dropLast, (List.dropLast_append_getLast? _ hlast).symm⟩
  have hv' : ¬ IsBase v := by simpa using hv
  exact signed_pair D hS hA hB hAnc hlS f v hv' hg plus

/-- The base predecessor of an exit-two branch is either a possibly empty
run of twos or a nonempty run of threes. -/
theorem base_predecessor_cases (v : Word) (hv : IsBase v) :
    (∃ j, v = List.replicate j Digit.two) ∨
      ∃ j, v = List.replicate (j + 1) Digit.three :=
  CorrectedTriple.base_cases v hv

/-- Positive comparisons for the two base predecessor families give both
signs of the base exit-two branch. -/
theorem base_signed_of_positive (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice)
    (htwo : ∀ j : ℕ,
      GoodBelow D f ((List.replicate j Digit.two ++ [Digit.two]) ++ [Digit.three]).length →
      PairCompat (aEP D f ((List.replicate j Digit.two ++ [Digit.two]) ++ [Digit.three])) 0 2)
    (hthree : ∀ j : ℕ,
      GoodBelow D f ((List.replicate (j + 1) Digit.three ++ [Digit.two]) ++ [Digit.three]).length →
      PairCompat (aEP D f ((List.replicate (j + 1) Digit.three ++ [Digit.two]) ++ [Digit.three])) 0 2)
    (v : Word) (hv : IsBase v)
    (hg : GoodBelow D f ((v ++ [Digit.two]) ++ [Digit.three]).length) (plus : Bool) :
    PairCompat (aEP D f ((v ++ [Digit.two]) ++ [Digit.three]))
      (if plus then 0 else 3) (if plus then 2 else 1) := by
  refine signed_after_two D hS hA f v hg ?_ plus
  rcases base_predecessor_cases v hv with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact htwo j hg
  · exact hthree j hg

/-- The exit-two branch reduces to the two positive base predecessor
families; the nonbase predecessor is already covered. -/
theorem exit_two_of_base_positive (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hB : PaperAltBdry D)
    (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides) (f : Word → JSlice)
    (htwo : ∀ j : ℕ,
      GoodBelow D f ((List.replicate j Digit.two ++ [Digit.two]) ++ [Digit.three]).length →
      PairCompat (aEP D f ((List.replicate j Digit.two ++ [Digit.two]) ++ [Digit.three])) 0 2)
    (hthree : ∀ j : ℕ,
      GoodBelow D f ((List.replicate (j + 1) Digit.three ++ [Digit.two]) ++ [Digit.three]).length →
      PairCompat (aEP D f ((List.replicate (j + 1) Digit.three ++ [Digit.two]) ++ [Digit.three])) 0 2)
    (u : Word) (hg : GoodBelow D f (u ++ [Digit.three]).length)
    (hlast : u.getLast? = some Digit.two) (plus : Bool) :
    PairCompat (aEP D f (u ++ [Digit.three]))
      (if plus then 0 else 3) (if plus then 2 else 1) := by
  obtain ⟨v, rfl⟩ : ∃ v : Word, u = v ++ [Digit.two] :=
    ⟨u.dropLast, (List.dropLast_append_getLast? _ hlast).symm⟩
  by_cases hv : IsBase v
  · exact base_signed_of_positive D hS hA f htwo hthree v hv hg plus
  · exact signed_pair D hS hA hB hAnc hlS f v hv hg plus

end FLatticePaper.Tiles.LOppAltZeroTwoSigned
