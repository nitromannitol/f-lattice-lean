import FLatticePaper.Tiles.LOppPureTwoSigned
import FLatticePaper.Tiles.CorrectedLQOddAll

/-! # Reduction of pure-two opposite comparisons by the run length

A non-base child whose stripped prefix consists only of twos has a nonempty
pure-two prefix. Splitting its run of threes reduces the family comparison to
the zero-run case and the positive-run case. -/

namespace FLatticePaper.Tiles.LOppPureTwoFamReduction

open FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Tiles.Standard
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.JointInduction
open FLatticePaper.Tiles.TileStepAssembly (tOP)
open FLatticePaper.Tiles.CorrectedLQOppStd (lIdx oIdx)
open FLatticePaper.Tiles.LOppPureTwoGeometry (word)

/-- A non-base child cannot have an empty prefix after removing trailing threes. -/
theorem strip_ne_nil (u : Word) (hn : ¬ IsBase (u ++ [Digit.three])) :
    stripTrailing Digit.three u ≠ [] := by
  intro hs
  have hu := JointRot.strip_append_replicate Digit.three u
  rw [hs, List.nil_append] at hu
  apply hn
  right
  left
  intro d hd
  rw [← hu] at hd
  simp only [List.mem_append, List.mem_singleton] at hd
  rcases hd with h | rfl
  · exact List.eq_of_mem_replicate h
  · rfl

/-- A nonempty stripped prefix consisting of twos determines a pure-two word
followed by its complete run of threes. -/
theorem word_of_stripped_twos (u : Word) (hn : ¬ IsBase (u ++ [Digit.three]))
    (hall : ∀ d ∈ stripTrailing Digit.three u, d = Digit.two) :
    ∃ m r : ℕ, u = word m r := by
  have hne := strip_ne_nil u hn
  have hlen : 0 < (stripTrailing Digit.three u).length := List.length_pos_iff.mpr hne
  let m := (stripTrailing Digit.three u).length - 1
  have hm : (stripTrailing Digit.three u).length = m + 1 := by dsimp [m]; omega
  have hrep : stripTrailing Digit.three u =
      List.replicate (stripTrailing Digit.three u).length Digit.two :=
    List.eq_replicate_iff.mpr ⟨rfl, hall⟩
  have hu := JointRot.strip_append_replicate Digit.three u
  rw [hrep, hm] at hu
  refine ⟨m, trailingCount Digit.three u, ?_⟩
  simpa only [word, LBaseHeads.twos] using hu.symm

/-- The positive-run comparison and the zero-run comparison together imply the
pure-two opposite-family input. -/
theorem opp_fam_of_zero_case (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hB : PaperAltBdry D)
    (hzero : ∀ (f : Word → JSlice) (m : ℕ), GoodBelow D f (word m 0 ++ [Digit.three]).length →
      ∀ plus : Bool, TileCompatInputs.PairCompat (tOP D f (word m 0 ++ [Digit.three]))
        (lIdx (word m 0 ++ [Digit.three]) plus) (oIdx (word m 0 ++ [Digit.three]) plus)) :
    CorrectedLQOddAll.OppFamInput D := by
  intro f u hg hn hall plus
  obtain ⟨m, r, hu⟩ := word_of_stripped_twos u hn hall
  subst u
  cases r with
  | zero => exact hzero f m hg plus
  | succ k => exact LOppPureTwoSigned.opp_std2_signed D hS hA hB f m k hg plus

end FLatticePaper.Tiles.LOppPureTwoFamReduction
