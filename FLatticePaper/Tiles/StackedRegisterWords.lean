import FLatticePaper.Tiles.RegisterLink
import FLatticePaper.Tiles.SiteStrings
import FLatticePaper.Tiles.WeakStepPaper

/-! The text's binary parent words belong to the actual standard copies. -/

namespace FLatticePaper.Tiles.StackedRegisterWords

open FLatticePaper.Farey
open SiteStrings SurgicalWeak WeakStepPaper RegisterLink

/-- Read the boundary word of the odd register, including the initial tile. -/
def oddWord : Option Word → BinaryWord
  | none => [.p]
  | some w => hWordOf w false

/-- Read the boundary word of the even register, including the initial tile. -/
def evenWord : Option Word → BinaryWord
  | none => [.q]
  | some w => hWordOf w true

/-- The binary recursion and the actual tile registers carry the same parent words. -/
theorem parents (w : Word) :
    (quadAt [] w).parentP = oddWord (regsAt w).1 ∧
      (quadAt [] w).parentQ = evenWord (regsAt w).2 := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl⟩
  | append_singleton w d ih =>
    rw [quadAt_append_singleton, regsAt_snoc]
    cases d with
    | one => exact ⟨rfl, rfl⟩
    | two => exact ⟨rfl, ih.2⟩
    | three => exact ⟨ih.1, rfl⟩

/-- The two actual children apply the binary word rule to the two actual registers. -/
theorem children (w : Word) :
    (hWordOf w false, hWordOf w true) = childWords w (oddWord (regsAt w).1) (evenWord (regsAt w).2) := by
  have h := childPQ_eq w
  rw [(parents w).1, (parents w).2] at h
  exact Prod.ext h.1 h.2

/-- Each last digit chooses the parent strings by the same replacements as the cell copies. -/
theorem parents_after_exit (w : Word) :
    (oddWord (regsAt (w ++ [.one])).1, evenWord (regsAt (w ++ [.one])).2) =
      (hWordOf w false, hWordOf w true) ∧
    (oddWord (regsAt (w ++ [.two])).1, evenWord (regsAt (w ++ [.two])).2) =
      (hWordOf w false, evenWord (regsAt w).2) ∧
    (oddWord (regsAt (w ++ [.three])).1, evenWord (regsAt (w ++ [.three])).2) =
      (oddWord (regsAt w).1, hWordOf w true) := by
  simp only [regsAt_snoc, regStep, oddWord, evenWord, and_self]

end FLatticePaper.Tiles.StackedRegisterWords
