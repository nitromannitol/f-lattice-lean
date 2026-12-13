import FLatticePaper.Tiles.RotationOffsets
import FLatticePaper.Tiles.ThreeOneHorizontal
import FLatticePaper.Tiles.ThreeTwoEven

/-! # Registers for the two first exits of a positive two-run -/

namespace FLatticePaper.Tiles.TwoRunExitRegisters

open FLatticePaper.Farey FLatticePaper.Construction
open Standard SurgicalWeak RotationOffsets

private abbrev twoRun (k : ℕ) : Word := List.replicate (k + 1) Digit.two
private abbrev twoPrev (k : ℕ) : Word := List.replicate k Digit.two
private abbrev twoOne (k : ℕ) : Word := twoRun k ++ [Digit.one]
private abbrev twoThree (k : ℕ) : Word := twoRun k ++ [Digit.three]

private theorem swap_one (k : ℕ) :
    swapW (ThreeOneHorizontal.exitWord k) = twoOne k := by
  exact StackedFormDBase.swap_three_run_one (k + 1)

private theorem swap_two (k : ℕ) :
    swapW (ThreeTwoEven.exitWord k) = twoThree k := by
  exact StackedFormDBase.swap_three_run_two k

/-- The actual registers after the first exit of a positive run of twos. -/
theorem registers_two_one (k : ℕ) :
    regsAt (List.replicate (k + 1) Digit.two ++ [Digit.one]) =
      (some (List.replicate (k + 1) Digit.two), some (List.replicate (k + 1) Digit.two)) := by
  have h := rotated_registers (ThreeOneHorizontal.exitWord k)
    (ThreeOneHorizontal.run k) (ThreeOneHorizontal.run k) (ThreeOneHorizontal.registers_exit k)
  rw [swap_one] at h
  simpa only [twoOne, twoRun, ThreeOneHorizontal.run, AltRotStep.swapW_replicate_three] using h

/-- The actual registers after the second exit of a positive run of twos. -/
theorem registers_two_three (k : ℕ) :
    regsAt (List.replicate (k + 1) Digit.two ++ [Digit.three]) =
      (some (List.replicate k Digit.two), some (List.replicate (k + 1) Digit.two)) := by
  have h := rotated_registers (ThreeTwoEven.exitWord k)
    (ThreeTwoEven.oddRun k) (ThreeTwoEven.evenRun k) (ThreeTwoEven.registers_exit k)
  rw [swap_two] at h
  simpa only [twoThree, twoRun, twoPrev, ThreeTwoEven.oddRun, ThreeTwoEven.evenRun,
    AltRotStep.swapW_replicate_three] using h

end FLatticePaper.Tiles.TwoRunExitRegisters
