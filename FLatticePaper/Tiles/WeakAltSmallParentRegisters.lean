import FLatticePaper.Tiles.WeakStepPaper
import FLatticePaper.Tiles.ClosedPathExcluded
import FLatticePaper.Tiles.AltShiftGeom

/-! Registers and normalized lower bounds in the denominator-two families. -/

namespace FLatticePaper.Tiles.WeakAltSmallParentRegisters

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.SurgicalWeak

/-- The even register after a final `three` comes from the immediately preceding word. -/
theorem even_register_snoc_three (u : Word) :
    (regsAt (u ++ [Digit.three])).2 = some u := by
  rw [WeakStepPaper.regsAt_snoc]
  rfl

/-- The even-first register source before the last `three`. -/
theorem even_register_two_three (r : ℕ) :
    (regsAt (Digit.two :: List.replicate (r + 1) Digit.three)).2 =
      some (Digit.two :: List.replicate r Digit.three) := by
  have hw : Digit.two :: List.replicate (r + 1) Digit.three =
      (Digit.two :: List.replicate r Digit.three) ++ [Digit.three] := by
    simp [List.replicate_succ']
  rw [hw]
  exact even_register_snoc_three _

/-- The odd-first register source before the last `three`. -/
theorem even_register_one_three (r : ℕ) :
    (regsAt (Digit.one :: List.replicate (r + 1) Digit.three)).2 =
      some (Digit.one :: List.replicate r Digit.three) := by
  have hw : Digit.one :: List.replicate (r + 1) Digit.three =
      (Digit.one :: List.replicate r Digit.three) ++ [Digit.three] := by
    simp [List.replicate_succ']
  rw [hw]
  exact even_register_snoc_three _

/-- The even-first register has the preceding standard even tile as its actual domain. -/
theorem even_tile_two_three (r : ℕ) :
    (Standard.stateAt (Digit.two :: List.replicate (r + 1) Digit.three)).tEven =
      Standard.evenTile (Digit.two :: List.replicate r Digit.three) :=
  (WeakStepPaper.regsAt_tiles _).2.2.1 _ (even_register_two_three r)

/-- The odd-first register has the preceding standard even tile as its actual domain. -/
theorem even_tile_one_three (r : ℕ) :
    (Standard.stateAt (Digit.one :: List.replicate (r + 1) Digit.three)).tEven =
      Standard.evenTile (Digit.one :: List.replicate r Digit.three) :=
  (WeakStepPaper.regsAt_tiles _).2.2.1 _ (even_register_one_three r)

/-- Parent fractions in the even-first denominator-two family. -/
theorem parents_two_three (k : ℕ) :
    parentsAt (Digit.two :: List.replicate k Digit.three) =
      ⟨⟨1, 2⟩, ⟨2 * (k : ℤ) + 1, 4 * (k : ℤ) + 1⟩⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hw : Digit.two :: List.replicate (k + 1) Digit.three =
        (Digit.two :: List.replicate k Digit.three) ++ [Digit.three] := by
      simp [List.replicate_succ']
    rw [hw, parentsAt_append_singleton, ih]
    simp only [Parents.step, Parents.current, Parents.combine, Nat.cast_succ,
      Parents.mk.injEq, Fraction.mk.injEq, true_and]
    constructor <;> ring

/-- Parent fractions in the odd-first denominator-two family. -/
theorem parents_one_three (k : ℕ) :
    parentsAt (Digit.one :: List.replicate k Digit.three) =
      ⟨⟨1, 2⟩, ⟨2 * (k : ℤ) + 1, 4 * (k : ℤ) + 3⟩⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hw : Digit.one :: List.replicate (k + 1) Digit.three =
        (Digit.one :: List.replicate k Digit.three) ++ [Digit.three] := by
      simp [List.replicate_succ']
    rw [hw, parentsAt_append_singleton, ih]
    simp only [Parents.step, Parents.current, Parents.combine, Nat.cast_succ,
      Parents.mk.injEq, Fraction.mk.injEq, true_and]
    constructor <;> ring

/-- The phase of the even-first family is zero. -/
theorem phase_two_three (k : ℕ) : phase (Digit.two :: List.replicate k Digit.three) = 0 := by
  simp [phase, List.count_replicate]

/-- The phase of the odd-first family is one. -/
theorem phase_one_three (k : ℕ) : phase (Digit.one :: List.replicate k Digit.three) = 1 := by
  simp [phase, List.count_replicate]

/-- The two possible relative shifts of the odd parent `1/2`. -/
theorem shifts_half :
    texV1Odd (⟨1, 2⟩ : Fraction) + texV2 (⟨1, 2⟩ : Fraction) = (3, 5) ∧
    texV2 (⟨1, 2⟩ : Fraction) - texV1Odd (⟨1, 2⟩ : Fraction) = (-5, 1) := by
  constructor <;> ext <;> norm_num [texV1Odd, texV2]

/-- The even-first relative displacement. -/
theorem offset_two_three (k : ℕ) :
    texV1Odd (parentsAt (Digit.two :: List.replicate k Digit.three)).odd +
      texV2 (parentsAt (Digit.two :: List.replicate k Digit.three)).odd = (3, 5) := by
  rw [parents_two_three]
  exact shifts_half.1

/-- The odd-first relative displacement. -/
theorem offset_one_three (k : ℕ) :
    texV2 (parentsAt (Digit.one :: List.replicate k Digit.three)).odd -
      texV1Odd (parentsAt (Digit.one :: List.replicate k Digit.three)).odd = (-5, 1) := by
  rw [parents_one_three]
  exact shifts_half.2

/-- A site in the normalized even register tile has nonnegative second coordinate. -/
theorem even_register_y_nonneg (u : Word) (z : ℤ × ℤ) (hz : z ∈ Standard.evenTile u) :
    0 ≤ z.2 := (ClosedPathExcluded.site_box_even u z hz).2.2.1

/-- The shifted normalized even register tile begins at height five. -/
theorem shifted_even_register_y (u : Word) (z : ℤ × ℤ)
    (hz : z - (3, 5) ∈ Standard.evenTile u) : 5 ≤ z.2 := by
  have hy := even_register_y_nonneg u (z - (3, 5)) hz
  simp only [Prod.snd_sub] at hy
  change 0 ≤ z.2 - 5 at hy
  omega

end FLatticePaper.Tiles.WeakAltSmallParentRegisters
