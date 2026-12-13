import FLatticePaper.Tiles.LiteralOneTwo.Terra1EvenOneTwoCompleteDispatcher
import FLatticePaper.Tiles.RotationOffsets
import FLatticePaper.Tiles.SeamSymm

set_option maxRecDepth 4096

namespace FLatticePaper.Tiles.Terra1EvenOneTwoSwapPlacement

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak JointRot ChildGlue BoundaryTransport

abbrev source : Word := [Digit.one, Digit.two]
abbrev target : Word := [Digit.one, Digit.three]

/-- Actual words, phase and exchanged parent registers. -/
theorem word_registers :
    swapW source = target ∧ phase source = 1 ∧
    regsAt source = (some [Digit.one], some []) ∧
    regsAt target = (some [], some [Digit.one]) := by
  exact ⟨by decide, by decide, Terra1EvenOneTwoP0Q0.literal_guards.2.2.1, by decide⟩

/-- The exact phase-one source-P to target-Q and source-Q to target-P maps. -/
theorem index_tables :
    (RotationOffsets.evenPToOddQ true 0).val = 1 ∧
    (RotationOffsets.evenPToOddQ true 1).val = 0 ∧
    (RotationOffsets.evenPToOddQ true 2).val = 3 ∧
    (RotationOffsets.evenPToOddQ true 3).val = 2 ∧
    (RotationOffsets.evenQToOddP true 0).val = 1 ∧
    (RotationOffsets.evenQToOddP true 1).val = 0 := by decide

/-- RotationOffsets applied to these actual source and target words. -/
theorem rotated_offsets :
    (∀ i : Fin 4, (oddQ target).getD (RotationOffsets.evenPToOddQ true i).val 0 =
      mulI ((evenP source).getD i.val 0) + tF (parentsAt source).odd -
        tF ((parentsAt source).current .even)) ∧
    (∀ j : Fin 2, (oddP target).getD (RotationOffsets.evenQToOddP true j).val 0 =
      mulI ((evenQ source).getD j.val 0) + tF (parentsAt source).even -
        tF ((parentsAt source).current .even)) := by
  constructor
  · intro i
    have h := RotationOffsets.evenP_to_oddQ source i
    rw [word_registers.1, word_registers.2.1] at h
    exact h
  · intro j
    have h := RotationOffsets.evenQ_to_oddP source j
    rw [word_registers.1, word_registers.2.1] at h
    exact h

/-- Actual source parent fractions and even-child fraction. -/
theorem parent_fractions :
    (parentsAt source).odd = fracOdd [Digit.one] ∧
    (parentsAt source).even = fracEven [] ∧
    (parentsAt source).current .even = ⟨5,13⟩ := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Source P[0]/Q[0] rotates to target Q[1]/P[1]. -/
theorem pair_offset_formulas :
    (oddQ target).getD 1 0 =
      mulI ((evenP source).getD 0 0) + tF (parentsAt source).odd -
        tF ((parentsAt source).current .even) ∧
    (oddP target).getD 1 0 =
      mulI ((evenQ source).getD 0 0) + tF (parentsAt source).even -
        tF ((parentsAt source).current .even) := by
  constructor
  · simpa [RotationOffsets.evenPToOddQ] using rotated_offsets.1 (0 : Fin 4)
  · simpa [RotationOffsets.evenQToOddP] using rotated_offsets.2 (0 : Fin 2)

def turnOffset : Site := -tF ((parentsAt source).current .even)

/-- The actual placed source copies, target indices and common translation. -/
theorem literal_placements :
    (evenP source).getD 0 0 = (0,0) ∧ (evenQ source).getD 0 0 = (10,4) ∧
    (oddQ target).getD 1 0 = (11,5) ∧ (oddP target).getD 1 0 = (10,16) ∧
    turnOffset = (18,7) := by
  refine ⟨Terra1EvenOneTwoP0Q0.literal_offsets.1, Terra1EvenOneTwoP0Q0.literal_offsets.2, ?_, ?_, ?_⟩
  · have hp0 : (evenP source).getD 0 0 = (0,0) := Terra1EvenOneTwoP0Q0.literal_offsets.1
    rw [pair_offset_formulas.1, parent_fractions.1, parent_fractions.2.2, hp0]
    decide +kernel
  · have hq0 : (evenQ source).getD 0 0 = (10,4) := Terra1EvenOneTwoP0Q0.literal_offsets.2
    rw [pair_offset_formulas.2, parent_fractions.2.1, parent_fractions.2.2, hq0]
    decide +kernel
  · rw [turnOffset, parent_fractions.2.2]
    decide +kernel

private theorem turn_copy (T U : Tile) (f child : Fraction) (a a' : Site)
    (hrot : rot T = shift U (tF f))
    (ha : a' = mulI a + tF f - tF child) :
    shift (rotCells (shift (cellTileOf T) a)) (-tF child) = shift (cellTileOf U) a' := by
  have hplaced : rot (shift T a) = shift (shift U a') (tF child) := by
    rw [rot_shift, hrot, shift_shift, shift_shift, ha]
    congr 1
    abel
  have hcells : rotCells (shift (cellTileOf T) a) =
      shift (shift (cellTileOf U) a') (tF child) := by
    rw [show shift (cellTileOf T) a = cellTileOf (shift T a) from
      (SeamSymm.cellTileOf_shift T a).symm,
      ← SeamSymm.cellTileOf_rot, hplaced,
      SeamSymm.cellTileOf_shift, SeamSymm.cellTileOf_shift]
    rfl
  rw [hcells, shift_shift, shift_shift]
  simp

/-- Both actual placed cells rotate with the same translation to the swapped pair. -/
theorem target_copy_cells :
    shift (rotCells (shift (cellTileOf (oddTile [Digit.one])) ((evenP source).getD 0 0))) turnOffset =
      shift (cellTileOf (evenTile [Digit.one])) ((oddQ target).getD 1 0) ∧
    shift (rotCells (shift (cellTileOf (evenTile [])) ((evenQ source).getD 0 0))) turnOffset =
      shift (cellTileOf (oddTile [])) ((oddP target).getD 1 0) := by
  have hrotO : rot (oddTile [Digit.one]) = shift (evenTile [Digit.one]) (tF (fracOdd [Digit.one])) := by
    simpa [swapW, Digit.swapTwoThree, fracOdd] using (rot_standard_tiles [Digit.one]).1
  have hrotE : rot (evenTile []) = shift (oddTile []) (tF (fracEven [])) := by
    simpa [swapW, fracEven] using (rot_standard_tiles []).2
  constructor
  · exact turn_copy (oddTile [Digit.one]) (evenTile [Digit.one]) (fracOdd [Digit.one])
      ((parentsAt source).current .even) ((evenP source).getD 0 0) ((oddQ target).getD 1 0)
      hrotO (by simpa only [parent_fractions.1] using pair_offset_formulas.1)
  · exact turn_copy (evenTile []) (oddTile []) (fracEven [])
      ((parentsAt source).current .even) ((evenQ source).getD 0 0) ((oddP target).getD 1 0)
      hrotE (by simpa only [parent_fractions.2.1] using pair_offset_formulas.2)

end FLatticePaper.Tiles.Terra1EvenOneTwoSwapPlacement
