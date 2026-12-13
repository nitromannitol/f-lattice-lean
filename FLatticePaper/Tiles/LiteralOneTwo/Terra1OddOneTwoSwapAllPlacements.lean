import FLatticePaper.Tiles.LiteralOneTwo.Terra1EvenOneTwoSwapPlacement

set_option maxRecDepth 4096

namespace FLatticePaper.Tiles.Terra1OddOneTwoSwapAllPlacements
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak JointRot ChildGlue BoundaryTransport

abbrev source : Word := [Digit.one, Digit.two]
abbrev target : Word := [Digit.one, Digit.three]

/-- The actual phase-one source and swapped target, with both actual parent registers. -/
theorem word_registers :
    swapW source = target ∧ phase source = 1 ∧
    regsAt source = (some [Digit.one], some []) ∧
    regsAt target = (some [], some [Digit.one]) :=
  Terra1EvenOneTwoSwapPlacement.word_registers

/-- The phase-one odd P-to-even Q and odd Q-to-even P maps. -/
theorem index_tables :
    (RotationOffsets.oddPToEvenQ true 0).val = 0 ∧
    (RotationOffsets.oddPToEvenQ true 1).val = 1 ∧
    (RotationOffsets.oddQToEvenP true 0).val = 2 ∧
    (RotationOffsets.oddQToEvenP true 1).val = 3 ∧
    (RotationOffsets.oddQToEvenP true 2).val = 0 ∧
    (RotationOffsets.oddQToEvenP true 3).val = 1 := by decide

/-- Actual source parent fractions and the odd-child fraction. -/
theorem parent_fractions :
    (parentsAt source).odd = fracOdd [Digit.one] ∧
    (parentsAt source).even = fracEven [] ∧
    (parentsAt source).current .odd = ⟨3,8⟩ := by
  exact ⟨Terra1EvenOneTwoSwapPlacement.parent_fractions.1,
    Terra1EvenOneTwoSwapPlacement.parent_fractions.2.1, by decide +kernel⟩

/-- Uniform published offset relations specialized to the actual source and target. -/
theorem rotated_offsets :
    (∀ i : Fin 2, (evenQ target).getD (RotationOffsets.oddPToEvenQ true i).val 0 =
      mulI ((oddP source).getD i.val 0) + tF (parentsAt source).odd -
        tF ((parentsAt source).current .odd)) ∧
    (∀ j : Fin 4, (evenP target).getD (RotationOffsets.oddQToEvenP true j).val 0 =
      mulI ((oddQ source).getD j.val 0) + tF (parentsAt source).even -
        tF ((parentsAt source).current .odd)) := by
  constructor
  · intro i
    have h := RotationOffsets.oddP_to_evenQ source i
    rw [word_registers.1, word_registers.2.1] at h
    exact h
  · intro j
    have h := RotationOffsets.oddQ_to_evenP source j
    rw [word_registers.1, word_registers.2.1] at h
    exact h

def turnOffset : Site := -tF ((parentsAt source).current .odd)

theorem literal_turnOffset : turnOffset = (11,4) := by
  rw [turnOffset, parent_fractions.2.2]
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

/-- All odd-child P copies turn into the mapped even-child Q copies. -/
theorem all_p_copies (i : Fin 2) :
    (shift (rotCells (shift (cellTileOf (oddTile [Digit.one]))
      ((oddP source).getD i.val 0))) turnOffset : CellTile) =
    shift (cellTileOf (evenTile [Digit.one]))
      ((evenQ target).getD (RotationOffsets.oddPToEvenQ true i).val 0) := by
  have hrot : rot (oddTile [Digit.one]) = shift (evenTile [Digit.one]) (tF (fracOdd [Digit.one])) := by
    simpa [swapW, Digit.swapTwoThree, fracOdd] using (rot_standard_tiles [Digit.one]).1
  exact turn_copy (oddTile [Digit.one]) (evenTile [Digit.one]) (fracOdd [Digit.one])
    ((parentsAt source).current .odd) ((oddP source).getD i.val 0)
    ((evenQ target).getD (RotationOffsets.oddPToEvenQ true i).val 0)
    hrot (by simpa only [parent_fractions.1] using rotated_offsets.1 i)

/-- All odd-child Q copies turn into the mapped even-child P copies. -/
theorem all_q_copies (j : Fin 4) :
    (shift (rotCells (shift (cellTileOf (evenTile []))
      ((oddQ source).getD j.val 0))) turnOffset : CellTile) =
    shift (cellTileOf (oddTile []))
      ((evenP target).getD (RotationOffsets.oddQToEvenP true j).val 0) := by
  have hrot : rot (evenTile []) = shift (oddTile []) (tF (fracEven [])) := by
    simpa [swapW, fracEven] using (rot_standard_tiles []).2
  exact turn_copy (evenTile []) (oddTile []) (fracEven [])
    ((parentsAt source).current .odd) ((oddQ source).getD j.val 0)
    ((evenP target).getD (RotationOffsets.oddQToEvenP true j).val 0)
    hrot (by simpa only [parent_fractions.2.1] using rotated_offsets.2 j)

/-- The same translation works for both actual parents and all indices. -/
theorem uniform_copies :
    (∀ i : Fin 2, (shift (rotCells (shift (cellTileOf (oddTile [Digit.one]))
      ((oddP source).getD i.val 0))) turnOffset : CellTile) =
      shift (cellTileOf (evenTile [Digit.one]))
        ((evenQ target).getD (RotationOffsets.oddPToEvenQ true i).val 0)) ∧
    (∀ j : Fin 4, (shift (rotCells (shift (cellTileOf (evenTile []))
      ((oddQ source).getD j.val 0))) turnOffset : CellTile) =
      shift (cellTileOf (oddTile []))
        ((evenP target).getD (RotationOffsets.oddQToEvenP true j).val 0)) :=
  ⟨all_p_copies, all_q_copies⟩

end FLatticePaper.Tiles.Terra1OddOneTwoSwapAllPlacements
