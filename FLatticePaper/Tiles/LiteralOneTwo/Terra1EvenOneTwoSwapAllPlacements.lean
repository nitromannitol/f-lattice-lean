import FLatticePaper.Tiles.LiteralOneTwo.Terra1EvenOneTwoSwapPlacement

set_option maxRecDepth 4096

namespace FLatticePaper.Tiles.Terra1EvenOneTwoSwapAllPlacements
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak JointRot ChildGlue BoundaryTransport
open Terra1EvenOneTwoSwapPlacement

/-- The placement calculation used for both parent rotations and all actual indices. -/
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

/-- Every actual even-child P copy turns into its phase-one odd-child Q copy. -/
theorem all_p_copies (i : Fin 4) :
    (shift (rotCells (shift (cellTileOf (oddTile [Digit.one]))
      ((evenP source).getD i.val 0))) turnOffset : CellTile) =
    shift (cellTileOf (evenTile [Digit.one]))
      ((oddQ target).getD (RotationOffsets.evenPToOddQ true i).val 0) := by
  have hrotO : rot (oddTile [Digit.one]) = shift (evenTile [Digit.one]) (tF (fracOdd [Digit.one])) := by
    simpa [swapW, Digit.swapTwoThree, fracOdd] using (rot_standard_tiles [Digit.one]).1
  exact turn_copy (oddTile [Digit.one]) (evenTile [Digit.one]) (fracOdd [Digit.one])
    ((parentsAt source).current .even) ((evenP source).getD i.val 0)
    ((oddQ target).getD (RotationOffsets.evenPToOddQ true i).val 0)
    hrotO (by simpa only [parent_fractions.1] using rotated_offsets.1 i)

/-- Every actual even-child Q copy turns into its phase-one odd-child P copy. -/
theorem all_q_copies (j : Fin 2) :
    (shift (rotCells (shift (cellTileOf (evenTile []))
      ((evenQ source).getD j.val 0))) turnOffset : CellTile) =
    shift (cellTileOf (oddTile []))
      ((oddP target).getD (RotationOffsets.evenQToOddP true j).val 0) := by
  have hrotE : rot (evenTile []) = shift (oddTile []) (tF (fracEven [])) := by
    simpa [swapW, fracEven] using (rot_standard_tiles []).2
  exact turn_copy (evenTile []) (oddTile []) (fracEven [])
    ((parentsAt source).current .even) ((evenQ source).getD j.val 0)
    ((oddP target).getD (RotationOffsets.evenQToOddP true j).val 0)
    hrotE (by simpa only [parent_fractions.2.1] using rotated_offsets.2 j)

/-- Both index families use one common translation on the same two actual parents. -/
theorem uniform_copies :
    (∀ i : Fin 4, (shift (rotCells (shift (cellTileOf (oddTile [Digit.one]))
      ((evenP source).getD i.val 0))) turnOffset : CellTile) =
      shift (cellTileOf (evenTile [Digit.one]))
        ((oddQ target).getD (RotationOffsets.evenPToOddQ true i).val 0)) ∧
    (∀ j : Fin 2, (shift (rotCells (shift (cellTileOf (evenTile []))
      ((evenQ source).getD j.val 0))) turnOffset : CellTile) =
      shift (cellTileOf (oddTile []))
        ((oddP target).getD (RotationOffsets.evenQToOddP true j).val 0)) :=
  ⟨all_p_copies, all_q_copies⟩

end FLatticePaper.Tiles.Terra1EvenOneTwoSwapAllPlacements
