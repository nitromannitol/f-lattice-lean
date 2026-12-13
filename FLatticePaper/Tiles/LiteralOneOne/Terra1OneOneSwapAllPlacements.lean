import FLatticePaper.Tiles.LiteralOneOne.Terra1OneOneCompleteDispatcher
import FLatticePaper.Tiles.RotationOffsets
import FLatticePaper.Tiles.SeamSymm

set_option maxRecDepth 4096

namespace FLatticePaper.Tiles.Terra1OneOneSwapAllPlacements
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak JointRot ChildGlue BoundaryTransport

abbrev source : Word := Terra1PhaseZeroLiteral.node
abbrev parent : Word := Terra1PhaseZeroLiteral.parent

/-- The phase-zero word is fixed by the swap and has the actual two parent registers. -/
theorem word_registers :
    swapW source = source ∧ phase source = 0 ∧
    regsAt source = (some parent, some parent) := by
  exact ⟨by decide, Terra1PhaseZeroLiteral.literal_guards.1,
    Terra1PhaseZeroLiteral.literal_guards.2.2⟩

/-- The actual phase-zero P-to-Q and Q-to-P index maps. -/
theorem index_tables :
    (RotationOffsets.oddPToEvenQ false 0).val = 1 ∧
    (RotationOffsets.oddPToEvenQ false 1).val = 0 ∧
    (RotationOffsets.oddQToEvenP false 0).val = 0 ∧
    (RotationOffsets.oddQToEvenP false 1).val = 1 ∧
    (RotationOffsets.oddQToEvenP false 2).val = 2 ∧
    (RotationOffsets.oddQToEvenP false 3).val = 3 := by decide

/-- Literal parent and odd-child fractions for the two actual standard parents. -/
theorem parent_fractions :
    (parentsAt source).odd = fracOdd parent ∧
    (parentsAt source).even = fracEven parent ∧
    (parentsAt source).current .odd = ⟨5,12⟩ := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The published offset formulas specialized uniformly to the actual word and phase. -/
theorem rotated_offsets :
    (∀ i : Fin 2, (evenQ source).getD (RotationOffsets.oddPToEvenQ false i).val 0 =
      mulI ((oddP source).getD i.val 0) + tF (parentsAt source).odd -
        tF ((parentsAt source).current .odd)) ∧
    (∀ j : Fin 4, (evenP source).getD (RotationOffsets.oddQToEvenP false j).val 0 =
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

theorem literal_turnOffset : turnOffset = (17,6) := by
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

/-- All actual odd-child P copies turn into their indexed even-child Q copies. -/
theorem all_p_copies (i : Fin 2) :
    (shift (rotCells (shift (cellTileOf (oddTile parent))
      ((oddP source).getD i.val 0))) turnOffset : CellTile) =
    shift (cellTileOf (evenTile parent))
      ((evenQ source).getD (RotationOffsets.oddPToEvenQ false i).val 0) := by
  have hrot : rot (oddTile parent) = shift (evenTile parent) (tF (fracOdd parent)) := by
    change rot (oddTile [Digit.one]) = shift (evenTile [Digit.one]) (tF (fracOdd [Digit.one]))
    simpa [swapW, Digit.swapTwoThree, fracOdd] using (rot_standard_tiles [Digit.one]).1
  exact turn_copy (oddTile parent) (evenTile parent) (fracOdd parent)
    ((parentsAt source).current .odd) ((oddP source).getD i.val 0)
    ((evenQ source).getD (RotationOffsets.oddPToEvenQ false i).val 0)
    hrot (by simpa only [parent_fractions.1] using rotated_offsets.1 i)

/-- All actual odd-child Q copies turn into their indexed even-child P copies. -/
theorem all_q_copies (j : Fin 4) :
    (shift (rotCells (shift (cellTileOf (evenTile parent))
      ((oddQ source).getD j.val 0))) turnOffset : CellTile) =
    shift (cellTileOf (oddTile parent))
      ((evenP source).getD (RotationOffsets.oddQToEvenP false j).val 0) := by
  have hrot : rot (evenTile parent) = shift (oddTile parent) (tF (fracEven parent)) := by
    change rot (evenTile [Digit.one]) = shift (oddTile [Digit.one]) (tF (fracEven [Digit.one]))
    simpa [swapW, Digit.swapTwoThree, fracEven] using (rot_standard_tiles [Digit.one]).2
  exact turn_copy (evenTile parent) (oddTile parent) (fracEven parent)
    ((parentsAt source).current .odd) ((oddQ source).getD j.val 0)
    ((evenP source).getD (RotationOffsets.oddQToEvenP false j).val 0)
    hrot (by simpa only [parent_fractions.2.1] using rotated_offsets.2 j)

/-- Both index families share the same literal parent pair and translation. -/
theorem uniform_copies :
    (∀ i : Fin 2, (shift (rotCells (shift (cellTileOf (oddTile parent))
      ((oddP source).getD i.val 0))) turnOffset : CellTile) =
      shift (cellTileOf (evenTile parent))
        ((evenQ source).getD (RotationOffsets.oddPToEvenQ false i).val 0)) ∧
    (∀ j : Fin 4, (shift (rotCells (shift (cellTileOf (evenTile parent))
      ((oddQ source).getD j.val 0))) turnOffset : CellTile) =
      shift (cellTileOf (oddTile parent))
        ((evenP source).getD (RotationOffsets.oddQToEvenP false j).val 0)) :=
  ⟨all_p_copies, all_q_copies⟩

end FLatticePaper.Tiles.Terra1OneOneSwapAllPlacements
