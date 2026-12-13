import FLatticePaper.Tiles.EvenSixCoreConnectivityReduction

/-! A phase-zero A–C join from exact local parent-cell membership. -/
namespace FLatticePaper.Tiles.EvenPhaseZeroACJoin
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SurgicalAlt SurgicalDict EvenSixStandardCore
open EvenSixCoreConnectivityReduction

theorem phase_zero_offsets (w : Word) (hphase : phase w = 0) :
    copyOffset w .p1Plus = texV1Even (parentsAt w).even ∧
      copyOffset w .dsQ1Plus = 0 := by
  constructor <;> simp [copyOffset,altQ0Coeff,coeffOff,hphase,texV1Even]

/-- An arbitrary horizontal parent-cell contact at the actual phase-zero offsets. -/
theorem join_of_parent_cells (w : Word) (hphase : phase w = 0) (z : GInt)
    (ho : z ∈ cellTileOf (stateAt w).tOdd)
    (he : texV1Even (parentsAt w).even + z - gOne ∈ cellTileOf (stateAt w).tEven) :
    Join (copyA w) (copyC w) := by
  obtain ⟨ha,hc⟩ := phase_zero_offsets w hphase
  refine ⟨texV1Even (parentsAt w).even + z, ?_,
    texV1Even (parentsAt w).even + z - gOne, ?_, Or.inr (Or.inr (Or.inl rfl))⟩
  · change _ ∈ shift (cellTileOf (stateAt w).tOdd) (copyOffset w .p1Plus)
    rw [ha,mem_shift]
    convert ho using 1
    abel
  · change _ ∈ shift (cellTileOf (stateAt w).tEven) (copyOffset w .dsQ1Plus)
    rw [hc,mem_shift,sub_zero]
    exact he

/-- The origin-cell instance isolates the two remaining uniform membership facts. -/
theorem join_of_origin_cells (w : Word) (hphase : phase w = 0)
    (ho : (0 : GInt) ∈ cellTileOf (stateAt w).tOdd)
    (he : texV1Even (parentsAt w).even - gOne ∈ cellTileOf (stateAt w).tEven) :
    Join (copyA w) (copyC w) := by
  apply join_of_parent_cells w hphase 0 ho
  simpa using he
end FLatticePaper.Tiles.EvenPhaseZeroACJoin
