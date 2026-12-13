import FLatticePaper.Tiles.EvenParentEndpointCell
import FLatticePaper.Tiles.OriginCell

/-! The actual phase-zero A–C join for every nonbase word. -/
namespace FLatticePaper.Tiles.EvenPhaseZeroACJoinAll
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause EvenSixCoreConnectivityReduction

/-- The odd register of a nonbase word contains its origin cell. -/
theorem odd_register_origin (w : Word) (hw : ¬ IsBase w) :
    (0 : GInt) ∈ cellTileOf (stateAt w).tOdd := by
  obtain ⟨u,hu⟩ := (EvenFamilyEntryConnectivity.parent_registers w hw).1
  rw [hu]
  exact (SubCriteria.mem_cellTileOf_iff _ _).mpr (OriginCell.origin_all u.length u le_rfl).1

/-- The actual odd-plus and even-plus cell copies have a horizontal join. -/
theorem join_all (w : Word) (hw : ¬ IsBase w) (hphase : phase w = 0) :
    Join (copyA w) (copyC w) :=
  EvenPhaseZeroACJoin.join_of_origin_cells w hphase (odd_register_origin w hw)
    (EvenParentEndpointCell.register_endpoint_cell w hw)
end FLatticePaper.Tiles.EvenPhaseZeroACJoinAll
