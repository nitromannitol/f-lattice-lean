import FLatticePaper.Tiles.Even113RowReads

/-! Three exact same-row membership assertions for the literal tight candidate. -/
namespace FLatticePaper.Tiles.Even113TightTriple
open FLatticePaper FLatticePaper.Tiles
open Even113TightReconstruction Even113ArithmeticReader Even113RowReads

/-- A Boolean reader converts three exact reads to tile membership. -/
theorem triple_of_reads (C : CellTile) (read : GInt → Bool)
    (hread : ∀ c, c ∈ C ↔ read c = true) (a b c : GInt)
    (h : read a = true ∧ read b = false ∧ read c = true) :
    a ∈ C ∧ b ∉ C ∧ c ∈ C := by
  refine ⟨(hread a).mpr h.1, ?_, (hread c).mpr h.2.2⟩
  intro hb
  have hh := (hread b).mp hb
  rw [h.2.1] at hh
  contradiction

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- A literal occupied-gap-occupied triple on row zero. -/
theorem row_zero_gap : ((-19,0) : GInt) ∈ tight ∧ ((-10,0) : GInt) ∉ tight ∧
    ((0,0) : GInt) ∈ tight :=
  triple_of_reads tight cellRead tight_iff (-19,0) (-10,0) (0,0) row_zero_reads

end FLatticePaper.Tiles.Even113TightTriple
