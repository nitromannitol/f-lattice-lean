import FLatticePaper.Tiles.CellReconstructionCornerContainment

/-! The near-ladder chart for the left guard column at even [two,one,one]. -/
namespace FLatticePaper.Tiles.Even211LeftGuardLocal
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard

/-- The near-ladder copy identified by the actual phase-zero offset table. -/
def localCopy : Finset GInt := shift (nladderN 4) (-8,10)

/-- Its two relevant vertex columns contain all fourteen guard corners. -/
theorem local_column (x y : ℤ) (hx : x = -5 ∨ x = -4) (hy : 12 ≤ y ∧ y ≤ 18) :
    (x,y) ∈ localCopy := by
  rw [localCopy,mem_shift]
  change ((x,y) - ((-8,10) : GInt)) ∈ shift (nladderF 4) (0,-1)
  rw [mem_shift,mem_nladderF (by norm_num)]
  simp only [Prod.mk_sub_mk]
  omega

/-- An exact saved corner in the local near-ladder copy. -/
theorem sample_local : ((-5,12) : GInt) ∈ localCopy :=
  local_column (-5) 12 (Or.inl rfl) (by omega)

end FLatticePaper.Tiles.Even211LeftGuardLocal
