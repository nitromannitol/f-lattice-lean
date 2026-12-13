import FLatticePaper.Section9.IdentStatements
import FLatticePaper.Section9.SlopeGrid.PhysicalMixed
import FLatticePaper.Section9.SlopeGrid.Compare

/-! # The per-word target from the identification (fl-a 1075–1088)

The proof of the theorem: at a physical word `w` and tile type `t` the field
`invField (physGrid w t)` itself is a plane field of the tile odometer with binary heights and
no forbidden set. Periodicity and growth come from the generator periods of the physical field,
the binary heights and the absence of forbidden sets from the grid rules and `C ≥ 3`, and the
agreement with the tile odometer on the tile up to a constant is the identification. -/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.StandardClause

/-- At a physical word, the physical inverse of a tile type is a plane field of its tile
odometer with binary heights and no forbidden set, once it agrees with the tile odometer up to
a constant on the tile. -/
private theorem recurrentPlaneField_of_identAt {f : Word → JSlice} {w : Word} (hw : Physical w)
    (t : TileType) (h : IdentAt f w t) :
    RecurrentPlaneField (t.frac w) (t.tile w) (t.odometer f w) := by
  have hC : ∀ i j, 3 ≤ mixed (physGrid w t) i j := physicalC_physGrid' hw t
  have hU : GridRules 1 2 (physProfile w t) (physGrid w t) :=
    (gridFun_spec (admissible_physProfile hw t)).1
  exact ⟨invField (physGrid w t), ⟨h, planeField_physField t hC⟩,
    binaryHeight_invField hU hC, noForbidden_invField_of_gridRules (three_le_lam hw t) hU hC⟩

/-- **The per-word target at the physical nonbase words** from Proposition "Identification"
(fl-a 1075–1088). -/
theorem wordTargetPhysical_of (h : IdentificationStatement) : WordTargetPhysical := by
  intro f hf w hw _
  exact (wordTarget_iff f w).2 fun t => recurrentPlaneField_of_identAt hw t (h f hf w hw t).1

/-- **`theorem:odometers`** from Proposition "Identification". -/
theorem odometersTheorem_of_identification (h : IdentificationStatement) : OdometersTheorem :=
  odometersTheorem_of_physical (wordTargetPhysical_of h)

end FLatticePaper.Section9.Ident

namespace FLatticePaper.Section9

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles

/-- **The per-word target at every word** of a paper joint family, from Proposition
"Identification". -/
theorem wordTarget_all_of_identification (h : Ident.IdentificationStatement)
    (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (w : Word) :
    WordTarget f w :=
  wordTarget_all_of_physical f hf (Ident.wordTargetPhysical_of h f hf) w

end FLatticePaper.Section9
