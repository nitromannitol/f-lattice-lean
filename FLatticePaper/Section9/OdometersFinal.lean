import FLatticePaper.Section9.IdentFinal
import FLatticePaper.Section9.IdentPlaceStd
import FLatticePaper.Section9.IdentPlaceAlt
import FLatticePaper.Section9.IdentPlaceStdTwo

/-!
# The odometer theorem

Proposition "Identification" at every physical word, the per-word target at every word of a
paper joint family, and `theorem:odometers` (fl-a 1073–1088).
-/

namespace FLatticePaper.Section9.Ident

/-- **Proposition "Identification"**. -/
theorem identificationStatement : IdentificationStatement :=
  identificationStatement_of_rest placementPart_one_std_in placementPart_one_alt_in
    placementPart_two_std_in

end FLatticePaper.Section9.Ident

namespace FLatticePaper.Section9

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles

/-- **The per-word target at every word** of a paper joint family. -/
theorem wordTarget_all (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (w : Word) :
    WordTarget f w :=
  wordTarget_all_of_identification Ident.identificationStatement f hf w

/-- **`theorem:odometers`**. -/
theorem odometersTheorem : OdometersTheorem := by
  obtain ⟨f, hf⟩ :=
    JointFamilyPaper.joint_family_paper LOppAltZeroPaper.corrected_compat_input_paper
  exact odometersTheorem_of_wordTargets_family f hf (fun w _ => wordTarget_all f hf w)

end FLatticePaper.Section9
