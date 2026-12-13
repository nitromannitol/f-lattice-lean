import FLatticePaper.Tiles.AltParentFirstExits
import FLatticePaper.Tiles.AltParentLower
import FLatticePaper.Tiles.AltParentLowerOne
import FLatticePaper.Tiles.AltParentMinusCopies

/-! The alternate-parent comparisons for all words in Case 3. -/

namespace FLatticePaper.Tiles.AltParentCompatGeneral

open FLatticePaper.Farey SurgicalAlt JointFamily JointInduction TileCompatInputs

/-- In both alternate decompositions the seventh entry is compatible with each of the first six. -/
theorem altParentCompatInput (D : JointData) (hS : D.S=WeakStepPaper.paperS)
    (hA : D.altBase=PaperAltBaseCond) (hB : PaperAltBdry D) (hL : D.lSides=paperLSides) :
    AltParentCompatInput D := by
  apply AltParentFirstExits.input_of_nonbase_representatives D hS hA
  intro f w s hn hs hg i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hs with rfl|rfl <;> rcases hi with rfl|rfl|rfl
  · exact AltParentSharedCopies.at_one_exit D hS hB f w hg hn
  · exact AltParentMinusCopies.at_exit D hS hB hL f w true hg hn
  · exact AltParentLowerOne.at_one_exit D hS hB f w hg hn
  · exact AltParentLower.at_two_exit D hS hB f w hg hn
  · exact AltParentMinusCopies.at_exit D hS hB hL f w false hg hn
  · exact AltParentSharedCopies.at_two_exit D hS hB hL f w hg hn

end FLatticePaper.Tiles.AltParentCompatGeneral
