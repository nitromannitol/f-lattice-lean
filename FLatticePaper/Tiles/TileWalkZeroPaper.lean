import FLatticePaper.Tiles.CorrectedTriple
import FLatticePaper.Tiles.CorrectedLDisjoint
import FLatticePaper.Tiles.CorrectedAlternateRecursion
import FLatticePaper.Tiles.CorrectedAlternateFirstExits
import FLatticePaper.Tiles.MixedOrientedCoverage

/-! # Condition (C) at the corrected decompositions for the text data

Condition (C) for the four corrected decompositions (`TileStepAssembly.TileWalkZeroInput`) holds for the text data given only
the local compatibility of the full copies with the L-corrections (`TileCompatInputs.CorrectedCompatInput`): the separation of
the L-corrections from the copies of the other register that they are not adjacent to is `CorrectedLDisjoint.correctedLDisjoint`,
and the band description of the alternate tiles at every non-base word is `CorrectedAlternateRecursion.all_words`. -/

namespace FLatticePaper.Tiles.TileWalkZeroPaper

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles FLatticePaper.Tiles.JointFamily

/-- Condition (C) at the corrected decompositions for the text data, given the compatibility of copies with L-corrections. -/
theorem tileWalkZero_paper_full (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hlS : D.lSides = paperLSides) (hB : PaperAltBdry D)
    (hcc : TileCompatInputs.CorrectedCompatInput D) : TileStepAssembly.TileWalkZeroInput D :=
  CorrectedTriple.tileWalkZero_mixed D hS hA hlS hB hcc
    (fun hS' hB' _ f w hg h3 => CorrectedLDisjoint.correctedLDisjoint D hS' hB' f w hg h3)
    (fun w0 hn => CorrectedAlternateRecursion.all_words CorrectedAlternateFirstExits.first
      MixedOrientedCoverage.mixed w0 hn false)

end FLatticePaper.Tiles.TileWalkZeroPaper
