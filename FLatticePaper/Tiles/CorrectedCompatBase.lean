import FLatticePaper.Tiles.CorrectedCompatAssembly
import FLatticePaper.Tiles.CorrectedBasePair
import FLatticePaper.Tiles.LPairBase

/-! # Compatibility of the two corrected L entries at base head registers

The two corrected L entries are compatible at a base head register in both index orders. -/

namespace FLatticePaper.Tiles.CorrectedCompatBase

open FLatticePaper.Farey FLatticePaper.Tiles JointFamily

/-- The two L-corrections at a base head register are compatible in either order. -/
theorem lPairBaseInput_paper (D : JointData) :
    CorrectedCompatAssembly.LPairBaseInput D := by
  intro hS hB hA f v w0 one long pre bw hg
  exact CorrectedBasePair.L_pair_base D hS hA hB f v w0 one long pre bw hg
    (LPairBase.s1 v w0 one long pre bw)
    (fun h => h.elim
      (fun hl => LPairBase.s2_double v w0 one long pre bw (Or.inl hl))
      (fun h' => h'.elim
        (fun hk => LPairBase.s2_double v w0 one long pre bw (Or.inr hk))
        (LPairBase.s2 v w0 one long pre bw)))
    (fun h => h.elim
      (fun hl => LPairBase.s3_double v w0 one long pre bw (Or.inl hl))
      (fun h' => h'.elim
        (fun hk => LPairBase.s3_double v w0 one long pre bw (Or.inr hk))
        (LPairBase.s3 v w0 one long pre bw)))

end FLatticePaper.Tiles.CorrectedCompatBase
