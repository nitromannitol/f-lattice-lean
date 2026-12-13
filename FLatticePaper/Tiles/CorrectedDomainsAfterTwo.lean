import FLatticePaper.Tiles.CorrectedSixCopyAlternates
import FLatticePaper.Tiles.CorrectedOrientedCoverage

/-! The native domains at all successors of a six-copy odd alternate. -/

namespace FLatticePaper.Tiles.CorrectedDomainsAfterTwo

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointRot LCorrecProps CorrectedChildColumns CorrectedEvenPlacement CorrectedPlacementFrames
open CorrectedAlternatePolygons CorrectedSixCopyAlternates

/-- The elongated child at a non-base predecessor has its alternate target from the six
standard copies at the opposite two exit. Both native unions then use only the odd alternate
at the head of the column. -/
theorem domains (v u : Word) (one : Bool) (pre : stemPrefix v=u++[exit one])
    (hu : ¬IsBase u) (head : MixedAt u false) :
    evenChild evenLCells v false=oddTile (v++[.three]) ∧ evenChild evenLCells v true=altEvenT (v++[.three]) := by
  have nonbase : ¬IsBase (stemPrefix v) := by rw [pre]; exact nonbase_append u [exit one] hu
  have reconstruct := strip_append_replicate Digit.three v
  change stemPrefix v++List.replicate (trailingCount .three v) .three=v at reconstruct
  have hv : ¬IsBase v := reconstruct ▸ nonbase_append _ _ nonbase
  exact CorrectedOrientedCoverage.domains v u one pre hu head (after_three v hv)

/-- At either next exit of any non-base word ending in two, both corrected piece unions
have their native domains for every subsequent column length. -/
theorem after_two (v w : Word) (one : Bool) (pre : stemPrefix v=(w++[.two])++[exit one])
    (hw : ¬IsBase w) :
    evenChild evenLCells v false=oddTile (v++[.three]) ∧ evenChild evenLCells v true=altEvenT (v++[.three]) :=
  domains v _ one pre (nonbase_append w _ hw) (CorrectedSixCopyAlternates.after_two w hw)

end FLatticePaper.Tiles.CorrectedDomainsAfterTwo
