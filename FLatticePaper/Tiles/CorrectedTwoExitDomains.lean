import FLatticePaper.Tiles.CorrectedPhysicalCoverage
import FLatticePaper.Tiles.CorrectedSixCopyAlternates
import FLatticePaper.Tiles.CorrectedRegisterTwoDirect
import FLatticePaper.Tiles.CorrectedRegisterTwoReverse

/-! Corrected domains at a two exit in both preceding determinant orientations. -/

namespace FLatticePaper.Tiles.CorrectedTwoExitDomains

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointRot LCorrecProps CorrectedChildColumns CorrectedEvenPlacement CorrectedPlacementFrames
open CorrectedRegisterDiagram CorrectedDomainLattice CorrectedRegisterWords CorrectedWordCoverage
open CorrectedAlternatePolygons

theorem comparison (x : Digit) (xs : Word) (hn : ¬IsBase (x::xs)) (long : Bool) (N : ℕ) (hN : 0<N) (z : Site) :
    let P := parentsAt (x::xs)
    let r := register P false N (chart (P.current .odd) (representative z))
    let shape := corrected r false (-P.odd.det P.even) long
    Covers (fun i => CorrectedRegisterFaces.exact ((shape i).probe r (CorrectedCellsBands.oddSite z) (firstSector x))) long 8 := by
  dsimp only
  rcases (parentsAt_valid (x::xs)).unit_det with pos|neg
  · rw [pos]; exact CorrectedRegisterTwoDirect.word x xs hn long N hN z pos
  · rw [neg]; exact CorrectedRegisterTwoReverse.word x xs hn long N hN z neg

theorem domains (v u : Word) (pre : stemPrefix v=u++[exit false]) (hu : ¬IsBase u) (head : MixedAt u false) :
    evenChild evenLCells v false=oddTile (v++[.three]) ∧ evenChild evenLCells v true=altEvenT (v++[.three]) := by
  have nonbase : ¬IsBase (stemPrefix v) := by rw [pre]; exact CorrectedSixCopyAlternates.nonbase_append u _ hu
  have reconstruct := strip_append_replicate Digit.three v
  change stemPrefix v++List.replicate (trailingCount .three v) .three=v at reconstruct
  have hv : ¬IsBase v := reconstruct ▸ CorrectedSixCopyAlternates.nonbase_append _ _ nonbase
  cases u with
  | nil => exact False.elim (hu (Or.inl rfl))
  | cons x xs =>
    have H := CorrectedAlternatePolygons.head v (x::xs) false pre head
    have cover (long : Bool) (z : Site) :=
      CorrectedPhysicalCoverage.physical x xs v hu false long pre z
        (comparison x xs hu long (length v) (Nat.succ_pos _) z)
    exact ⟨CorrectedPhysicalCoverage.ordinary v (x::xs) false pre hu H (cover false),
      CorrectedPhysicalCoverage.elongated v (x::xs) false pre hu H (CorrectedSixCopyAlternates.after_three v hv) (cover true)⟩

/-- Both printed domains after two successive twos from any non-base predecessor, followed
by a column of any length. -/
theorem after_two (v w : Word) (pre : stemPrefix v=(w++[.two])++[exit false]) (hw : ¬IsBase w) :
    evenChild evenLCells v false=oddTile (v++[.three]) ∧ evenChild evenLCells v true=altEvenT (v++[.three]) :=
  domains v _ pre (CorrectedSixCopyAlternates.nonbase_append w _ hw) (CorrectedSixCopyAlternates.after_two w hw)

end FLatticePaper.Tiles.CorrectedTwoExitDomains
