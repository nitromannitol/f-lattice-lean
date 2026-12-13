import FLatticePaper.Tiles.CorrectedPhysicalCoverage
import FLatticePaper.Tiles.CorrectedRegisterOneDirect
import FLatticePaper.Tiles.CorrectedRegisterOneReverse
import FLatticePaper.Tiles.CorrectedTwoExitDomains

/-! The corrected polygon comparison at every non-base predecessor in either determinant orientation. -/

namespace FLatticePaper.Tiles.CorrectedOrientedCoverage

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open CorrectedRegisterDiagram CorrectedDomainLattice CorrectedRegisterWords CorrectedWordCoverage
open CorrectedEvenPlacement CorrectedPlacementFrames CorrectedChildColumns LCorrecProps

theorem corrected (x : Digit) (xs : Word) (hn : ¬IsBase (x::xs)) (one long : Bool) (N : ℕ) (hN : 0<N) (z : Site) :
    let P := parentsAt (x::xs)
    let r := register P one N (chart (P.current .odd) (representative z))
    let shape := CorrectedRegisterDiagram.corrected r one (-P.odd.det P.even) long
    Covers (fun i => CorrectedRegisterFaces.exact ((shape i).probe r (CorrectedCellsBands.oddSite z) (firstSector x))) long 8 := by
  cases one
  · exact CorrectedTwoExitDomains.comparison x xs hn long N hN z
  · dsimp only
    rcases (parentsAt_valid (x::xs)).unit_det with pos|neg
    · rw [pos]; exact CorrectedRegisterOneDirect.word x xs hn long N hN z pos
    · rw [neg]; exact CorrectedRegisterOneReverse.word x xs hn long N hN z neg

/-- Both native domains for a non-base predecessor, using the alternate parent at its column
and the alternate target at this child. -/
theorem domains (v w : Word) (one : Bool) (pre : stemPrefix v=w++[exit one]) (hw : ¬IsBase w)
    (head : CorrectedAlternatePolygons.MixedAt w false) (target : CorrectedAlternatePolygons.MixedAt (v++[.three]) true) :
    evenChild evenLCells v false=oddTile (v++[.three]) ∧ evenChild evenLCells v true=altEvenT (v++[.three]) := by
  cases w with
  | nil => exact False.elim (hw (Or.inl rfl))
  | cons x xs =>
    have H := CorrectedAlternatePolygons.head v (x::xs) one pre head
    have cover (long : Bool) (z : Site) :=
      CorrectedPhysicalCoverage.physical x xs v hw one long pre z
        (corrected x xs hw one long (length v) (Nat.succ_pos _) z)
    exact ⟨CorrectedPhysicalCoverage.ordinary v (x::xs) one pre hw H (cover false),
      CorrectedPhysicalCoverage.elongated v (x::xs) one pre hw H target (cover true)⟩

end FLatticePaper.Tiles.CorrectedOrientedCoverage
