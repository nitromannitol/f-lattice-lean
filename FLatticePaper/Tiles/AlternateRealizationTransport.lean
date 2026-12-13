import FLatticePaper.Tiles.AlternateBoundaryRotation
import FLatticePaper.Tiles.SimpleCellMotion
import FLatticePaper.Tiles.AlternateBoundaryExteriorSmall

/-! The exterior realization problem is preserved by the same motion as the paper domains. -/

namespace FLatticePaper.Tiles.AlternateRealizationTransport

open FLatticePaper.Farey FLatticePaper.Construction
open Standard AltRotStep AlternateBoundaryIntersection AlternateBoundaryRotation

private theorem shifted_rot_inter (X Y : Standard.Tile) (v : Site) :
    shift (rot (X ∩ Y)) v = shift (rot X) v ∩ shift (rot Y) v := by
  ext z
  simp only [mem_shift, mem_rot, Finset.mem_inter]

/-- From an even exterior realization, construct the odd realization of the swapped word. -/
theorem odd_of_even (w : Word) (hw : ¬ IsBase w) {T : CellTile} (hT : IsSimpleTile T)
    (h : T.vertices ∩ JointFamilyPaper.paperJointData.altBdry (some w) false = evenBoundaryPiece w) :
    ∃ U : CellTile, IsSimpleTile U ∧
      U.vertices ∩ JointFamilyPaper.paperJointData.altBdry (some (swapW w)) true =
        oddBoundaryPiece (swapW w) := by
  refine ⟨SimpleCellMotion.place T (tauE w), SimpleCellMotion.simple T (tauE w) hT, ?_⟩
  rw [SimpleCellMotion.vertices, ← even_domain_rot w, ← shifted_rot_inter, h, even_boundary_rot w hw]

/-- The rotated exterior certificate realizes the odd prescribed intersection at word `13`. -/
theorem odd_thirteen : ∃ T : CellTile, IsSimpleTile T ∧
    T.vertices ∩ JointFamilyPaper.paperJointData.altBdry (some [Digit.one, Digit.three]) true =
      oddBoundaryPiece [Digit.one, Digit.three] := by
  obtain ⟨T, hT, h⟩ := AlternateBoundaryExteriorSmall.even_twelve
  have hw : ¬ IsBase [Digit.one, Digit.two] := by simp [IsBase]
  have hs : swapW [Digit.one, Digit.two] = [Digit.one, Digit.three] := rfl
  have out := odd_of_even [Digit.one, Digit.two] hw hT h
  rw [hs] at out
  exact out

end FLatticePaper.Tiles.AlternateRealizationTransport
