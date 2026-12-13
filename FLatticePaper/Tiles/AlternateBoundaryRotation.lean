import FLatticePaper.Tiles.AlternateBoundaryIntersection
import FLatticePaper.Tiles.AltRotStep

/-! # Quarter-turn of the prescribed alternate boundary piece -/

namespace FLatticePaper.Tiles.AlternateBoundaryRotation

open FLatticePaper.Farey FLatticePaper.Construction
open Standard SurgicalAltTiles AltRotStep AlternateBoundaryIntersection

private theorem odd_standard_union (w : Word) :
    oddBoundaryPiece w =
      oddStd (phase w == 1) (stateAt w).tOdd (stateAt w).tEven (parentsAt w).odd (parentsAt w).even := by
  ext z
  simp only [oddBoundaryPiece, tileUnion, altOddPFam, altOddQFam, oddStd, shP, offP0,
    List.cons_append, List.nil_append, List.foldr_cons, List.foldr_nil, Finset.union_empty, Finset.mem_union]
  tauto

private theorem even_standard_union (w : Word) :
    evenBoundaryPiece w =
      evenStd (phase w == 1) (stateAt w).tOdd (stateAt w).tEven (parentsAt w).odd (parentsAt w).even := by
  ext z
  simp only [evenBoundaryPiece, tileUnion, altEvenPFam, altEvenQFam, evenStd, shQ, offQ0,
    List.cons_append, List.nil_append, List.foldr_cons, List.foldr_nil, Finset.union_empty, Finset.mem_union]
  tauto

/-- The prescribed even standard-copy union rotates with the same translation
as the full alternate domain. -/
theorem even_boundary_rot (w : Word) (hw : ¬ IsBase w) :
    shift (rot (evenBoundaryPiece w)) (tauE w) = oddBoundaryPiece (swapW w) := by
  have hthree : ¬ ∀ d ∈ w, d = Digit.three := fun h => hw (Or.inr (Or.inl h))
  have htwo : ¬ ∀ d ∈ w, d = Digit.two := fun h => hw (Or.inr (Or.inr h))
  have hg := good_and_rot w
  have hp := hg.2.1.resolve_left hthree
  have hq := hg.2.2.resolve_left htwo
  have hf := parentsAt_valid w
  rw [even_standard_union, odd_standard_union, phase_swapW, parentsAt_swapW]
  unfold tauE tauEven
  cases he : (phase w == 1)
  · exact rot_evenStd_false _ _ _ _ _ _ hf.odd_parity hf.even_parity hp hq
  · exact rot_evenStd_true _ _ _ _ _ _ hf.odd_parity hf.even_parity hp hq

/-- The full even paper domain uses the same quarter-turn and translation. -/
theorem even_domain_rot (w : Word) :
    shift (rot (JointFamilyPaper.paperJointData.altBdry (some w) false)) (tauE w) =
      JointFamilyPaper.paperJointData.altBdry (some (swapW w)) true :=
  (altRot w).2

end FLatticePaper.Tiles.AlternateBoundaryRotation
