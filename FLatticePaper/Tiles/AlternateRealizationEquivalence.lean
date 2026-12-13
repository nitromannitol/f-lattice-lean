import FLatticePaper.Tiles.AlternateRealizationTransport

/-! Both directions of exterior cell realization transport. -/

namespace FLatticePaper.Tiles.AlternateRealizationEquivalence

open FLatticePaper.Farey FLatticePaper.Construction
open Standard AltRotStep AlternateBoundaryIntersection AlternateBoundaryRotation
open AlternateRealizationTransport

private theorem forward_vertices (T : CellTile) (v : Site) :
    shift (rot (SimpleCellMotion.place
      (SimpleCellMotion.place (SimpleCellMotion.place T 0) 0) (mulI v)).vertices) v =
      T.vertices := by
  ext x
  simp only [SimpleCellMotion.vertices, mem_shift, mem_rot, mulI, Prod.fst_sub,
    Prod.snd_sub, sub_zero]
  simp

/-- Exterior realization of the even child is equivalent to realization of the swapped odd child. -/
theorem even_iff_swapped_odd (w : Word) (hw : ¬ IsBase w) :
    (∃ T : CellTile, IsSimpleTile T ∧
      T.vertices ∩ JointFamilyPaper.paperJointData.altBdry (some w) false = evenBoundaryPiece w) ↔
    (∃ U : CellTile, IsSimpleTile U ∧
      U.vertices ∩ JointFamilyPaper.paperJointData.altBdry (some (swapW w)) true =
        oddBoundaryPiece (swapW w)) := by
  constructor
  · rintro ⟨T, hT, h⟩
    exact odd_of_even w hw hT h
  · rintro ⟨U, hU, h⟩
    let v := tauE w
    let T := SimpleCellMotion.place (SimpleCellMotion.place (SimpleCellMotion.place U 0) 0) (mulI v)
    refine ⟨T, SimpleCellMotion.simple _ _ (SimpleCellMotion.simple _ _
      (SimpleCellMotion.simple _ _ hU)), ?_⟩
    have hT : shift (rot T.vertices) (tauE w) = U.vertices := forward_vertices U v
    have hrot := even_domain_rot w
    have hboundary := even_boundary_rot w hw
    rw [← hT, ← hrot, ← hboundary] at h
    apply Finset.ext
    intro x
    have hx := Finset.ext_iff.mp h (mulI x + tauE w)
    simpa only [mem_shift, add_sub_cancel_right, mem_rot, mulI, neg_neg, Finset.mem_inter] using hx

end FLatticePaper.Tiles.AlternateRealizationEquivalence
