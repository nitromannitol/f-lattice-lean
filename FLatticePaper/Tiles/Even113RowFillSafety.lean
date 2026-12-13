import FLatticePaper.Tiles.Even113ArithmeticReader
import FLatticePaper.Tiles.CellRealizationRowHull

/-! The distinct added-cell safety premise at this literal alternate word. -/
namespace FLatticePaper.Tiles.Even113RowFillSafety
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard SurgicalAlt SurgicalAltTiles AlternateBoundaryIntersection
open Even113TightReconstruction CellRealizationRowHull

/-- At a nonbase word ending in three, the even alternate parent piece is omitted. -/
theorem even_domain_eq_standard_copies (w : Word) (hw : ¬ IsBase w)
    (ht : altTypeOf w = some Digit.three) :
    JointFamilyPaper.paperJointData.altBdry (some w) false = evenBoundaryPiece w := by
  change altEvenTile PaperAltBase.paperAltBaseTiles w = evenBoundaryPiece w
  simp only [altEvenTile, altChild, if_neg hw]
  simp only [altEvenPieces, evenBoundaryPiece, altEvenPFam, altEvenQFam, tileUnion,
    List.cons_append, List.nil_append, List.foldr_cons, List.foldr_nil, Finset.union_empty, ht]
  cases hphase : phase w == 1 <;> simp [altP1Coeff,Finset.union_assoc]

/-- There are no excluded sites in the actual even [one,one,three] alternate domain. -/
theorem domain_eq_required :
    JointFamilyPaper.paperJointData.altBdry (some [Digit.one,Digit.one,Digit.three]) false = required := by
  exact even_domain_eq_standard_copies [Digit.one,Digit.one,Digit.three] (by simp [IsBase]) rfl

/-- The added-cell safety premise of the row-fill theorem is valid at this word. -/
theorem row_fill_safe : ∀ c ∈ rowHull tight, c ∉ tight →
    Disjoint (cellCorners c)
      (JointFamilyPaper.paperJointData.altBdry (some [Digit.one,Digit.one,Digit.three]) false \ required) := by
  rw [domain_eq_required]
  simp

end FLatticePaper.Tiles.Even113RowFillSafety
