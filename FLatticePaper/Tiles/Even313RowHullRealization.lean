import FLatticePaper.Tiles.Even313TightConnectivity
import FLatticePaper.Tiles.CellRealizationRowHull

/-! Simple realization of the literal even [three,one,three] alternate boundary piece. -/
namespace FLatticePaper.Tiles.Even313RowHullRealization
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause AlternateBoundaryIntersection CellRealizationRowHull
open Even313TightCoverage Even313TightReader
open Even313CoreConnectivity Even313TightConnectivity

/-- The actual tight reconstruction is nonempty because it contains the checked nonempty core. -/
theorem tight_nonempty : tight.Nonempty := core_nonempty.mono core_subset

/-- Its intersection with the actual alternate domain is exactly the required piece. -/
theorem tight_intersection :
    tight.vertices ∩ JointFamilyPaper.paperJointData.altBdry
      (some [Digit.three,Digit.one,Digit.three]) false = required := by
  have hv : tight.vertices = required := by
    simpa only [tight,required] using tight_vertices
  have hd : JointFamilyPaper.paperJointData.altBdry
      (some [Digit.three,Digit.one,Digit.three]) false = required := by
    simpa only [required] using domain_eq_boundary
  rw [hv,hd,Finset.inter_self]

/-- There are no excluded sites in the actual domain for this literal piece. -/
theorem row_fill_safe : ∀ c ∈ rowHull tight, c ∉ tight →
    Disjoint (cellCorners c)
      (JointFamilyPaper.paperJointData.altBdry (some [Digit.three,Digit.one,Digit.three]) false \ required) := by
  have hd : JointFamilyPaper.paperJointData.altBdry
      (some [Digit.three,Digit.one,Digit.three]) false = required := by
    simpa only [required] using domain_eq_boundary
  intro c _ _
  rw [hd,Finset.sdiff_self]
  apply Finset.disjoint_left.mpr
  intro x _ hx
  exact Finset.notMem_empty x hx

/-- The row hull is simple and has the literal prescribed intersection with the actual alternate domain. -/
theorem even_three_one_three_rowHull : IsSimpleTile (rowHull tight) ∧
    (rowHull tight).vertices ∩
      JointFamilyPaper.paperJointData.altBdry (some [Digit.three,Digit.one,Digit.three]) false =
      evenBoundaryPiece [Digit.three,Digit.one,Digit.three] := by
  change IsSimpleTile (rowHull tight) ∧
    (rowHull tight).vertices ∩
      JointFamilyPaper.paperJointData.altBdry (some [Digit.three,Digit.one,Digit.three]) false = required
  exact simple_realization_of_row_fill
    (C := tight)
    (A := JointFamilyPaper.paperJointData.altBdry (some [Digit.three,Digit.one,Digit.three]) false)
    (S := required)
    tight_nonempty tight_connected tight_intersection row_fill_safe

end FLatticePaper.Tiles.Even313RowHullRealization
