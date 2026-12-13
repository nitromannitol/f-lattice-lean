import FLatticePaper.Tiles.Even223TightConnectivity
import FLatticePaper.Tiles.CellRealizationRowHull

/-! Simple realization of the literal even [two,two,three] alternate boundary piece. -/
namespace FLatticePaper.Tiles.Even223RowHullRealization
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause AlternateBoundaryIntersection CellRealizationRowHull
open Even223TightCoverage Even223TightReader
open Even223CoreConnectivity Even223TightConnectivity

/-- A small actual cell of the checked parent-copy core. -/
theorem core_witness : ((7,5) : GInt) ∈ core := by
  apply (core_iff _).mpr
  decide +kernel

/-- The actual tight reconstruction is nonempty. -/
theorem tight_nonempty : tight.Nonempty :=
  ⟨(7,5), core_subset core_witness⟩

/-- Its intersection with the actual alternate domain is exactly the required piece. -/
theorem tight_intersection :
    tight.vertices ∩ JointFamilyPaper.paperJointData.altBdry
      (some [Digit.two,Digit.two,Digit.three]) false = required := by
  have hv : tight.vertices = required := by
    simpa only [tight,required] using tight_vertices
  have hd : JointFamilyPaper.paperJointData.altBdry
      (some [Digit.two,Digit.two,Digit.three]) false = required := by
    simpa only [required] using domain_eq_boundary
  rw [hv,hd,Finset.inter_self]

/-- There are no excluded sites in the actual domain for this literal piece. -/
theorem row_fill_safe : ∀ c ∈ rowHull tight, c ∉ tight →
    Disjoint (cellCorners c)
      (JointFamilyPaper.paperJointData.altBdry (some [Digit.two,Digit.two,Digit.three]) false \ required) := by
  have hd : JointFamilyPaper.paperJointData.altBdry
      (some [Digit.two,Digit.two,Digit.three]) false = required := by
    simpa only [required] using domain_eq_boundary
  intro c _ _
  rw [hd,Finset.sdiff_self]
  apply Finset.disjoint_left.mpr
  intro x _ hx
  exact Finset.notMem_empty x hx

/-- The row hull is simple and has the literal prescribed intersection with the actual alternate domain. -/
theorem even_two_two_three_rowHull : IsSimpleTile (rowHull tight) ∧
    (rowHull tight).vertices ∩
      JointFamilyPaper.paperJointData.altBdry (some [Digit.two,Digit.two,Digit.three]) false =
      evenBoundaryPiece [Digit.two,Digit.two,Digit.three] := by
  change IsSimpleTile (rowHull tight) ∧
    (rowHull tight).vertices ∩
      JointFamilyPaper.paperJointData.altBdry (some [Digit.two,Digit.two,Digit.three]) false = required
  exact simple_realization_of_row_fill
    (C := tight)
    (A := JointFamilyPaper.paperJointData.altBdry (some [Digit.two,Digit.two,Digit.three]) false)
    (S := required)
    tight_nonempty tight_connected tight_intersection row_fill_safe

end FLatticePaper.Tiles.Even223RowHullRealization
