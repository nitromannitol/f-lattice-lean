import FLatticePaper.Tiles.Even113RowFillSafety
import FLatticePaper.Tiles.Even113TightReconstruction
import FLatticePaper.Tiles.SubOddCopy
import FLatticePaper.Tiles.SubEvenCopy

/-! Exact corner coverage for the literal even [one,two,three] boundary piece. -/
namespace FLatticePaper.Tiles.Even123TightCoverage
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteInduction SurgicalAltTiles SurgicalDict AlternateBoundaryIntersection
open Even211BoundaryCornerCoverage Even113TightReconstruction Even113RowFillSafety

/-- The actual two standard parent tiles. -/
def oddParent : Tile := (stateAt [Digit.one,Digit.two,Digit.three]).tOdd
def evenParent : Tile := (stateAt [Digit.one,Digit.two,Digit.three]).tEven

/-- The literal parent fractions and phase. -/
theorem parent_registers : (parentsAt [Digit.one,Digit.two,Digit.three]).odd = ⟨2,5⟩ ∧
    (parentsAt [Digit.one,Digit.two,Digit.three]).even = ⟨5,13⟩ ∧
    phase [Digit.one,Digit.two,Digit.three] = 1 := by
  exact ⟨rfl,rfl,rfl⟩

/-- The actual parent words underlying these two tiles. -/
theorem parent_words : oddParent = oddTile [Digit.one] ∧ evenParent = evenTile [Digit.one,Digit.two] := by
  constructor
  · change (stateAt (([Digit.one] ++ [Digit.two]) ++ [Digit.three])).tOdd = oddTile [Digit.one]
    rw [tOdd_snoc_three,tOdd_snoc_two]
  · change (stateAt ([Digit.one,Digit.two] ++ [Digit.three])).tEven = evenTile [Digit.one,Digit.two]
    rw [tEven_snoc_three]

/-- Point membership in each actual parent is given by the compact H inequalities. -/
theorem odd_parent_iff (z : GInt) : z ∈ oddParent ↔ InH (⟨2,5⟩ : Fraction) z := by
  rw [parent_words.1]
  exact SubOddCopy.mem_oddTile_iff [Digit.one] z

theorem even_parent_iff (z : GInt) : z ∈ evenParent ↔ InH (⟨5,13⟩ : Fraction) z := by
  rw [parent_words.2]
  exact SubEvenCopy.mem_evenTile_iff [Digit.one,Digit.two] z

/-- The exact placed-copy offsets and even-parent doubling shift. -/
theorem parent_families :
    altEvenPFam [Digit.one,Digit.two,Digit.three] =
      [shift oddParent 0, shift oddParent (15,35)] ∧
    altEvenQFam [Digit.one,Digit.two,Digit.three] =
      [shift (doubled evenParent (10,12)) (10,4),
       shift (doubled evenParent (10,12)) (-3,7)] := by
  exact ⟨rfl,rfl⟩

/-- The tight reconstruction has exactly the literal required vertices. -/
theorem tight_vertices :
    (cellTileOf (evenBoundaryPiece [Digit.one,Digit.two,Digit.three])).vertices =
      evenBoundaryPiece [Digit.one,Digit.two,Digit.three] :=
  vertices_of_cornercc _ (even_boundary_has_corner_cell [Digit.one,Digit.two,Digit.three])

/-- At this ending-three word the actual even alternate domain is the required piece. -/
theorem domain_eq_boundary :
    JointFamilyPaper.paperJointData.altBdry (some [Digit.one,Digit.two,Digit.three]) false =
      evenBoundaryPiece [Digit.one,Digit.two,Digit.three] :=
  even_domain_eq_standard_copies [Digit.one,Digit.two,Digit.three] (by simp [IsBase]) rfl

end FLatticePaper.Tiles.Even123TightCoverage
