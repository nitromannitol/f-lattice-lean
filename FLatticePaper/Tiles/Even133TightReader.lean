import FLatticePaper.Tiles.Even133CoreConnectivity

/-! Compact tight-cell and core-neighbor readers for the literal even [one,three,three] piece. -/
namespace FLatticePaper.Tiles.Even133TightReader
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteInduction Even133CoreConnectivity

/-- The six actual placed-parent tests for an arbitrary required site. -/
def siteProp (z : GInt) : Prop :=
  InH (⟨1,2⟩ : Fraction) z ∨ InH (⟨1,2⟩ : Fraction) (z - (15,29)) ∨
  InH (⟨5,11⟩ : Fraction) (z - (4,2)) ∨ InH (⟨5,11⟩ : Fraction) (z - (14,10)) ∨
  InH (⟨5,11⟩ : Fraction) (z - (-1,3)) ∨ InH (⟨5,11⟩ : Fraction) (z - (9,11))
instance (z : GInt) : Decidable (siteProp z) := by unfold siteProp; infer_instance

def siteRead (z : GInt) : Bool := decide (siteProp z)

theorem site_iff (z : GInt) : z ∈ required ↔ siteRead z = true := by
  change z ∈ AlternateBoundaryIntersection.evenBoundaryPiece [Digit.one,Digit.three,Digit.three] ↔ _
  rw [required_iff]
  simp only [siteRead,decide_eq_true_eq,siteProp,odd_parent_iff,even_parent_iff]

/-- Exactly four site reads determine membership in the actual tight reconstruction. -/
def cellRead (c : GInt) : Bool :=
  siteRead c && siteRead (c + gOne) && siteRead (c + gI) && siteRead (c + (gOne + gI))

theorem tight_iff (c : GInt) : c ∈ tight ↔ cellRead c = true := by
  change c ∈ cellTileOf required ↔ _
  simp only [SubCriteria.mem_cellTileOf_iff,cellCorners,Finset.insert_subset_iff,
    Finset.singleton_subset_iff,cellRead,Bool.and_eq_true,← site_iff,and_assoc]

/-- A compact test for membership in the actual six-copy cell core. -/
def coreRead (c : GInt) : Bool :=
  oddCell c || oddCell (c - (15,29)) || evenCell (c - (4,2)) ||
  evenCell (c - (14,10)) || evenCell (c - (-1,3)) || evenCell (c - (9,11))

theorem core_iff (c : GInt) : c ∈ core ↔ coreRead c = true := by
  simp only [core,Finset.mem_union,mem_shift,sub_zero,oddCell_iff,evenCell_iff,
    coreRead,Bool.or_eq_true,or_assoc]

end FLatticePaper.Tiles.Even133TightReader
