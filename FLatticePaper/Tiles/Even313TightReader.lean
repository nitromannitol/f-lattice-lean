import FLatticePaper.Tiles.Even313CoreConnectivity

/-! Compact tight-cell and core-neighbor readers for the literal even [three,one,three] piece. -/
namespace FLatticePaper.Tiles.Even313TightReader
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteInduction Even313CoreConnectivity

/-- The six actual placed-parent tests for an arbitrary required site. -/
def siteProp (z : GInt) : Prop :=
  InH (⟨1,4⟩ : Fraction) z ∨ InH (⟨1,4⟩ : Fraction) (z - (13,27)) ∨
  InH (⟨3,13⟩ : Fraction) (z - (8,2)) ∨ InH (⟨3,13⟩ : Fraction) (z - (18,10)) ∨
  InH (⟨3,13⟩ : Fraction) (z - (-3,5)) ∨ InH (⟨3,13⟩ : Fraction) (z - (7,13))
instance (z : GInt) : Decidable (siteProp z) := by unfold siteProp; infer_instance

def siteRead (z : GInt) : Bool := decide (siteProp z)

theorem site_iff (z : GInt) : z ∈ required ↔ siteRead z = true := by
  change z ∈ AlternateBoundaryIntersection.evenBoundaryPiece [Digit.three,Digit.one,Digit.three] ↔ _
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
  oddCell c || oddCell (c - (13,27)) || evenCell (c - (8,2)) ||
  evenCell (c - (18,10)) || evenCell (c - (-3,5)) || evenCell (c - (7,13))

theorem core_iff (c : GInt) : c ∈ core ↔ coreRead c = true := by
  simp only [core,Finset.mem_union,mem_shift,sub_zero,oddCell_iff,evenCell_iff,
    coreRead,Bool.or_eq_true,or_assoc]

end FLatticePaper.Tiles.Even313TightReader
