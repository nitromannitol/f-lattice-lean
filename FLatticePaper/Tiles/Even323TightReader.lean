import FLatticePaper.Tiles.Even323CoreConnectivity

/-! Compact tight-cell and core-neighbor readers for the literal even [three,two,three] piece. -/
namespace FLatticePaper.Tiles.Even323TightReader
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteInduction Even323CoreConnectivity Even323TightBounds

/-- The six actual placed-parent tests for an arbitrary required site. -/
def siteProp (z : GInt) : Prop :=
  InH (⟨1,4⟩ : Fraction) (z - (11,3)) ∨ InH (⟨1,4⟩ : Fraction) (z - (-22,16)) ∨
  InH (⟨3,11⟩ : Fraction) z ∨ InH (⟨3,11⟩ : Fraction) (z - (-14,2)) ∨
  InH (⟨3,11⟩ : Fraction) (z - (5,7)) ∨ InH (⟨3,11⟩ : Fraction) (z - (-9,9))
instance (z : GInt) : Decidable (siteProp z) := by unfold siteProp; infer_instance

def siteRead (z : GInt) : Bool := decide (siteProp z)

theorem site_iff (z : GInt) : z ∈ required ↔ siteRead z = true := by
  change z ∈ AlternateBoundaryIntersection.evenBoundaryPiece [Digit.three,Digit.two,Digit.three] ↔ _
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
  oddCell (c - (11,3)) || oddCell (c - (-22,16)) || evenCell c ||
  evenCell (c - (-14,2)) || evenCell (c - (5,7)) || evenCell (c - (-9,9))

theorem core_iff (c : GInt) : c ∈ core ↔ coreRead c = true := by
  simp only [core,Finset.mem_union,mem_shift,sub_zero,oddCell_iff,evenCell_iff,
    coreRead,Bool.or_eq_true,or_assoc]

end FLatticePaper.Tiles.Even323TightReader
