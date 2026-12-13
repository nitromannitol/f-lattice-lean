import FLatticePaper.Tiles.Even233CoreConnectivity

/-! Compact tight-cell and core-neighbor readers for the literal even [two,three,three] piece. -/
namespace FLatticePaper.Tiles.Even233TightReader
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteInduction Even233CoreConnectivity

/-- The six actual placed-parent tests for an arbitrary required site. -/
def siteProp (z : GInt) : Prop :=
  InH (⟨1,2⟩ : Fraction) (z - (9,5)) ∨ InH (⟨1,2⟩ : Fraction) (z - (-14,12)) ∨
  InH (⟨5,9⟩ : Fraction) z ∨ InH (⟨5,9⟩ : Fraction) (z - (-10,-2)) ∨
  InH (⟨5,9⟩ : Fraction) (z - (3,5)) ∨ InH (⟨5,9⟩ : Fraction) (z - (-7,3))
instance (z : GInt) : Decidable (siteProp z) := by unfold siteProp; infer_instance

def siteRead (z : GInt) : Bool := decide (siteProp z)

theorem site_iff (z : GInt) : z ∈ required ↔ siteRead z = true := by
  change z ∈ AlternateBoundaryIntersection.evenBoundaryPiece [Digit.two,Digit.three,Digit.three] ↔ _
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
  oddCell (c - (9,5)) || oddCell (c - (-14,12)) || evenCell c ||
  evenCell (c - (-10,-2)) || evenCell (c - (3,5)) || evenCell (c - (-7,3))

theorem core_iff (c : GInt) : c ∈ core ↔ coreRead c = true := by
  simp only [core,Finset.mem_union,mem_shift,sub_zero,oddCell_iff,evenCell_iff,
    coreRead,Bool.or_eq_true,or_assoc]

end FLatticePaper.Tiles.Even233TightReader
