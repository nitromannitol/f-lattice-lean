import FLatticePaper.Tiles.Even213CoreConnectivity

/-! Compact tight-cell and core-neighbor readers for the literal even [two,one,three] piece. -/
namespace FLatticePaper.Tiles.Even213TightReader
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteInduction Even213PlacedMembership Even213CoreConnectivity

/-- The six actual placed-parent tests for an arbitrary required site. -/
def siteProp (z : GInt) : Prop :=
  InH (⟨2,3⟩ : Fraction) z ∨ InH (⟨2,3⟩ : Fraction) (z - (17,37)) ∨
  InH (⟨7,11⟩ : Fraction) (z - (6,4)) ∨ InH (⟨7,11⟩ : Fraction) (z - (16,16)) ∨
  InH (⟨7,11⟩ : Fraction) (z - (-1,5)) ∨ InH (⟨7,11⟩ : Fraction) (z - (9,17))
instance (z : GInt) : Decidable (siteProp z) := by unfold siteProp; infer_instance

def siteRead (z : GInt) : Bool := decide (siteProp z)

theorem site_iff (z : GInt) : z ∈ required ↔ siteRead z = true := by
  change z ∈ AlternateBoundaryIntersection.evenBoundaryPiece [Digit.two,Digit.one,Digit.three] ↔ _
  rw [required_inH_iff]
  simp only [siteRead,decide_eq_true_eq,siteProp]

/-- Exactly four site reads determine membership in the actual tight reconstruction. -/
def cellRead (c : GInt) : Bool :=
  siteRead c && siteRead (c + gOne) && siteRead (c + gI) && siteRead (c + (gOne + gI))

theorem tight_iff (c : GInt) : c ∈ tight ↔ cellRead c = true := by
  change c ∈ cellTileOf required ↔ _
  simp only [SubCriteria.mem_cellTileOf_iff,cellCorners,Finset.insert_subset_iff,
    Finset.singleton_subset_iff,cellRead,Bool.and_eq_true,← site_iff,and_assoc]

/-- A compact test for membership in the actual six-copy cell core. -/
def coreRead (c : GInt) : Bool :=
  oddCell c || oddCell (c - (17,37)) || evenCell (c - (6,4)) ||
  evenCell (c - (16,16)) || evenCell (c - (-1,5)) || evenCell (c - (9,17))

theorem core_iff (c : GInt) : c ∈ core ↔ coreRead c = true := by
  simp only [core,Finset.mem_union,mem_shift,sub_zero,oddCell_iff,evenCell_iff,
    coreRead,Bool.or_eq_true,or_assoc]

/-- Skip core cells and absent cells; test the four core neighbors of every other cell. -/
def neighborCheck (c : GInt) : Bool :=
  if coreRead c then true else
  if cellRead c then
    coreRead (c + gOne) || coreRead (c - gOne) || coreRead (c + gI) || coreRead (c - gI)
  else true

/-- A passing test attaches an actual tight cell to the checked core. -/
theorem neighborCheck_sound (c : GInt) (hc : c ∈ tight) (h : neighborCheck c = true) :
    c ∈ core ∨ ∃ s ∈ core, CellAdj s c := by
  cases hh : coreRead c with
  | true => exact Or.inl ((core_iff c).mpr hh)
  | false =>
    have ht := (tight_iff c).mp hc
    simp only [neighborCheck,hh,Bool.false_eq_true,↓reduceIte,ht,Bool.or_eq_true,or_assoc] at h
    rcases h with h | h | h | h
    · exact Or.inr ⟨c + gOne, (core_iff _).mpr h, Or.inr (Or.inl (by abel))⟩
    · exact Or.inr ⟨c - gOne, (core_iff _).mpr h, Or.inl (by abel)⟩
    · exact Or.inr ⟨c + gI, (core_iff _).mpr h, Or.inr (Or.inr (Or.inr (by abel)))⟩
    · exact Or.inr ⟨c - gI, (core_iff _).mpr h, Or.inr (Or.inr (Or.inl (by abel)))⟩

end FLatticePaper.Tiles.Even213TightReader
