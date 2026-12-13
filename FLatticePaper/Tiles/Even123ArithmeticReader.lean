import FLatticePaper.Tiles.Even123TightCoverage

/-! Compact site and cell membership for the literal even [one,two,three] piece. -/
namespace FLatticePaper.Tiles.Even123ArithmeticReader
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteInduction SurgicalAltTiles SurgicalDict AlternateBoundaryIntersection
open Even123TightCoverage

def required : Finset GInt := evenBoundaryPiece [Digit.one,Digit.two,Digit.three]
def tight : CellTile := cellTileOf required

def oddRead (z : GInt) : Prop :=
  let a : ℤ := if (z.1 + z.2) % 2 = 0 then 3 else 2
  let l : ℤ := if (z.1 + z.2) % 2 = 0 then 0 else 1
  a - 41 ≤ 2 * z.1 - 5 * z.2 ∧ 2 * z.1 - 5 * z.2 ≤ 7 - a ∧
    l ≤ 7 * z.1 + 3 * z.2 ∧ 7 * z.1 + 3 * z.2 ≤ 86 - l

def evenRead (z : GInt) : Prop :=
  let a : ℤ := if (z.1 + z.2) % 2 = 0 then 8 else 5
  let l : ℤ := if (z.1 + z.2) % 2 = 0 then 0 else 2
  a - 274 ≤ 5 * z.1 - 13 * z.2 ∧ 5 * z.1 - 13 * z.2 ≤ 18 - a ∧
    l ≤ 18 * z.1 + 8 * z.2 ∧ 18 * z.1 + 8 * z.2 ≤ 284 - l
instance (z : GInt) : Decidable (oddRead z) := by unfold oddRead; infer_instance
instance (z : GInt) : Decidable (evenRead z) := by unfold evenRead; infer_instance

theorem odd_iff (z : GInt) : z ∈ oddParent ↔ oddRead z := by
  rw [odd_parent_iff]
  norm_num [InH, oddRead, aOf, lOf, tOf, tCo, sCo, SiteInduction.muOf]

theorem even_iff (z : GInt) : z ∈ evenParent ↔ evenRead z := by
  rw [even_parent_iff]
  norm_num [InH, evenRead, aOf, lOf, tOf, tCo, sCo, SiteInduction.muOf]

set_option maxRecDepth 8192 in
theorem required_iff (z : GInt) : z ∈ required ↔
    z ∈ oddParent ∨ z - (15,35) ∈ oddParent ∨
    z - (10,4) ∈ evenParent ∨ z - (20,16) ∈ evenParent ∨
    z - (-3,7) ∈ evenParent ∨ z - (7,19) ∈ evenParent := by
  change z ∈ tileUnion (altEvenPFam [Digit.one,Digit.two,Digit.three] ++
    altEvenQFam [Digit.one,Digit.two,Digit.three]) ↔ _
  rw [parent_families.1,parent_families.2]
  have h0 : z - (10,4) - (10,12) = z - (20,16) := by
    ext <;> simp only [Prod.fst_sub,Prod.snd_sub] <;> omega
  have h1 : z - (-3,7) - (10,12) = z - (7,19) := by
    ext <;> simp only [Prod.fst_sub,Prod.snd_sub] <;> omega
  simp only [tileUnion,List.cons_append,List.nil_append,List.foldr_cons,List.foldr_nil,
    Finset.union_empty,Finset.mem_union,mem_shift,doubled,sub_zero,h0,h1,or_assoc]

def siteProp (z : GInt) : Prop :=
  oddRead z ∨ oddRead (z - (15,35)) ∨ evenRead (z - (10,4)) ∨
    evenRead (z - (20,16)) ∨ evenRead (z - (-3,7)) ∨ evenRead (z - (7,19))
instance (z : GInt) : Decidable (siteProp z) := by unfold siteProp; infer_instance
def siteRead (z : GInt) : Bool := decide (siteProp z)
theorem site_iff (z : GInt) : z ∈ required ↔ siteRead z = true := by
  rw [required_iff]
  simp only [siteRead, decide_eq_true_eq, siteProp, odd_iff, even_iff]

def cellRead (c : GInt) : Bool :=
  siteRead c && siteRead (c + gOne) && siteRead (c + gI) && siteRead (c + (gOne + gI))
theorem tight_iff (c : GInt) : c ∈ tight ↔ cellRead c = true := by
  change c ∈ cellTileOf required ↔ _
  simp only [SubCriteria.mem_cellTileOf_iff, cellCorners, Finset.insert_subset_iff,
    Finset.singleton_subset_iff, cellRead, Bool.and_eq_true, ← site_iff, and_assoc]
end FLatticePaper.Tiles.Even123ArithmeticReader
