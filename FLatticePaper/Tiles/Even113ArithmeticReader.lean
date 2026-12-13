import FLatticePaper.Tiles.Even113PlacedMembership
import FLatticePaper.Tiles.SubOddCopy
import FLatticePaper.Tiles.SubEvenCopy

/-! Executable arithmetic membership for the even [one,one,three] tight candidate. -/
namespace FLatticePaper.Tiles.Even113ArithmeticReader
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteInduction Even113TightReconstruction Even113PlacedMembership

/-- The actual standard odd and even parent words. -/
theorem parent_words : oddParent = oddTile [Digit.one] ∧
    evenParent = evenTile [Digit.one,Digit.one] := by
  constructor
  · change (stateAt (([Digit.one] ++ [Digit.one]) ++ [Digit.three])).tOdd = oddTile [Digit.one]
    rw [tOdd_snoc_three, tOdd_snoc_one]
  · change (stateAt ([Digit.one,Digit.one] ++ [Digit.three])).tEven = evenTile [Digit.one,Digit.one]
    rw [tEven_snoc_three]

/-- Normalized inequalities for the actual odd parent 2/5. -/
def oddRead (z : GInt) : Prop :=
  let a : ℤ := if (z.1 + z.2) % 2 = 0 then 3 else 2
  let l : ℤ := if (z.1 + z.2) % 2 = 0 then 0 else 1
  a - 41 ≤ 2 * z.1 - 5 * z.2 ∧ 2 * z.1 - 5 * z.2 ≤ 7 - a ∧
    l ≤ 7 * z.1 + 3 * z.2 ∧ 7 * z.1 + 3 * z.2 ≤ 86 - l

/-- Normalized inequalities for the actual even parent 7/17. -/
def evenRead (z : GInt) : Prop :=
  let a : ℤ := if (z.1 + z.2) % 2 = 0 then 10 else 7
  let l : ℤ := if (z.1 + z.2) % 2 = 0 then 0 else 4
  a - 478 ≤ 7 * z.1 - 17 * z.2 ∧ 7 * z.1 - 17 * z.2 ≤ 24 - a ∧
    l ≤ 24 * z.1 + 10 * z.2 ∧ 24 * z.1 + 10 * z.2 ≤ 492 - l

instance (z : GInt) : Decidable (oddRead z) := by unfold oddRead; infer_instance
instance (z : GInt) : Decidable (evenRead z) := by unfold evenRead; infer_instance

theorem odd_parent_iff (z : GInt) : z ∈ oddParent ↔ oddRead z := by
  rw [parent_words.1, SubOddCopy.mem_oddTile_iff]
  change InH (⟨2,5⟩ : Fraction) z ↔ oddRead z
  norm_num [InH, oddRead, aOf, lOf, tOf, tCo, sCo, SiteInduction.muOf]

theorem even_parent_iff (z : GInt) : z ∈ evenParent ↔ evenRead z := by
  rw [parent_words.2, SubEvenCopy.mem_evenTile_iff]
  change InH (⟨7,17⟩ : Fraction) z ↔ evenRead z
  norm_num [InH, evenRead, aOf, lOf, tOf, tCo, sCo, SiteInduction.muOf]

/-- The arithmetic predicate for membership in the actual required site union. -/
def siteProp (z : GInt) : Prop :=
  oddRead (z - (17,7)) ∨ oddRead (z - (-30,24)) ∨ evenRead z ∨
    evenRead (z - (-20,0)) ∨ evenRead (z - (7,11)) ∨ evenRead (z - (-13,11))
instance (z : GInt) : Decidable (siteProp z) := by unfold siteProp; infer_instance

def siteRead (z : GInt) : Bool := decide (siteProp z)

theorem site_iff (z : GInt) : z ∈ required ↔ siteRead z = true := by
  rw [Even113PlacedMembership.required_iff]
  simp only [siteRead, decide_eq_true_eq, siteProp, odd_parent_iff, even_parent_iff]

/-- Exactly four arithmetic site reads decide cell membership. -/
def cellRead (c : GInt) : Bool :=
  siteRead c && siteRead (c + gOne) && siteRead (c + gI) && siteRead (c + (gOne + gI))

theorem tight_iff (c : GInt) : c ∈ tight ↔ cellRead c = true := by
  change c ∈ cellTileOf required ↔ _
  simp only [SubCriteria.mem_cellTileOf_iff, cellCorners, Finset.insert_subset_iff,
    Finset.singleton_subset_iff, cellRead, Bool.and_eq_true, ← site_iff, and_assoc]

end FLatticePaper.Tiles.Even113ArithmeticReader
