import FLatticePaper.Tiles.Even223TightCoverage
import FLatticePaper.Tiles.SubOddCopy
import FLatticePaper.Tiles.SubEvenCopy

/-! Exact placed-parent membership chart for the even [two,two,three] boundary. -/
namespace FLatticePaper.Tiles.Even223PlacedMembership
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteInduction SurgicalAltTiles SurgicalDict AlternateBoundaryIntersection

def oddParent : Tile := (stateAt [Digit.two,Digit.two,Digit.three]).tOdd
def evenParent : Tile := (stateAt [Digit.two,Digit.two,Digit.three]).tEven

theorem parent_registers : (parentsAt [Digit.two,Digit.two,Digit.three]).odd = ⟨2,3⟩ ∧
    (parentsAt [Digit.two,Digit.two,Digit.three]).even = ⟨5,7⟩ ∧
    phase [Digit.two,Digit.two,Digit.three] = 0 := by
  exact ⟨rfl,rfl,rfl⟩

theorem parent_words : oddParent = oddTile [Digit.two] ∧
    evenParent = evenTile [Digit.two,Digit.two] := by
  constructor
  · change (stateAt (([Digit.two] ++ [Digit.two]) ++ [Digit.three])).tOdd = oddTile [Digit.two]
    rw [tOdd_snoc_three,tOdd_snoc_two]
  · change (stateAt ([Digit.two,Digit.two] ++ [Digit.three])).tEven = evenTile [Digit.two,Digit.two]
    rw [tEven_snoc_three]

theorem odd_parent_iff (z : GInt) : z ∈ oddParent ↔ InH (⟨2,3⟩ : Fraction) z := by
  rw [parent_words.1]
  exact SubOddCopy.mem_oddTile_iff [Digit.two] z

theorem even_parent_iff (z : GInt) : z ∈ evenParent ↔ InH (⟨5,7⟩ : Fraction) z := by
  rw [parent_words.2]
  exact SubEvenCopy.mem_evenTile_iff [Digit.two,Digit.two] z

/-- Both printed alternate doubling shifts in the actual phase. -/
theorem doubling_shifts :
    altShifts (phase [Digit.two,Digit.two,Digit.three] == 1)
      (texV2 (parentsAt [Digit.two,Digit.two,Digit.three]).odd)
      (texV1Even (parentsAt [Digit.two,Digit.two,Digit.three]).even) =
        ((6,10),(-8,0)) := by
  rfl

/-- The actual two plain odd copies and two doubled even copies. -/
theorem parent_families :
    altEvenPFam [Digit.two,Digit.two,Digit.three] =
      [shift oddParent (7,5), shift oddParent (-10,12)] ∧
    altEvenQFam [Digit.two,Digit.two,Digit.three] =
      [shift (doubled evenParent (-8,0)) 0,
       shift (doubled evenParent (-8,0)) (5,9)] := by
  exact ⟨rfl,rfl⟩

set_option maxRecDepth 8192 in
/-- Exact membership in the actual required piece, with all six literal placements. -/
theorem required_iff (z : GInt) : z ∈ evenBoundaryPiece [Digit.two,Digit.two,Digit.three] ↔
    z - (7,5) ∈ oddParent ∨ z - (-10,12) ∈ oddParent ∨
    z ∈ evenParent ∨ z - (-8,0) ∈ evenParent ∨
    z - (5,9) ∈ evenParent ∨ z - (-3,9) ∈ evenParent := by
  change z ∈ tileUnion (altEvenPFam [Digit.two,Digit.two,Digit.three] ++
    altEvenQFam [Digit.two,Digit.two,Digit.three]) ↔ _
  rw [parent_families.1,parent_families.2]
  have h : z - (5,9) - (-8,0) = z - (-3,9) := by
    ext <;> simp
    ring
  simp only [tileUnion,List.cons_append,List.nil_append,List.foldr_cons,List.foldr_nil,
    Finset.union_empty,Finset.mem_union,mem_shift,doubled,sub_zero,h,or_assoc]

/-- The placed-copy membership disjunction using the existing compact parent predicates. -/
theorem required_inH_iff (z : GInt) : z ∈ evenBoundaryPiece [Digit.two,Digit.two,Digit.three] ↔
    InH (⟨2,3⟩ : Fraction) (z - (7,5)) ∨ InH (⟨2,3⟩ : Fraction) (z - (-10,12)) ∨
    InH (⟨5,7⟩ : Fraction) z ∨ InH (⟨5,7⟩ : Fraction) (z - (-8,0)) ∨
    InH (⟨5,7⟩ : Fraction) (z - (5,9)) ∨ InH (⟨5,7⟩ : Fraction) (z - (-3,9)) := by
  rw [required_iff]
  simp only [odd_parent_iff,even_parent_iff]

end FLatticePaper.Tiles.Even223PlacedMembership
