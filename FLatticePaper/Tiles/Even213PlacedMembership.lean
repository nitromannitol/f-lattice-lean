import FLatticePaper.Tiles.Even213TightCoverage
import FLatticePaper.Tiles.SubOddCopy
import FLatticePaper.Tiles.SubEvenCopy

/-! Exact placed-parent membership chart for the even [two,one,three] boundary. -/
namespace FLatticePaper.Tiles.Even213PlacedMembership
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteInduction SurgicalAltTiles SurgicalDict AlternateBoundaryIntersection

def oddParent : Tile := (stateAt [Digit.two,Digit.one,Digit.three]).tOdd
def evenParent : Tile := (stateAt [Digit.two,Digit.one,Digit.three]).tEven

theorem parent_registers : (parentsAt [Digit.two,Digit.one,Digit.three]).odd = ⟨2,3⟩ ∧
    (parentsAt [Digit.two,Digit.one,Digit.three]).even = ⟨7,11⟩ ∧
    phase [Digit.two,Digit.one,Digit.three] = 1 := by
  exact ⟨rfl,rfl,rfl⟩

theorem parent_words : oddParent = oddTile [Digit.two] ∧
    evenParent = evenTile [Digit.two,Digit.one] := by
  constructor
  · change (stateAt (([Digit.two] ++ [Digit.one]) ++ [Digit.three])).tOdd = oddTile [Digit.two]
    rw [tOdd_snoc_three,tOdd_snoc_one]
  · change (stateAt ([Digit.two,Digit.one] ++ [Digit.three])).tEven = evenTile [Digit.two,Digit.one]
    rw [tEven_snoc_three]

theorem odd_parent_iff (z : GInt) : z ∈ oddParent ↔ InH (⟨2,3⟩ : Fraction) z := by
  rw [parent_words.1]
  exact SubOddCopy.mem_oddTile_iff [Digit.two] z

theorem even_parent_iff (z : GInt) : z ∈ evenParent ↔ InH (⟨7,11⟩ : Fraction) z := by
  rw [parent_words.2]
  exact SubEvenCopy.mem_evenTile_iff [Digit.two,Digit.one] z

/-- Both printed alternate doubling shifts in the actual phase. -/
theorem doubling_shifts :
    altShifts (phase [Digit.two,Digit.one,Digit.three] == 1)
      (texV2 (parentsAt [Digit.two,Digit.one,Digit.three]).odd)
      (texV1Even (parentsAt [Digit.two,Digit.one,Digit.three]).even) =
        ((-12,-2),(10,12)) := by
  rfl

/-- The actual two plain odd copies and two doubled even copies. -/
theorem parent_families :
    altEvenPFam [Digit.two,Digit.one,Digit.three] =
      [shift oddParent 0, shift oddParent (17,37)] ∧
    altEvenQFam [Digit.two,Digit.one,Digit.three] =
      [shift (doubled evenParent (10,12)) (6,4),
       shift (doubled evenParent (10,12)) (-1,5)] := by
  exact ⟨rfl,rfl⟩

set_option maxRecDepth 8192 in
/-- Exact membership in the actual required piece, with all six literal placements. -/
theorem required_iff (z : GInt) : z ∈ evenBoundaryPiece [Digit.two,Digit.one,Digit.three] ↔
    z ∈ oddParent ∨ z - (17,37) ∈ oddParent ∨
    z - (6,4) ∈ evenParent ∨ z - (16,16) ∈ evenParent ∨
    z - (-1,5) ∈ evenParent ∨ z - (9,17) ∈ evenParent := by
  change z ∈ tileUnion (altEvenPFam [Digit.two,Digit.one,Digit.three] ++
    altEvenQFam [Digit.two,Digit.one,Digit.three]) ↔ _
  rw [parent_families.1,parent_families.2]
  have h0 : z - (6,4) - (10,12) = z - (16,16) := by
    ext <;> simp only [Prod.fst_sub,Prod.snd_sub] <;> omega
  have h1 : z - (-1,5) - (10,12) = z - (9,17) := by
    ext <;> simp only [Prod.fst_sub,Prod.snd_sub] <;> omega
  simp only [tileUnion,List.cons_append,List.nil_append,List.foldr_cons,List.foldr_nil,
    Finset.union_empty,Finset.mem_union,mem_shift,doubled,sub_zero,h0,h1,or_assoc]

/-- The placed-copy membership disjunction using the existing compact parent predicates. -/
theorem required_inH_iff (z : GInt) : z ∈ evenBoundaryPiece [Digit.two,Digit.one,Digit.three] ↔
    InH (⟨2,3⟩ : Fraction) z ∨ InH (⟨2,3⟩ : Fraction) (z - (17,37)) ∨
    InH (⟨7,11⟩ : Fraction) (z - (6,4)) ∨ InH (⟨7,11⟩ : Fraction) (z - (16,16)) ∨
    InH (⟨7,11⟩ : Fraction) (z - (-1,5)) ∨ InH (⟨7,11⟩ : Fraction) (z - (9,17)) := by
  rw [required_iff]
  simp only [odd_parent_iff,even_parent_iff]

end FLatticePaper.Tiles.Even213PlacedMembership
