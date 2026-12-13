import FLatticePaper.Tiles.Even113TightNonempty

/-! The exact six-parent-copy chart for even [one,one,three]. -/
namespace FLatticePaper.Tiles.Even113PlacedMembership
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard SurgicalAltTiles SurgicalDict AlternateBoundaryIntersection Even113TightReconstruction

/-- Actual standard parent registers, kept opaque in the membership chart. -/
def oddParent : Tile := (stateAt [Digit.one,Digit.one,Digit.three]).tOdd
def evenParent : Tile := (stateAt [Digit.one,Digit.one,Digit.three]).tEven

/-- The actual Farey parents and phase at the given word. -/
theorem registers : (parentsAt [Digit.one,Digit.one,Digit.three]).odd = ⟨2,5⟩ ∧
    (parentsAt [Digit.one,Digit.one,Digit.three]).even = ⟨7,17⟩ ∧
    phase [Digit.one,Digit.one,Digit.three] = 0 := by
  exact ⟨rfl,rfl,rfl⟩

/-- The actual q-doubling vector from the phase-zero placement table. -/
theorem shiftQ :
    (altShifts (phase [Digit.one,Digit.one,Digit.three] == 1)
      (texV2 (parentsAt [Digit.one,Digit.one,Digit.three]).odd)
      (texV1Even (parentsAt [Digit.one,Digit.one,Digit.three]).even)).2 = (-20,0) := by
  rfl

/-- The two actual placed odd-parent copies. -/
theorem odd_family : altEvenPFam [Digit.one,Digit.one,Digit.three] =
    [shift oddParent (17,7), shift oddParent (-30,24)] := by
  rfl

/-- The two actual placed doubled even-parent copies and the exact doubling shift. -/
theorem even_family : altEvenQFam [Digit.one,Digit.one,Digit.three] =
    [shift (doubled evenParent (-20,0)) 0, shift (doubled evenParent (-20,0)) (7,11)] := by
  rfl

/-- The first placed odd copy is the earlier checked vertex carrier. -/
theorem first_is_pPlus : (altEvenPFam [Digit.one,Digit.one,Digit.three]).getD 0 ∅ =
    Even113TightNonempty.pPlus := Even113TightNonempty.pPlus_actual

set_option maxRecDepth 8192 in
/-- Exact site membership in the literal required boundary, without reducing that finset. -/
theorem required_iff (z : GInt) : z ∈ required ↔
    z - (17,7) ∈ oddParent ∨ z - (-30,24) ∈ oddParent ∨
    z ∈ evenParent ∨ z - (-20,0) ∈ evenParent ∨
    z - (7,11) ∈ evenParent ∨ z - (-13,11) ∈ evenParent := by
  change z ∈ tileUnion (altEvenPFam [Digit.one,Digit.one,Digit.three] ++
    altEvenQFam [Digit.one,Digit.one,Digit.three]) ↔ _
  rw [odd_family,even_family]
  have h : z - (7,11) - (-20,0) = z - (-13,11) := by
    ext <;> simp
    ring
  simp only [tileUnion,List.cons_append,List.nil_append,List.foldr_cons,List.foldr_nil,
    Finset.union_empty,Finset.mem_union,mem_shift,doubled,sub_zero,h,or_assoc]

end FLatticePaper.Tiles.Even113PlacedMembership
