import FLatticePaper.Tiles.Even211QPlusRequired

/-! Literal placed standard-parent families at the even [two,one,one] boundary. -/
namespace FLatticePaper.Tiles.Even211PlacedFamilies
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard SurgicalAltTiles SurgicalDict Even211LeftGuardPlacement

/-- The two actual standard parent tiles, kept opaque in the outer chart. -/
def oddParent : Tile := (stateAt [Digit.two,Digit.one,Digit.one]).tOdd
def evenParent : Tile := (stateAt [Digit.two,Digit.one,Digit.one]).tEven

/-- The two plain odd-parent placements in the actual even boundary family. -/
theorem odd_family : altEvenPFam [Digit.two,Digit.one,Digit.one] =
    [shift oddParent (11,7),shift oddParent (-18,24)] := by
  rfl

/-- The two doubled even-parent placements, with their actual doubling shift. -/
theorem even_family : altEvenQFam [Digit.two,Digit.one,Digit.one] =
    [shift (doubled evenParent (-14,6)) 0,shift (doubled evenParent (-14,6)) (13,23)] := by
  rfl

/-- The first doubled member is exactly the previously checked qPlus. -/
theorem first_even_is_qPlus :
    (altEvenQFam [Digit.two,Digit.one,Digit.one]).getD 0 ∅ = qPlus := rfl

/-- The parents are exactly the two standard children at the preceding word. -/
theorem parent_decompositions :
    oddParent = oddChildB true (nstairN 5) (nladderN 4) ⟨2,3⟩ ⟨3,5⟩ ∧
    evenParent = evenChildB true (nstairN 5) (nladderN 4) ⟨2,3⟩ ⟨3,5⟩ := by
  exact ⟨rfl,rfl⟩

end FLatticePaper.Tiles.Even211PlacedFamilies
