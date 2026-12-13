import FLatticePaper.Tiles.Even211PlacedFamilies

/-! Pointwise charts for the actual even [two,one,one] required-copy union. -/
namespace FLatticePaper.Tiles.Even211RequiredMembershipChart
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard SurgicalAltTiles SurgicalDict AlternateBoundaryIntersection
open AlternateEvenTwoOneOneCoverCondition Even211PlacedFamilies

/-- Pointwise odd-parent membership in its six actual near-ladder/near-stair components. -/
theorem odd_parent_iff (z : GInt) : z ∈ oddParent ↔
    z - (6,4) ∈ nladderN 4 ∨ z - (11,7) ∈ nladderN 4 ∨
    z - (-1,5) ∈ nladderN 4 ∨ z - (4,8) ∈ nladderN 4 ∨
    z ∈ nstairN 5 ∨ z - (8,14) ∈ nstairN 5 := by
  rw [parent_decompositions.1]
  simp only [oddChildB,Finset.mem_union,mem_shift,texV1Odd,texV1Even,texV2,Prod.mk_add_mk,or_assoc]
  all_goals norm_num

/-- Pointwise even-parent membership in its six actual near-ladder/near-stair components. -/
theorem even_parent_iff (z : GInt) : z ∈ evenParent ↔
    z - (6,4) ∈ nladderN 4 ∨ z - (-2,10) ∈ nladderN 4 ∨
    z ∈ nstairN 5 ∨ z - (-1,5) ∈ nstairN 5 ∨
    z - (3,11) ∈ nstairN 5 ∨ z - (2,16) ∈ nstairN 5 := by
  rw [parent_decompositions.2]
  simp only [evenChildB,Finset.mem_union,mem_shift,texV1Odd,texV1Even,texV2,Prod.mk_add_mk,or_assoc]
  all_goals norm_num

/-- Membership in the actual required union is exactly this six-copy disjunction. -/
theorem required_iff (z : GInt) : z ∈ required ↔
    z - (11,7) ∈ oddParent ∨ z - (-18,24) ∈ oddParent ∨
    z ∈ evenParent ∨ z - (-14,6) ∈ evenParent ∨
    z - (13,23) ∈ evenParent ∨ z - (-1,29) ∈ evenParent := by
  change z ∈ tileUnion (altEvenPFam [Digit.two,Digit.one,Digit.one] ++
    altEvenQFam [Digit.two,Digit.one,Digit.one]) ↔ _
  rw [odd_family,even_family]
  have h : z - (13,23) - (-14,6) = z - (-1,29) := by
    ext <;> simp <;> ring
  simp only [tileUnion,List.cons_append,List.nil_append,List.foldr_cons,List.foldr_nil,
    Finset.union_empty,Finset.mem_union,mem_shift,doubled,sub_zero,h,or_assoc]

end FLatticePaper.Tiles.Even211RequiredMembershipChart
