import FLatticePaper.Tiles.Even211LeftGuardPlacement

/-! The actual first even-parent family member lies in the required union. -/
namespace FLatticePaper.Tiles.Even211QPlusRequired
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard SurgicalAltTiles AlternateBoundaryIntersection
open AlternateEvenTwoOneOneCoverCondition Even211LeftGuardPlacement

private theorem member_subset_tileUnion (ts : List Tile) (T : Tile) (ht : T ∈ ts) :
    T ⊆ tileUnion ts := by
  induction ts with
  | nil => simp at ht
  | cons a ts ih =>
    simp only [List.mem_cons] at ht
    change T ⊆ a ∪ tileUnion ts
    rcases ht with rfl | ht
    · exact Finset.subset_union_left
    · exact Finset.Subset.trans (ih ht) Finset.subset_union_right

/-- The getD-zero copy is a member of the actual even-parent family. -/
theorem qPlus_in_family : qPlus ∈ altEvenQFam [Digit.two,Digit.one,Digit.one] := by
  have hlen : 0 < (altEvenQFam [Digit.two,Digit.one,Digit.one]).length := by
    simp only [altEvenQFam,List.length_cons,List.length_nil]
    omega
  unfold qPlus
  rw [List.getD_eq_getElem _ _ hlen]
  exact List.getElem_mem _

/-- The first doubled even-parent family member lies in the required union. -/
theorem qPlus_subset_required : qPlus ⊆ required := by
  change qPlus ⊆ tileUnion (altEvenPFam [Digit.two,Digit.one,Digit.one] ++
    altEvenQFam [Digit.two,Digit.one,Digit.one])
  apply member_subset_tileUnion
  exact List.mem_append.mpr (Or.inr qPlus_in_family)

end FLatticePaper.Tiles.Even211QPlusRequired
