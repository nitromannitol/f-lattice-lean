import FLatticePaper.Tiles.Even211LeftGuardLocal

/-! The actual first doubled even-parent placement containing the left local chart. -/
namespace FLatticePaper.Tiles.Even211LeftGuardPlacement
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard SurgicalAltTiles SurgicalDict Even211LeftGuardLocal

/-- The literal first placed even-parent family member at [two,one,one]. -/
def qPlus : Finset GInt := (altEvenQFam [Digit.two,Digit.one,Digit.one]).getD 0 ∅

/-- The even parent contains its near-ladder component at (6,4). -/
theorem parent_contains_ladder : shift (nladderN 4) (6,4) ⊆
    (stateAt [Digit.two,Digit.one,Digit.one]).tEven := by
  intro z hz
  change z ∈ evenChildB true (nstairN 5) (nladderN 4) ⟨2,3⟩ ⟨3,5⟩
  simp only [evenChildB,Finset.mem_union]
  have h : z ∈ shift (nladderN 4) (texV1Odd ⟨2,3⟩) := hz
  tauto

/-- The actual phase-zero first even-parent copy doubles by (−14,6) at offset zero. -/
theorem qPlus_chart : qPlus = shift (doubled (stateAt [Digit.two,Digit.one,Digit.one]).tEven (-14,6)) 0 := by
  rfl

/-- The saved local near-ladder copy is contained in the actual qPlus placement. -/
theorem local_copy_in_qPlus : localCopy ⊆ qPlus := by
  intro z hz
  have hs : shift (shift (nladderN 4) (6,4)) (-14,6) ⊆
      shift (stateAt [Digit.two,Digit.one,Digit.one]).tEven (-14,6) := by
    exact Finset.image_subset_image parent_contains_ladder
  have hz' : z ∈ shift (shift (nladderN 4) (6,4)) (-14,6) := by
    rw [shift_shift]
    have h : ((6,4) : GInt) + (-14,6) = (-8,10) := by norm_num
    rw [h]
    exact hz
  rw [qPlus_chart]
  apply mem_shift.mpr
  simp only [sub_zero,doubled,Finset.mem_union]
  exact Or.inr (hs hz')

end FLatticePaper.Tiles.Even211LeftGuardPlacement
