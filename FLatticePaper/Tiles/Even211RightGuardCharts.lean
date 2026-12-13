import FLatticePaper.Tiles.Even211QPlusRequired

/-! Two checked near-ladder charts for the right guard corners at word 211. -/
namespace FLatticePaper.Tiles.Even211RightGuardCharts
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard SurgicalDict Even211LeftGuardLocal Even211LeftGuardPlacement

/-- The second near-ladder component of the actual even parent. -/
def rightCopy : Finset GInt := shift (nladderN 4) (-2,10)

/-- The lower part of the x=−3 corner column lies in the checked shifted copy. -/
theorem negative_three_low (y : ℤ) (hy : 12 ≤ y ∧ y ≤ 15) :
    ((-3,y) : GInt) ∈ localCopy := by
  rw [localCopy,mem_shift]
  change (((-3,y) : GInt) - ((-8,10) : GInt)) ∈ shift (nladderF 4) (0,-1)
  rw [mem_shift,mem_nladderF (by norm_num)]
  simp only [Prod.mk_sub_mk]
  omega

/-- The second copy covers the x=−2 column and the upper x=−3 column. -/
theorem second_chart (x y : ℤ) (hx : x = -2 ∨ (x = -3 ∧ 15 ≤ y))
    (hy : 12 ≤ y ∧ y ≤ 18) : (x,y) ∈ rightCopy := by
  rw [rightCopy,mem_shift]
  change ((x,y) - ((-2,10) : GInt)) ∈ shift (nladderF 4) (0,-1)
  rw [mem_shift,mem_nladderF (by norm_num)]
  simp only [Prod.mk_sub_mk]
  omega

/-- The actual even parent contains its second near-ladder component. -/
theorem rightCopy_in_parent : rightCopy ⊆ (stateAt [Digit.two,Digit.one,Digit.one]).tEven := by
  intro z hz
  change z ∈ evenChildB true (nstairN 5) (nladderN 4) ⟨2,3⟩ ⟨3,5⟩
  simp only [evenChildB,Finset.mem_union]
  have h : z ∈ shift (nladderN 4) (texV2 ⟨2,3⟩ + texV2 ⟨2,3⟩) := hz
  tauto

/-- The second component is inside the actual first doubled even-parent copy. -/
theorem rightCopy_in_qPlus : rightCopy ⊆ qPlus := by
  intro z hz
  rw [qPlus_chart]
  apply mem_shift.mpr
  simp only [sub_zero,doubled,Finset.mem_union]
  exact Or.inl (rightCopy_in_parent hz)

/-- All fourteen right-guard corners lie in the actual placed qPlus copy. -/
theorem corner_columns_in_qPlus (x y : ℤ) (hx : x = -3 ∨ x = -2)
    (hy : 12 ≤ y ∧ y ≤ 18) : (x,y) ∈ qPlus := by
  rcases hx with rfl | rfl
  · by_cases h : y ≤ 15
    · exact local_copy_in_qPlus (negative_three_low y ⟨hy.1,h⟩)
    · exact rightCopy_in_qPlus (second_chart (-3) y (Or.inr ⟨rfl,by omega⟩) hy)
  · exact rightCopy_in_qPlus (second_chart (-2) y (Or.inl rfl) hy)

end FLatticePaper.Tiles.Even211RightGuardCharts
