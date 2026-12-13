import FLatticePaper.Tiles.Even211QPlusRequired

/-! A compact actual parent-copy chart for the bottom rows at word 211. -/
namespace FLatticePaper.Tiles.Even211BottomCopyChart
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard SurgicalDict Even211LeftGuardPlacement

/-- The unshifted near-stair is a component of the actual even parent. -/
theorem near_stair_in_parent : nstairN 5 ⊆ (stateAt [Digit.two,Digit.one,Digit.one]).tEven := by
  intro z hz
  change z ∈ evenChildB true (nstairN 5) (nladderN 4) ⟨2,3⟩ ⟨3,5⟩
  simp only [evenChildB,Finset.mem_union]
  tauto

/-- The same standard-parent component lies in the actual first doubled qPlus copy. -/
theorem near_stair_in_qPlus : nstairN 5 ⊆ qPlus := by
  intro z hz
  rw [qPlus_chart]
  apply mem_shift.mpr
  simp only [sub_zero,doubled,Finset.mem_union]
  exact Or.inl (near_stair_in_parent hz)

/-- A compact local chart covering all corners needed by the first three cell rows. -/
theorem near_stair_lower_site (x y : ℤ) (hx : 0 ≤ x ∧ x ≤ y + 2)
    (hy : 0 ≤ y ∧ y ≤ 3) : (x,y) ∈ nstairN 5 := by
  change (x,y) ∈ shift (nstairF 5) (0,-1)
  rw [mem_shift,mem_nstairF (by norm_num)]
  simp only [Prod.mk_sub_mk]
  omega

end FLatticePaper.Tiles.Even211BottomCopyChart
