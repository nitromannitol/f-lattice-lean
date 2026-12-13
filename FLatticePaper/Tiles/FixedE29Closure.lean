import FLatticePaper.Tiles.FixedTwoExits

/-! # A fixed pair of strands for each mixed interface -/

namespace FLatticePaper.Tiles.FixedE29Closure

open FLatticePaper.Farey FLatticePaper.Construction
open Standard SurgicalWeak SiteInduction FixedDispatch

private theorem three_one (k : ℕ) :
    FixedStandard (List.replicate (k + 1) Digit.three ++ [Digit.one]) := by
  constructor
  · intro u v hr _ _ a ha b hb
    change regsAt (ThreeOneHorizontal.exitWord k) = (some u, some v) at hr
    rw [ThreeOneHorizontal.registers_exit] at hr
    simp only [Prod.mk.injEq, Option.some.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨side, hside⟩ := FixedThreeOdd.First.fixed_grade k a ha b hb
    apply FixedThreeEven.fixedSites_of_grade _ _ _ _ side
    intro z hp hq
    exact hside z (by simpa only [← coe_shift, Finset.mem_coe] using hp)
      (by simpa only [← coe_shift, Finset.mem_coe] using hq)
  · intro u v hr _ _ a ha b hb
    exact FixedThreeEven.first_exit_registers k u v hr a ha b hb

private theorem three_two (k : ℕ) :
    FixedStandard (List.replicate (k + 1) Digit.three ++ [Digit.two]) := by
  constructor
  · intro u v hr _ _ a ha b hb
    change regsAt (ThreeTwoEven.exitWord k) = (some u, some v) at hr
    rw [ThreeTwoEven.registers_exit] at hr
    simp only [Prod.mk.injEq, Option.some.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨side, hside⟩ := FixedThreeOdd.Second.fixed_grade k a ha b hb
    apply FixedThreeEven.fixedSites_of_grade _ _ _ _ side
    intro z hp hq
    exact hside z (by simpa only [← coe_shift, Finset.mem_coe] using hp)
      (by simpa only [← coe_shift, Finset.mem_coe] using hq)
  · intro u v hr _ _ a ha b hb
    exact FixedThreeEven.second_exit_registers k u v hr a ha b hb

/-- Each mixed pair of the actual standard children has fixed opposite strands at all its common sites. -/
theorem standard_all : ∀ w : Word, FixedStandard w :=
  FixedDispatch.standard_all three_one three_two FixedTwoExits.two_one FixedTwoExits.two_three

/-- Each mixed standard-piece pair of the actual alternates has fixed opposite strands at all its common sites. -/
theorem alternate_all : ∀ w : Word, FixedAlternate w :=
  FixedDispatch.alternate_all standard_all

end FLatticePaper.Tiles.FixedE29Closure
