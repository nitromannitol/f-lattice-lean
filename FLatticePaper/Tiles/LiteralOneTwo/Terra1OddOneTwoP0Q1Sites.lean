import FLatticePaper.Tiles.LiteralOneTwo.Terra1OddOneTwoOrderedDispatcher
import FLatticePaper.Tiles.ClosedPathExcluded

set_option maxRecDepth 8192
namespace FLatticePaper.Tiles.Terra1OddOneTwoP0Q1Sites
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SurgicalWeak SiteStrings SiteInduction ChildGlue

abbrev node : Word := [Digit.one, Digit.two]
abbrev a : Site := (oddP node).getD 0 0
abbrev b : Site := (oddQ node).getD 1 0

theorem placements : a = (0,0) ∧ b = (13,5) :=
  ⟨Terra1OddOneTwoRemainingPhysical.p0, Terra1OddOneTwoRemainingPhysical.q1⟩

/-- Separate bounds for all sites of the two actual placed parents. -/
theorem site_x_bounds :
    (∀ z ∈ shiftS (tOddSet [Digit.one]) a, z.1 ≤ 10) ∧
    (∀ z ∈ shiftS (tEvenSet []) b, 12 ≤ z.1) := by
  constructor
  · intro z hz
    have h := (ClosedPathExcluded.box_shift_odd [Digit.one] a z hz).2.1
    have hf : fracOdd [Digit.one] = ⟨2,5⟩ := by decide +kernel
    rw [hf, placements.1] at h
    norm_num [Prod.fst_sub] at h
    exact h
  · intro z hz
    have h := (ClosedPathExcluded.box_shift_even [] b z hz).1
    have hf : fracEven [] = ⟨1,3⟩ := by decide +kernel
    rw [hf, placements.2] at h
    norm_num [Prod.fst_sub] at h
    omega

/-- The entire placed site intersection is empty. -/
theorem full_sites :
    shiftS (tOddSet [Digit.one]) a ∩ shiftS (tEvenSet []) b = ∅ := by
  apply Set.Subset.antisymm
  · rintro z ⟨ho, he⟩
    have hp := site_x_bounds.1 z ho
    have hq := site_x_bounds.2 z he
    exfalso
    omega
  · exact Set.empty_subset _

/-- The previously checked physical row is empty in each direction. -/
theorem physical_lists_empty :
    Terra1OddOneTwoPhysicalDispatcher.oddBlock 0 1 = [] ∧
    Terra1OddOneTwoPhysicalDispatcher.evenBlock 0 1 = [] :=
  ⟨Terra1OddOneTwoPhysicalDispatcher.empty_rows.1,
    Terra1OddOneTwoPhysicalDispatcher.empty_rows.2.2.1⟩
end FLatticePaper.Tiles.Terra1OddOneTwoP0Q1Sites
