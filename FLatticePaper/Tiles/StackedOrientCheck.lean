import FLatticePaper.Tiles.StackedOfFacing

/-! # Why the stacked-string statement is restricted to the horizontal orientation (a check)

The statement `StackedOfFacingStatement` fixes the orientation to horizontal. The version quantifying over both orientations
fails: for `b = q q q p` and the vertical orientation, the site `x = (3, 2)` lies on the boundary path `B(b)` and on
`D(b) + (0,1)`, but it is not in the vertical stacked string `stackedSites .vertical b`. The same site lies in the horizontal
stacked string (it is the `(1,0)` offset of the enlarged one-tile at position `(2,2)`). -/

namespace FLatticePaper.Tiles.StackedOrientCheck

open FLatticePaper.Tiles FLatticePaper.Tiles.StackedOfFacing

/-- The statement with both orientations quantified (the form that was restricted). -/
def StackedOfFacingAllOrientations : Prop :=
  ∀ (o : Orientation) (b : BinaryWord), b ≠ [] → b.head? = some Letter.q → b.getLast? = some Letter.p →
    ∀ x : Site, x ∈ walkSites (StackedPaths.Bp b) → x - (0, 1) ∈ walkSites (StackedPaths.Dp b) → x ∈ stackedSites o b

theorem walk_hyp_qqqp :
    (3, 2) ∈ walkSites (StackedPaths.Bp [Letter.q, Letter.q, Letter.q, Letter.p]) ∧
      ((3, 2) : ℤ × ℤ) - (0, 1) ∈ walkSites (StackedPaths.Dp [Letter.q, Letter.q, Letter.q, Letter.p]) := by
  constructor
  · simp only [walkSites, Set.mem_setOf_eq]
    decide
  · simp only [walkSites, Set.mem_setOf_eq]
    decide

theorem vertical_site_missing :
    ((3, 2) : ℤ × ℤ) ∉ stackedSites Orientation.vertical [Letter.q, Letter.q, Letter.q, Letter.p] := by
  unfold stackedSites
  decide

theorem horizontal_site_present :
    ((3, 2) : ℤ × ℤ) ∈ stackedSites Orientation.horizontal [Letter.q, Letter.q, Letter.q, Letter.p] := by
  unfold stackedSites
  decide

/-- The both-orientation statement is false. -/
theorem not_stackedOfFacing_allOrientations : ¬ StackedOfFacingAllOrientations := by
  intro h
  exact vertical_site_missing
    (h Orientation.vertical [Letter.q, Letter.q, Letter.q, Letter.p] (by simp) rfl rfl (3, 2)
      walk_hyp_qqqp.1 walk_hyp_qqqp.2)

end FLatticePaper.Tiles.StackedOrientCheck
