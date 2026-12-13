import FLatticePaper.Tiles.StackedStripRotation
import FLatticePaper.Tiles.StackedFormD

/-! # Opposite grade strips and their exact transports -/

namespace FLatticePaper.Tiles.PairedGradeStrips

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings MixedCompatEdges MixedCompatGeneral MixedCompatWalks
open StackedStripRotation

/-- The two local mixed sites lie on opposite grade strips. -/
def Paired (u v : Word) (x y : Site) : Prop :=
  ∃ s, OS u s x ∧ ES v (opposite s) y

/-- Opposite grade strips supply the two actual strands. -/
theorem stacked_of_paired {u v : Word} {x y : Site} (h : Paired u v x y) :
    StackedFormD.StackedAt u v x y := by
  obtain ⟨s, hp, hq⟩ := h
  cases s
  · exact Or.inl ⟨MixedStripStrands.strand0_odd u x hp, MixedStripStrands.strand2_even v y hq⟩
  · exact Or.inr (Or.inl ⟨MixedStripStrands.strand2_odd u x hp,
      MixedStripStrands.strand0_even v y hq⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨MixedVerticalStrands.strand3_odd u x hp,
      MixedVerticalStrands.strand1_even v y hq⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨MixedVerticalStrands.strand1_odd u x hp,
      MixedVerticalStrands.strand3_even v y hq⟩))

private theorem side_halfTurn (A B : Site → Prop) (X Y : Site) (s : Side) (z : Site)
    (h : onSide A B X Y s z) :
    onSide A B X Y (opposite s) (D X Y - z) := by
  have hz : D X Y - (D X Y - z) = z := by abel
  cases s
  · change A (D X Y - (D X Y - z))
    rw [hz]
    exact h
  · exact h
  · change ∃ y, B y ∧ D X Y - (D X Y - z) = mulI y + (X - (0, 1))
    rw [hz]
    exact h
  · exact h

/-- The actual parent half-turns preserve the opposite-strip property. -/
theorem paired_halfTurn {u v : Word} {x y : Site} (h : Paired u v x y) :
    Paired u v (halfTurn (oddTile u) x) (halfTurn (evenTile v) y) := by
  obtain ⟨s, hp, hq⟩ := h
  rw [MixedStripStrands.halfTurn_odd, MixedStripStrands.halfTurn_even]
  exact ⟨opposite s, side_halfTurn _ _ _ _ _ _ hp, side_halfTurn _ _ _ _ _ _ hq⟩

/-- The quarter turn exchanges the registers and preserves the opposite-strip property. -/
theorem paired_rotate {u v : Word} {x y : Site} (h : Paired u v x y) :
    Paired (swapW v) (swapW u) (turnSite (fracEven v) y) (turnSite (fracOdd u) x) := by
  obtain ⟨s, hp, hq⟩ := h
  have he : opposite (turnSide (opposite s)) = turnSide s := by cases s <;> rfl
  refine ⟨turnSide (opposite s), even_strip_rotate v (opposite s) y hq, ?_⟩
  rw [he]
  exact odd_strip_rotate u s x hp

end FLatticePaper.Tiles.PairedGradeStrips
