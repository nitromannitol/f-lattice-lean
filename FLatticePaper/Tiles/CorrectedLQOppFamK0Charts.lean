import FLatticePaper.Tiles.CorrectedLQOppFamK0

/-! # Placed chart comparisons for the short pure-two opposite overlap

On each overlap the affine difference cancels the variation of the base
odometer values.  Both comparisons use the bottom of the head segment as their
reference site.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppFamK0Charts

open FLatticePaper.Construction FLatticePaper.Tiles.Standard FLatticePaper.Tiles.CorrectedLQOppFamK0

/-- The placed stem and opposite ladder have constant difference on the
horizontal overlap. -/
theorem stem_comparison (m t : ℤ) (hm : 0 ≤ m) (ht : 0 ≤ t) (ht' : t ≤ 2) :
    let d := 2 * m + 3
    paperNearStairValue d (d - 1 + t, 2 * d - 1) -
        (paperNearLadderValue (d + 1) (t, 1) + (m + 1) * (d + t) + (-m - 2) * (2 * d - 1)) =
      paperNearStairValue d (d - 1, 2 * d - 1) -
        (paperNearLadderValue (d + 1) (0, 1) + (m + 1) * d + (-m - 2) * (2 * d - 1)) := by
  dsimp only
  have hs := stem_chart_difference m t hm ht ht'
  have hq := ladder_bottom_value (2 * m + 3) t (by omega) ht ht'
  have hq0 := ladder_bottom_value (2 * m + 3) 0 (by omega) (by omega) (by omega)
  rw [hs, hq, hq0]
  ring

/-- The placed first head and opposite ladder have constant difference on the
vertical overlap. -/
theorem head_comparison (m t : ℤ) (hm : 0 ≤ m) (ht : 0 ≤ t) (ht' : t ≤ 2 * m + 2) :
    let d := 2 * m + 3
    (paperNearStairAltValue d (d, 2 * d - 2 + t) + d - (2 * d - 1 + t)) -
        (paperNearLadderValue (d + 1) (0, t + 1) + (m + 1) * d + (-m - 2) * (2 * d - 1 + t)) =
      (paperNearStairAltValue d (d, 2 * d - 2) + d - (2 * d - 1)) -
        (paperNearLadderValue (d + 1) (0, 1) + (m + 1) * d + (-m - 2) * (2 * d - 1)) := by
  dsimp only
  have h := head_chart_difference m t hm ht ht'
  have h0 := head_chart_difference m 0 hm (by omega) (by omega)
  simp only [add_zero, zero_add] at h0
  have hd : 2 * m + 3 + 1 = 2 * m + 4 := by ring
  rw [hd]
  linear_combination h - h0


/-- The stem comparison at any point in the geometric overlap. -/
theorem stem_comparison_of_mem (m x y : ℤ) (hm : 0 ≤ m)
    (hs : (x - 1, y) ∈ nstairF (2 * m + 3))
    (hq : (x - (2 * m + 3), y - 2 * (2 * m + 3) + 2) ∈ nladderF (2 * m + 3 + 1)) :
    let d := 2 * m + 3
    paperNearStairValue d (x - 1, y) -
        (paperNearLadderValue (d + 1) (x - d, y - 2 * d + 2) + (m + 1) * x + (-m - 2) * y) =
      paperNearStairValue d (d - 1, 2 * d - 1) -
        (paperNearLadderValue (d + 1) (0, 1) + (m + 1) * d + (-m - 2) * (2 * d - 1)) := by
  dsimp only
  have ⟨hy, hx, hx'⟩ := stem_overlap (2 * m + 3) x y (by omega) hs hq
  subst y
  obtain ⟨t, ht, ht', rfl⟩ : ∃ t, 0 ≤ t ∧ t ≤ 2 ∧ x = 2 * m + 3 + t :=
    ⟨x - (2 * m + 3), by omega, by omega, by omega⟩
  have h := stem_comparison m t hm ht ht'
  dsimp only at h
  ring_nf at h ⊢
  exact h

/-- The first-head comparison at any point in the geometric overlap. -/
theorem head_comparison_of_mem (m x y : ℤ) (hm : 0 ≤ m)
    (hh : (x, y - 1) ∈ paperNearStairAltTile (2 * m + 3))
    (hq : (x - (2 * m + 3), y - 2 * (2 * m + 3) + 2) ∈ nladderF (2 * m + 3 + 1)) :
    let d := 2 * m + 3
    (paperNearStairAltValue d (x, y - 1) + x - y) -
        (paperNearLadderValue (d + 1) (x - d, y - 2 * d + 2) + (m + 1) * x + (-m - 2) * y) =
      (paperNearStairAltValue d (d, 2 * d - 2) + d - (2 * d - 1)) -
        (paperNearLadderValue (d + 1) (0, 1) + (m + 1) * d + (-m - 2) * (2 * d - 1)) := by
  dsimp only
  have ⟨hx, hy, hy'⟩ := head_overlap (2 * m + 3) x y (by omega) hh hq
  subst x
  obtain ⟨t, ht, ht', rfl⟩ : ∃ t, 0 ≤ t ∧ t ≤ 2 * m + 2 ∧ y = 2 * (2 * m + 3) - 1 + t :=
    ⟨y - (2 * (2 * m + 3) - 1), by omega, by omega, by omega⟩
  have h := head_comparison m t hm ht ht'
  dsimp only at h
  ring_nf at h ⊢
  exact h

end FLatticePaper.Tiles.CorrectedLQOppFamK0Charts
