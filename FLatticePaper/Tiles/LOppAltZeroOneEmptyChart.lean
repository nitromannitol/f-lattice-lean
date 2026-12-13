import FLatticePaper.Tiles.LOppAltZeroOneEmptyFrame

/-! # The empty-base exit-one overlap

The two head copies and six standard copies are expressed in the base
near-stair and stair charts.
-/

namespace FLatticePaper.Tiles.LOppAltZeroOneEmptyChart

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard

/-- The odd base near-stair in its placed coordinates. -/
def oddChart (z : Site) : Prop := z + ((0, 1) : Site) ∈ nstairF 3

/-- The even base stair. -/
def evenChart (z : Site) : Prop := z ∈ stairF 3

/-- The alternate odd base near-stair in its placed coordinates. -/
def headChart (z : Site) : Prop := z + ((0, 1) : Site) ∈ paperNearStairAltTile 3

/-- The six standard base copies in the opposite tile. -/
def oppositeChart (z : Site) : Prop :=
  oddChart (z - (-1, 3)) ∨ oddChart (z - (-2, 6)) ∨
    oddChart (z - (0, 8)) ∨ oddChart (z - (-1, 11)) ∨
    evenChart (z - (3, 5)) ∨ evenChart (z - (-3, 9))

/-- The positive stem, bridge, and two heads. -/
def correctionChart (z : Site) : Prop :=
  oddChart (z - (4, 2)) ∨ evenChart (z - (8, 4)) ∨
    headChart (z - (6, 6)) ∨ headChart (z - (5, 9))

set_option maxHeartbeats 400000 in
/-- The full chart overlap is covered by the selected even copy and the
single odd-copy contact with the added head. -/
theorem overlap_cover (z : Site) (hL : correctionChart z) (hP : oppositeChart z) :
    (evenChart (z - (3, 5)) ∧
      (oddChart (z - (4, 2)) ∨ headChart (z - (6, 6)) ∨ headChart (z - (5, 9)))) ∨
      (oddChart (z - (0, 8)) ∧ headChart (z - (5, 9))) := by
  rcases z with ⟨x, y⟩
  unfold correctionChart at hL
  unfold oppositeChart at hP
  rcases hL with hL | hL | hL | hL <;>
    rcases hP with hP | hP | hP | hP | hP | hP
  all_goals first
    | exact Or.inl ⟨hP, Or.inl hL⟩
    | exact Or.inl ⟨hP, Or.inr (Or.inl hL)⟩
    | exact Or.inl ⟨hP, Or.inr (Or.inr hL)⟩
    | exact Or.inr ⟨hP, hL⟩
    | exfalso
      simp only [oddChart, evenChart, headChart, Prod.mk_sub_mk, Prod.mk_add_mk,
        mem_nstairF (d := 3) (by norm_num), mem_stairF (d := 3) (by norm_num),
        EvenPlusPairs.mem_altTile_explicit] at hL hP
      omega

set_option maxHeartbeats 400000 in
/-- The added-head even overlap lies in the first head. -/
theorem added_even_in_first (z : Site) (hH : headChart (z - (5, 9)))
    (hQ : evenChart (z - (3, 5))) : headChart (z - (6, 6)) := by
  rcases z with ⟨x, y⟩
  simp only [headChart, evenChart, Prod.mk_sub_mk, Prod.mk_add_mk,
    mem_stairF (d := 3) (by norm_num), EvenPlusPairs.mem_altTile_explicit] at hH hQ ⊢
  omega

set_option maxHeartbeats 400000 in
/-- The added-head odd overlap is the single indicated point. -/
theorem added_odd_contact (z : Site) (hH : headChart (z - (5, 9)))
    (hR : oddChart (z - (0, 8))) : z = (4, 12) := by
  rcases z with ⟨x, y⟩
  simp only [headChart, oddChart, Prod.mk_sub_mk, Prod.mk_add_mk,
    mem_nstairF (d := 3) (by norm_num), EvenPlusPairs.mem_altTile_explicit,
    Prod.mk.injEq] at hH hR ⊢
  omega

/-- The three calibration points belong to the selected chart pieces. -/
theorem calibration_points :
    headChart (((5, 9) : Site) - (6, 6)) ∧
      headChart (((5, 9) : Site) - (5, 9)) ∧
      evenChart (((5, 9) : Site) - (3, 5)) ∧
      evenChart (((2, 8) : Site) - (3, 5)) ∧
      oddChart (((2, 8) : Site) - (0, 8)) ∧
      headChart (((4, 12) : Site) - (5, 9)) ∧
      oddChart (((4, 12) : Site) - (0, 8)) := by
  simp only [headChart, evenChart, oddChart, Prod.mk_sub_mk, Prod.mk_add_mk,
    mem_nstairF (d := 3) (by norm_num), mem_stairF (d := 3) (by norm_num),
    EvenPlusPairs.mem_altTile_explicit]
  norm_num

end FLatticePaper.Tiles.LOppAltZeroOneEmptyChart
