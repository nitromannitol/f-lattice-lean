import FLatticePaper.Tiles.EvenPlusPairs
import FLatticePaper.Tiles.HeadQRegion
import FLatticePaper.Tiles.LBaseHeads

/-! # The exit-one overlap in the pure-two charts

The four correction pieces and the six standard copies are written in the
normalized near-stair and near-ladder coordinates of the base register.
-/

namespace FLatticePaper.Tiles.LOppAltZeroOneTwosChart

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard

/-- The normalized odd base tile in its near-stair chart. -/
def oddChart (d : ℤ) (z : Site) : Prop :=
  z + ((0, 1) : Site) ∈ nstairF d

/-- The normalized even base tile in its near-ladder chart. -/
def evenChart (d : ℤ) (z : Site) : Prop :=
  z + ((0, 1) : Site) ∈ nladderF (d - 1)

/-- The normalized alternate odd base tile in its near-stair chart. -/
def headChart (d : ℤ) (z : Site) : Prop :=
  z + ((0, 1) : Site) ∈ paperNearStairAltTile d

/-- The six genuine standard copies after the exit and the opposite shift. -/
def oppositeChart (d : ℤ) (z : Site) : Prop :=
  oddChart d (z - (-1, d)) ∨ oddChart d (z - (-2, 2 * d)) ∨
    oddChart d (z - (d - 3, 4 * d - 4)) ∨ oddChart d (z - (d - 4, 5 * d - 4)) ∨
    evenChart d (z - (d, 2 * d - 1)) ∨ evenChart d (z - (-3, 3 * d))

/-- The positive stem, bridge, and two heads in the alternate frame. -/
def correctionChart (d : ℤ) (z : Site) : Prop :=
  oddChart d (z - (d + 1, d - 1)) ∨ evenChart d (z - (2 * d + 2, 2 * d - 2)) ∨
    headChart d (z - (2 * d, 3 * d - 3)) ∨ headChart d (z - (2 * d - 1, 4 * d - 3))

set_option maxHeartbeats 1200000 in
/-- The bridge misses the opposite copy, and every other overlap is covered
by the first even-register copy or by the indicated odd copy on head one. -/
theorem overlap_cover (d : ℤ) (hd : 5 ≤ d) (z : Site)
    (hL : correctionChart d z) (hP : oppositeChart d z) :
    (evenChart d (z - (d, 2 * d - 1)) ∧
      (oddChart d (z - (d + 1, d - 1)) ∨
        headChart d (z - (2 * d, 3 * d - 3)) ∨
        headChart d (z - (2 * d - 1, 4 * d - 3)))) ∨
      (oddChart d (z - (d - 3, 4 * d - 4)) ∧
        headChart d (z - (2 * d - 1, 4 * d - 3))) := by
  have hd' : 2 ≤ d := by omega
  rcases z with ⟨x, y⟩
  simp only [correctionChart, oppositeChart] at hL hP
  rcases hL with hS | hBridge | hH0 | hH1 <;>
    rcases hP with hP0 | hP1 | hP2 | hP3 | hQ | hQ1
  all_goals first
    | exact Or.inl ⟨hQ, Or.inl hS⟩
    | exact Or.inl ⟨hQ, Or.inr (Or.inl hH0)⟩
    | exact Or.inl ⟨hQ, Or.inr (Or.inr hH1)⟩
    | exact Or.inr ⟨hP2, hH1⟩
    | exfalso
      simp only [oddChart, evenChart, headChart, Prod.mk_sub_mk, mem_nstairF hd', HeadQRegion.mem_nladderF_explicit,
      EvenPlusPairs.mem_altTile_explicit, Prod.mk_add_mk] at *
      omega

set_option maxHeartbeats 400000 in
/-- The added head meets the selected even-register copy on a vertical
segment, entirely inside the first head. -/
theorem added_even_segment (d : ℤ) (hd : 5 ≤ d) (z : Site)
    (hH : headChart d (z - (2 * d - 1, 4 * d - 3)))
    (hQ : evenChart d (z - (d, 2 * d - 1))) :
    z.1 = 2 * d - 1 ∧ 4 * d - 3 ≤ z.2 ∧ z.2 ≤ 5 * d - 6 ∧
      headChart d (z - (2 * d, 3 * d - 3)) := by
  rcases z with ⟨x, y⟩
  simp only [headChart, evenChart, Prod.mk_sub_mk, Prod.mk_add_mk,
    HeadQRegion.mem_nladderF_explicit, EvenPlusPairs.mem_altTile_explicit] at hH hQ ⊢
  omega

set_option maxHeartbeats 400000 in
/-- The added head meets the other selected odd-register copy on this
vertical segment. -/
theorem added_odd_segment (d : ℤ) (hd : 5 ≤ d) (z : Site)
    (hH : headChart d (z - (2 * d - 1, 4 * d - 3)))
    (hR : oddChart d (z - (d - 3, 4 * d - 4))) :
    z.1 = 2 * d - 2 ∧ 5 * d - 3 ≤ z.2 ∧ z.2 ≤ 6 * d - 6 := by
  have hd' : 2 ≤ d := by omega
  rcases z with ⟨x, y⟩
  simp only [headChart, oddChart, Prod.mk_sub_mk, Prod.mk_add_mk,
    mem_nstairF hd', EvenPlusPairs.mem_altTile_explicit] at hH hR ⊢
  omega

set_option maxHeartbeats 400000 in
/-- One point calibrates the two heads against the even copy; a second
point calibrates the even and odd register copies. -/
theorem calibration_points (d : ℤ) (hd : 5 ≤ d) :
    let zH : Site := (2 * d - 1, 4 * d - 3)
    let zQ : Site := (d - 1, 4 * d - 4)
    headChart d (zH - (2 * d, 3 * d - 3)) ∧
      headChart d (zH - (2 * d - 1, 4 * d - 3)) ∧
      evenChart d (zH - (d, 2 * d - 1)) ∧
      evenChart d (zQ - (d, 2 * d - 1)) ∧
      oddChart d (zQ - (d - 3, 4 * d - 4)) := by
  have hd' : 2 ≤ d := by omega
  dsimp only
  simp only [headChart, evenChart, oddChart, Prod.mk_sub_mk, Prod.mk_add_mk,
    mem_nstairF hd', HeadQRegion.mem_nladderF_explicit,
    EvenPlusPairs.mem_altTile_explicit]
  omega

end FLatticePaper.Tiles.LOppAltZeroOneTwosChart
