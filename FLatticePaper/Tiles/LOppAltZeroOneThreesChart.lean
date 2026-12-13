import FLatticePaper.Tiles.CorrectedLQOppTwoBaseThreeChart

/-! # The exit-one overlap in the pure-three charts

The correction and the six standard register copies are expressed in the
base ladder and stair coordinates.
-/

namespace FLatticePaper.Tiles.LOppAltZeroOneThreesChart

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard

/-- The odd base ladder in its standard coordinates. -/
def oddChart (d : ℤ) (z : Site) : Prop := z ∈ ladderF d

/-- The even base stair in its standard coordinates. -/
def evenChart (d : ℤ) (z : Site) : Prop := z ∈ stairF (d + 1)

/-- The alternate odd base ladder in its placed coordinates. -/
def headChart (d : ℤ) (z : Site) : Prop :=
  z - ((1, 1) : Site) ∈ PaperAltBase.ladderAltF d

/-- The four odd and two even copies of the opposite tile. -/
def oppositeChart (d : ℤ) (z : Site) : Prop :=
  oddChart d (z - (1 - d, d + 1)) ∨
    oddChart d (z - (2 - 2 * d, 2 * d + 2)) ∨
    oddChart d (z - (2 - d, 2 * d + 4)) ∨
    oddChart d (z - (3 - 2 * d, 3 * d + 5)) ∨
    evenChart d (z - (d + 1, d + 3)) ∨
    evenChart d (z - (3 - 3 * d, 3 * d + 3))

/-- The stem, bridge, and two heads of the positive correction. -/
def correctionChart (d : ℤ) (z : Site) : Prop :=
  oddChart d (z - (2 * d, 2)) ∨ evenChart d (z - (4 * d, 4)) ∨
    headChart d (z - (2 * d + 2, d + 4)) ∨
    headChart d (z - (d + 3, 2 * d + 5))

set_option maxHeartbeats 1200000 in
/-- Every overlap lies on the selected even copy, or on the indicated odd
copy beneath the added head; the bridge contributes no overlap. -/
theorem overlap_cover (d : ℤ) (hd : 4 ≤ d) (z : Site)
    (hL : correctionChart d z) (hP : oppositeChart d z) :
    (evenChart d (z - (d + 1, d + 3)) ∧
      (oddChart d (z - (2 * d, 2)) ∨
        headChart d (z - (2 * d + 2, d + 4)) ∨
        headChart d (z - (d + 3, 2 * d + 5)))) ∨
      (oddChart d (z - (2 - d, 2 * d + 4)) ∧
        headChart d (z - (d + 3, 2 * d + 5))) := by
  have hd' : 2 ≤ d := by omega
  have hstair : 2 ≤ d + 1 := by omega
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
      simp only [oddChart, evenChart, headChart, Prod.mk_sub_mk, mem_ladderF hd', mem_stairF hstair, PaperAltBase.ladderAltF, PaperAltBase.boxF,
      Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.mk.injEq] at *
      omega

set_option maxHeartbeats 400000 in
/-- The added head meets the selected even copy at one point. -/
theorem added_even_contact (d : ℤ) (hd : 4 ≤ d) (z : Site)
    (hH : headChart d (z - (d + 3, 2 * d + 5)))
    (hQ : evenChart d (z - (d + 1, d + 3))) :
    z = (d + 3, 2 * d + 5) := by
  have hstair : 2 ≤ d + 1 := by omega
  rcases z with ⟨x, y⟩
  simp only [headChart, evenChart, Prod.mk_sub_mk, mem_stairF hstair,
    PaperAltBase.ladderAltF, PaperAltBase.boxF, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc, Prod.mk.injEq] at hH hQ ⊢
  omega

set_option maxHeartbeats 400000 in
/-- The added head and selected odd copy meet on a diagonal segment. -/
theorem added_odd_segment (d : ℤ) (hd : 4 ≤ d) (z : Site)
    (hH : headChart d (z - (d + 3, 2 * d + 5)))
    (hR : oddChart d (z - (2 - d, 2 * d + 4))) :
    z.1 + z.2 = 3 * d + 9 ∧ 5 ≤ z.1 ∧ z.1 ≤ d + 2 := by
  have hd' : 2 ≤ d := by omega
  rcases z with ⟨x, y⟩
  simp only [headChart, oddChart, Prod.mk_sub_mk, mem_ladderF hd',
    PaperAltBase.ladderAltF, PaperAltBase.boxF, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc, Prod.mk.injEq] at hH hR ⊢
  omega

set_option maxHeartbeats 400000 in
/-- The two contact sites belong to the displayed chart pieces. -/
theorem calibration_points (d : ℤ) (hd : 4 ≤ d) :
    let zH : Site := (d + 3, 2 * d + 5)
    let zQ : Site := (d + 2, 2 * d + 5)
    headChart d (zH - (d + 3, 2 * d + 5)) ∧
      evenChart d (zH - (d + 1, d + 3)) ∧
      evenChart d (zQ - (d + 1, d + 3)) ∧
      oddChart d (zQ - (2 - d, 2 * d + 4)) := by
  have hd' : 2 ≤ d := by omega
  have hstair : 2 ≤ d + 1 := by omega
  dsimp only
  simp only [headChart, evenChart, oddChart, Prod.mk_sub_mk,
    mem_stairF hstair, mem_ladderF hd',
    PaperAltBase.ladderAltF, PaperAltBase.boxF, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc, Prod.mk.injEq]
  omega

set_option maxHeartbeats 400000 in
/-- The added-head contact with the even copy is outside the first head. -/
theorem added_contact_not_first_head (d : ℤ) (hd : 4 ≤ d) :
    ¬ headChart d (((d + 3, 2 * d + 5) : Site) - (2 * d + 2, d + 4)) := by
  simp only [headChart, Prod.mk_sub_mk, PaperAltBase.ladderAltF, PaperAltBase.boxF,
    Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.mk.injEq]
  omega

set_option maxHeartbeats 400000 in
/-- A short-head/even contact and a separate contact between the two heads. -/
theorem short_and_head_contacts (d : ℤ) (hd : 4 ≤ d) :
    let zS : Site := (d + 4, 2 * d + 3)
    let zC : Site := (d + 4, 2 * d + 5)
    headChart d (zS - (2 * d + 2, d + 4)) ∧
      evenChart d (zS - (d + 1, d + 3)) ∧
      headChart d (zC - (2 * d + 2, d + 4)) ∧
      headChart d (zC - (d + 3, 2 * d + 5)) := by
  have hstair : 2 ≤ d + 1 := by omega
  dsimp only
  simp only [headChart, evenChart, Prod.mk_sub_mk, mem_stairF hstair,
    PaperAltBase.ladderAltF, PaperAltBase.boxF, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc, Prod.mk.injEq]
  omega

end FLatticePaper.Tiles.LOppAltZeroOneThreesChart
