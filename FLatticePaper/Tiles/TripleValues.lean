import FLatticePaper.Construction.BaseCaseRecurrence
import FLatticePaper.Tiles.StandardTiles
import FLatticePaper.Tiles.ZeroOneOdometers

/-! # Value identities for the base facts of the triple case `3^j`

The odd base odometer of `3^j` is `paperLadderValue (2j+2)` on `ladderF (2j+2)`, the even base odometer of `3^(j-1)` is
`paperStairValue (2j+1)` on `stairF (2j+1)`, and `o_{0/1}` is `zeroOdometer` on `zeroTile`. The lemmas below are the pointwise
identities behind the clauses of `TripleBaseInput` and `TripleBottomBaseInput`. The quadratic term `x₂(x₂+1)/2` is kept as an
atom in `pLV_eq`; the identities then reduce to linear arithmetic in the coordinates (and, for `3^j`, in `j`). -/

namespace FLatticePaper.Tiles.TripleValues

open FLatticePaper.Construction FLatticePaper.Tiles.Standard FLatticePaper.Tiles

/-- The indicator of `A ∪ B` of the ladder, at `(x₁, x₂)`. -/
theorem pLA_ind (d x1 x2 : ℤ) :
    (paperLadderA d ∪ paperLadderB d).indicator (fun _ => (1 : ℤ)) (x1, x2) =
      if (x1 = 0 ∧ x2 = 0) ∨ (x1 = d + 2 ∧ x2 = d + 2) ∨ (x1 + x2 = d + 2 ∧ 1 < x2 ∧ x2 < d + 1) then 1 else 0 := by
  simp only [Set.indicator_apply, Set.mem_union, paperLadderA, paperLadderB, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_setOf_eq, Prod.mk.injEq, or_assoc]

/-- The ladder value at a point, with the quadratic term explicit. -/
theorem pLV_eq (d x1 x2 : ℤ) :
    paperLadderValue d (x1, x2) =
      -(x2 * (x2 + 1) / 2) + (x2 + min (x1 - 1) 0) + min 0 (d + 1 - x1) + max (x1 + x2 - d - 2) 0 +
        (if (x1 = 0 ∧ x2 = 0) ∨ (x1 = d + 2 ∧ x2 = d + 2) ∨ (x1 + x2 = d + 2 ∧ 1 < x2 ∧ x2 < d + 1) then 1 else 0) := by
  unfold paperLadderValue
  dsimp only
  rw [pLA_ind]

/-- The stair value at a point, with the quadratic term explicit. -/
theorem pSV_eq (d x1 x2 : ℤ) :
    paperStairValue d (x1, x2) =
      -(x2 * (x2 + 1) / 2) + (x2 + min (x1 - 1) 0) + (if (x1 = 0 ∧ x2 = 0) ∨ (x1 = 2 ∧ x2 = d + 1) then 1 else 0) := by
  unfold paperStairValue
  dsimp only
  simp only [Prod.mk.injEq]

/-- Halving: `a = 2E` gives `a / 2 = E`. -/
theorem half_eq (a E : ℤ) (h : a = 2 * E) : a / 2 = E := by omega

/-- The stair tile `stairF d` lies in the ladder tile `ladderF (d+1)`. -/
theorem mem_ladder_of_stair (d x1 x2 : ℤ) (hd : 2 ≤ d) (h : (x1, x2) ∈ stairF d) :
    (x1, x2) ∈ ladderF (d + 1) := by
  simp only [stairF, ladderF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h ⊢
  try dsimp only at h ⊢
  omega

/-- The value of the ladder on the stair tile is the stair value. -/
theorem val_plus (d x1 x2 : ℤ) (hd : 2 ≤ d) (h : (x1, x2) ∈ stairF d) :
    paperLadderValue (d + 1) (x1, x2) = paperStairValue d (x1, x2) := by
  simp only [stairF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
  try dsimp only at h
  rw [pLV_eq, pSV_eq]
  generalize x2 * (x2 + 1) / 2 = Q
  simp only [min_def, max_def]
  split_ifs <;> omega

/-- The shifted stair tile `(d+1, 2)`-translate lies in the ladder tile `ladderF (d+1)`. -/
theorem mem_ladder_of_stair_shift (d x1 x2 : ℤ) (hd : 2 ≤ d) (h : (x1, x2) ∈ stairF d) :
    (x1 + (d + 1), x2 + 2) ∈ ladderF (d + 1) := by
  simp only [stairF, ladderF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h ⊢
  try dsimp only at h ⊢
  omega

/-- On the shifted copy `(d+1, 2)` of the stair tile, the ladder value is the stair value minus the second coordinate. -/
theorem val_shift (d x1 x2 : ℤ) (hd : 2 ≤ d) (h : (x1, x2) ∈ stairF d) :
    paperLadderValue (d + 1) (x1 + (d + 1), x2 + 2) = paperStairValue d (x1, x2) - x2 := by
  simp only [stairF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
  try dsimp only at h
  have hq : (x2 + 2) * (x2 + 2 + 1) / 2 = x2 * (x2 + 1) / 2 + (2 * x2 + 3) := by
    have e : (x2 + 2) * (x2 + 2 + 1) = x2 * (x2 + 1) + 2 * (2 * x2 + 3) := by ring
    rw [e]
    generalize x2 * (x2 + 1) = P
    omega
  rw [pLV_eq, hq, pSV_eq]
  generalize x2 * (x2 + 1) / 2 = Q
  simp only [min_def, max_def]
  split_ifs <;> omega

/-- The points of the zero tile. -/
theorem zeroTile_iff (y1 y2 : ℤ) :
    ((y1, y2) : ℤ × ℤ) ∈ (zeroTile : Finset (ℤ × ℤ)) ↔ (y1 = 0 ∧ y2 = 0) ∨ (y1 = 0 ∧ y2 = 1) ∨ (y1 = 0 ∧ y2 = 2) ∨
      (y1 = 1 ∧ y2 = 0) ∨ (y1 = 1 ∧ y2 = 1) ∨ (y1 = 1 ∧ y2 = 2) := by
  simp only [zeroTile, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]

/-- Bridge, plus sign: the zero tile translated by `(4J+3, 1)` lies in `ladderF (2J+2)`, and the ladder value there is the
value of `o_{0/1}`. -/
theorem zero_minus_mem (J y1 y2 : ℤ) (hJ : 1 ≤ J) (hy : (y1 = 0 ∧ y2 = 0) ∨ (y1 = 0 ∧ y2 = 1) ∨ (y1 = 0 ∧ y2 = 2) ∨
      (y1 = 1 ∧ y2 = 0) ∨ (y1 = 1 ∧ y2 = 1) ∨ (y1 = 1 ∧ y2 = 2)) :
    (y1 + (4 * J + 3), y2 + 1) ∈ ladderF (2 * J + 2) := by
  simp only [ladderF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  try dsimp only
  omega

theorem zero_minus_val (J y1 y2 : ℤ) (hJ : 1 ≤ J) (hy : (y1 = 0 ∧ y2 = 0) ∨ (y1 = 0 ∧ y2 = 1) ∨ (y1 = 0 ∧ y2 = 2) ∨
      (y1 = 1 ∧ y2 = 0) ∨ (y1 = 1 ∧ y2 = 1) ∨ (y1 = 1 ∧ y2 = 2)) :
    paperLadderValue (2 * J + 2) (y1 + (4 * J + 3), y2 + 1) =
      (if (y1 = 0 ∧ y2 = 2) ∨ (y1 = 1 ∧ y2 = 2) then -1 else 0) := by
  rw [pLV_eq]
  rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num <;> simp only [min_def, max_def] <;> split_ifs <;> omega

/-- Bridge, sign `+`: the zero tile translated by `(-2J, 2J+1)` lies in `ladderF (2J+2)`. -/
theorem zero_plus_mem (J y1 y2 : ℤ) (hJ : 1 ≤ J) (hy : (y1 = 0 ∧ y2 = 0) ∨ (y1 = 0 ∧ y2 = 1) ∨ (y1 = 0 ∧ y2 = 2) ∨
      (y1 = 1 ∧ y2 = 0) ∨ (y1 = 1 ∧ y2 = 1) ∨ (y1 = 1 ∧ y2 = 2)) :
    (y1 + -(2 * J), y2 + (2 * J + 1)) ∈ ladderF (2 * J + 2) := by
  simp only [ladderF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  try dsimp only
  omega

/-- Bridge, sign `+`: the ladder value on the translate of the zero tile is the value of `o_{0/1}` plus the affine factor
`(1, -(2J+1))` and the constant `2J² + 3J`. -/
theorem zero_plus_val (J y1 y2 : ℤ) (hJ : 1 ≤ J) (hy : (y1 = 0 ∧ y2 = 0) ∨ (y1 = 0 ∧ y2 = 1) ∨ (y1 = 0 ∧ y2 = 2) ∨
      (y1 = 1 ∧ y2 = 0) ∨ (y1 = 1 ∧ y2 = 1) ∨ (y1 = 1 ∧ y2 = 2)) :
    paperLadderValue (2 * J + 2) (y1 + -(2 * J), y2 + (2 * J + 1)) =
      (if (y1 = 0 ∧ y2 = 2) ∨ (y1 = 1 ∧ y2 = 2) then -1 else 0) +
        ((y1 + -(2 * J)) - (2 * J + 1) * (y2 + (2 * J + 1))) + (2 * J ^ 2 + 3 * J) := by
  rw [pLV_eq]
  have hy2 : y2 = 0 ∨ y2 = 1 ∨ y2 = 2 := by omega
  rcases hy2 with rfl | rfl | rfl
  · rw [half_eq (a := (0 + (2 * J + 1)) * (0 + (2 * J + 1) + 1)) (E := 2 * J ^ 2 + 3 * J + 1) (by ring)]
    norm_num [min_def, max_def]
    split_ifs <;> first | omega | linarith
  · rw [half_eq (a := (1 + (2 * J + 1)) * (1 + (2 * J + 1) + 1)) (E := 2 * J ^ 2 + 5 * J + 3) (by ring)]
    norm_num [min_def, max_def]
    split_ifs <;> first | omega | linarith
  · rw [half_eq (a := (2 + (2 * J + 1)) * (2 + (2 * J + 1) + 1)) (E := 2 * J ^ 2 + 7 * J + 6) (by ring)]
    norm_num [min_def, max_def]
    split_ifs <;> first | omega | linarith

end FLatticePaper.Tiles.TripleValues
