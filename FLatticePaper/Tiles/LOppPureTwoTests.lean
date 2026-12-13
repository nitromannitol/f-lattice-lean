import FLatticePaper.Tiles.LOppPureTwoGeometry

/-! # Scalar tests for the pure-two opposite overlap

The placements of the positive correction give upper bounds in the height and
in the two determinant directions. -/

namespace FLatticePaper.Tiles.LOppPureTwoTests

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard LCorrecProps JointFamily
open LOppPureTwoGeometry

/-- The translated positive correction satisfies one of the three scalar tests
used to exclude the other standard child pieces. -/
theorem correction_tests (m r : ℕ) (y : Site) (hy : y ∈ evenLCells (word m r) true false) :
    let d : ℤ := 2 * (m : ℤ) + 3
    let f : ℤ := d ^ 2 + 2 * d - 1
    let x := y - (A m + B m)
    x.2 < 0 ∨
      (x.2 ≤ (r : ℤ) * (d - 1) ∧ CorrectedCellsBands.cross (A m) x ≤ 0) ∨
      (CorrectedCellsBands.cross x (B m) ≤ d - 1 ∧
        CorrectedCellsBands.cross (A m) x ≤ 2 * (d + 1) + (2 * (r : ℤ) + 1) * f - 2 * (d - 1) - 2) := by
  dsimp only
  rcases correction_shape m r y hy with ⟨t, ht, hs⟩ | hb | ⟨i, hi, hh⟩
  · change y ∈ (oddTile (LBaseHeads.twos m)).image (· + ((1, 1) + (t : ℤ) • A m)) at hs
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hs
    have hheight := (LOppPureTwoBounds.odd_height_cross_nonneg m z hz).2.1
    have hlong := (LOppPureTwoBounds.odd_longitudinal_bounds m z hz).2
    have htr : (t : ℤ) * (2 * (m : ℤ) + 2) ≤ (r : ℤ) * (2 * (m : ℤ) + 2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by omega)
    right
    left
    simp only [A, B, CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, Int.zsmul_eq_mul] at hlong ⊢
    constructor <;> nlinarith only [hheight, hlong, htr]
  · obtain ⟨_, hy2⟩ := Finset.mem_product.mp
      (show y ∈ (Finset.Icc (0 : ℤ) 2).product (Finset.Icc (0 : ℤ) 2) from hb)
    have hy2' := (Finset.mem_Icc.mp hy2).2
    left
    simp only [A, B, Prod.snd_add, Prod.snd_sub] at ⊢
    have hm : (0 : ℤ) ≤ m := Int.natCast_nonneg m
    omega
  · change y ∈ (altOddT (LBaseHeads.twos m)).image (· + ((0, 2) + (i : ℤ) • B m)) at hh
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨htrans, hlong⟩ := LOppPureTwoBounds.head_determinant_bounds m z hz
    have hf : 0 ≤ (2 * (m : ℤ) + 3) ^ 2 + 2 * (2 * (m : ℤ) + 3) - 1 := by
      have hm : (0 : ℤ) ≤ m := Int.natCast_nonneg m
      nlinarith [sq_nonneg (2 * (m : ℤ) + 3)]
    have hir : (i : ℤ) * ((2 * (m : ℤ) + 3) ^ 2 + 2 * (2 * (m : ℤ) + 3) - 1) ≤
        (2 * (r : ℤ)) * ((2 * (m : ℤ) + 3) ^ 2 + 2 * (2 * (m : ℤ) + 3) - 1) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hf
    right
    right
    simp only [A, B, CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, Int.zsmul_eq_mul] at htrans hlong ⊢
    constructor <;> nlinarith only [htrans, hlong, hir]

/-- The six standard copies satisfy the corresponding lower scalar tests. -/
theorem child_tests (m k : ℕ) (x : Site) (hx : x ∈ evenTile (word m (k + 1))) :
    let d : ℤ := 2 * (m : ℤ) + 3
    let f : ℤ := d ^ 2 + 2 * d - 1
    x ∈ evenTile (word m k) ∨
      (f ≤ CorrectedCellsBands.cross x (B m) ∧ 2 * f - 2 * (d - 1) ≤ CorrectedCellsBands.cross (A m) x) ∨
      (1 + ((k + 1 : ℕ) : ℤ) * (d - 1) ≤ x.2 ∧ d + 1 ≤ CorrectedCellsBands.cross x (B m)) ∨
      (1 + ((k + 1 : ℕ) : ℤ) * (d - 1) ≤ x.2 ∧ d + 1 ≤ CorrectedCellsBands.cross x (B m)) ∨
      x ∈ shift (oddTile (LBaseHeads.twos m)) (V m (k + 1)) ∨
      2 * (d + 1) + (2 * ((k + 1 : ℕ) : ℤ) + 1) * f - 2 * (d - 1) ≤ CorrectedCellsBands.cross (A m) x := by
  dsimp only
  rw [even_succ] at hx
  simp only [Finset.mem_union] at hx
  rcases hx with (((((h0 | h1) | h2) | h3) | h4) | h5)
  · exact Or.inl h0
  · right; left
    have h := even_lower_bounds m k _ (mem_shift.mp h1)
    obtain ⟨-, hk, hg⟩ := h
    simp only [A, B, CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub
       ] at hk hg ⊢
    constructor <;> nlinarith only [hk, hg]
  · right; right; left
    have h := LOppPureTwoBounds.odd_height_cross_nonneg m _ (mem_shift.mp h2)
    obtain ⟨hh, -, hk⟩ := h
    simp only [A, B, U, CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, Int.zsmul_eq_mul] at hh hk ⊢
    have hshift : 0 ≤ ((k + 1 : ℕ) : ℤ) * ((2 * (m : ℤ) + 4) * (2 * (m : ℤ) + 3) + (2 * (m : ℤ) + 2)) := by
      have hm : 0 ≤ (m : ℤ) := Int.natCast_nonneg m
      exact mul_nonneg (by positivity) (by positivity)
    constructor <;> nlinarith only [hh, hk, hshift]
  · right; right; right; left
    have h := LOppPureTwoBounds.odd_height_cross_nonneg m _ (mem_shift.mp h3)
    obtain ⟨hh, -, hk⟩ := h
    have hm : (0 : ℤ) ≤ m := Int.natCast_nonneg m
    simp only [A, B, U, CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, Int.zsmul_eq_mul] at hh hk ⊢
    have hshift : 0 ≤ ((k + 1 : ℕ) : ℤ) * ((2 * (m : ℤ) + 4) * (2 * (m : ℤ) + 3) + (2 * (m : ℤ) + 2)) :=
      mul_nonneg (by positivity) (by positivity)
    constructor <;> nlinarith only [hh, hk, hm, hshift]
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  · right; right; right; right; right
    have hg := (LOppPureTwoBounds.odd_longitudinal_bounds m _ (mem_shift.mp h5)).1
    simp only [A, B, V, CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, Int.zsmul_eq_mul] at hg ⊢
    nlinarith only [hg]

/-- The positive opposite overlap lies in the two specified sub-copies. -/
theorem positive_opposite_overlap : LOppPureTwoBounds.PositiveOppositeOverlap := by
  intro m k
  change ∀ y ∈ evenLCells (word m (k + 1)) true false,
    y - CorrectedLQOppStd.oppStd (word m (k + 1) ++ [Digit.three]) true ∈
        evenTile (word m (k + 1)) →
      y - CorrectedLQOppStd.oppStd (word m (k + 1) ++ [Digit.three]) true ∈
          evenTile (word m (k + 1)).dropLast ∨
        y - CorrectedLQOppStd.oppStd (word m (k + 1) ++ [Digit.three]) true ∈
          shift (oddTile (LBaseHeads.twos m)) (vQ2 (word m (k + 1)))
  intro y hy hx
  simp only [opposite_offset] at hx ⊢
  let x := y - (A m + B m)
  have hc := correction_tests m (k + 1) y hy
  have hp := child_tests m k x hx
  have hl := (even_lower_bounds m (k + 1) x hx).1
  have hd : (3 : ℤ) ≤ 2 * (m : ℤ) + 3 := by omega
  have hf : 2 * (m : ℤ) + 3 ≤
      (2 * (m : ℤ) + 3) ^ 2 + 2 * (2 * (m : ℤ) + 3) - 1 := by
    have hm : (0 : ℤ) ≤ m := Int.natCast_nonneg m
    nlinarith [sq_nonneg (2 * (m : ℤ) + 3)]
  have hr : (1 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := by exact_mod_cast (show 1 ≤ k + 1 by omega)
  have h := LOppPureTwoBounds.six_piece_separation
    (2 * (m : ℤ) + 3) ((2 * (m : ℤ) + 3) ^ 2 + 2 * (2 * (m : ℤ) + 3) - 1)
    ((k + 1 : ℕ) : ℤ) x.2 (CorrectedCellsBands.cross x (B m)) (CorrectedCellsBands.cross (A m) x)
    (x ∈ evenTile (word m k)) (x ∈ shift (oddTile (LBaseHeads.twos m)) (V m (k + 1)))
    hd hf hr hl hp hc
  have hdrop : (word m (k + 1)).dropLast = word m k := by rw [word_succ, List.dropLast_concat]
  have hv : vQ2 (word m (k + 1)) = V m (k + 1) := (word_periods m (k + 1)).2.2.2
  simpa only [hdrop, hv] using h

end FLatticePaper.Tiles.LOppPureTwoTests
