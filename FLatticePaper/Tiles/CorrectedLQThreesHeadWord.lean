import FLatticePaper.Tiles.CorrectedLQThreesHeadReflect

/-! # Placed heads over pure-three registers

The period and placement formulas turn the determinant bands into containments
for heads of either sign. The final elongated head uses its adjacent copy.
-/

namespace FLatticePaper.Tiles.CorrectedLQThreesHeadWord

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily LCorrecProps ConnectedAltL CorrectedLQ
open CorrectedCellsBands CorrectedLQThreesHeadReflect

private theorem positive_one (m k i : ℕ) (hm : 1 ≤ m) (hi : i < 2 * (k + 1))
    (y : Site) :
    let w := List.replicate m Digit.three ++ [Digit.one] ++ List.replicate k Digit.three
    y - eHeadPos w true i ∈ altOddT (List.replicate m Digit.three) →
      (i = 2 * (k + 1) - 1 → y - adjAlt (w ++ [Digit.three]) true ∈ evenTile w) →
      y ∈ evenTile w := by
  dsimp only
  let v := List.replicate m Digit.three
  let w := v ++ [Digit.one] ++ List.replicate k Digit.three
  let d : ℤ := 2 * m + 2
  let n : ℤ := k + 1
  let j : ℤ := (i : ℤ) + 1
  let u : ℤ := d + 1 + 2 * d * n
  let t : ℤ := 1 + 2 * n
  let U : Site := (u, t)
  let B : Site := (1 - d, d + 1)
  change y - eHeadPos w true i ∈ altOddT v →
    (i = 2 * (k + 1) - 1 → y - adjAlt (w ++ [Digit.three]) true ∈ evenTile w) → y ∈ evenTile w
  intro hy hadj
  have hd : 4 ≤ d := by dsimp only [d]; omega
  have hde : d % 2 = 0 := by dsimp only [d]; omega
  have hn : 1 ≤ n := by dsimp only [n]; omega
  have hj : 1 ≤ j := by dsimp only [j]; omega
  have hj' : j ≤ 2 * n := by dsimp only [j, n]; omega
  have hf := CorrectedLQThreesHeadFrame.exit_one m k i
  change texV1Even (SiteInduction.curE w) = U ∧
    texV2 (SiteInduction.curE w) = (U.2 - U.1, U.1 + U.2) ∧
    eHeadPos w true i = U - ((2 * d, 2) : Site) + j • B ∧
    adjAlt (w ++ [Digit.three]) true = U + B at hf
  obtain ⟨hU, hV, hpos, hoff⟩ := hf
  let z := y - eHeadPos w true i
  have he : y = z + eHeadPos w true i := by dsimp only [z]; abel
  have hz : z ∈ shift (PaperAltBase.ladderAltF d) (1, 1) := by
    change y - eHeadPos w true i ∈ shift (PaperAltBase.ladderAltF d) (1, 1)
    rw [← LDisjointBase.head_shape_threes m hm]
    exact hy
  obtain ⟨a, b⟩ := z
  let X := u + a - 2 * d + j * (1 - d)
  let Y := t + b - 2 + j * (d + 1)
  have hxy : y = (X, Y) := by
    rw [he, hpos]
    apply Prod.ext <;> simp [X, Y, U, B] <;> ring
  have hs := CorrectedLQThreesHeadPositive.exit_one d n j a b hd hde hn hj hj' hz
  change (j = 2 * n → Band (u, t) (t - u, u + t) 0 0
    (X - u - (1 - d), Y - t - (d + 1))) → Band (u, t) (t - u, u + t) 0 0 (X, Y) at hs
  rw [CorrectedCellsBands.even_band, hU, hV, hxy]
  change Band (u, t) (t - u, u + t) 0 0 (X, Y)
  apply hs
  intro hlast
  have hlast' : i = 2 * (k + 1) - 1 := by dsimp only [j, n] at hlast; omega
  have hcopy := hadj hlast'
  have hxy' : y - adjAlt (w ++ [Digit.three]) true =
      (X - u - (1 - d), Y - t - (d + 1)) := by
    rw [hxy, hoff]
    apply Prod.ext <;> simp [U, B] <;> ring
  rw [CorrectedCellsBands.even_band, hU, hV, hxy'] at hcopy
  exact hcopy

private theorem positive_two (m k i : ℕ) (hm : 1 ≤ m) (hi : i < 2 * (k + 1))
    (y : Site) :
    let w := List.replicate m Digit.three ++ [Digit.two] ++ List.replicate k Digit.three
    y - eHeadPos w true i ∈ altOddT (List.replicate m Digit.three) →
      (i = 2 * (k + 1) - 1 → y - adjAlt (w ++ [Digit.three]) true ∈ evenTile w) →
      y ∈ evenTile w := by
  dsimp only
  let v := List.replicate m Digit.three
  let w := v ++ [Digit.two] ++ List.replicate k Digit.three
  let d : ℤ := 2 * m + 2
  let n : ℤ := k + 1
  let j : ℤ := (i : ℤ) + 1
  let u : ℤ := d - 1 + 2 * d * n
  let t : ℤ := 1 + 2 * n
  let U : Site := (u, t)
  let B : Site := (1 - d, d + 1)
  change y - eHeadPos w true i ∈ altOddT v →
    (i = 2 * (k + 1) - 1 → y - adjAlt (w ++ [Digit.three]) true ∈ evenTile w) → y ∈ evenTile w
  intro hy hadj
  have hd : 4 ≤ d := by dsimp only [d]; omega
  have hn : 1 ≤ n := by dsimp only [n]; omega
  have hj : 1 ≤ j := by dsimp only [j]; omega
  have hj' : j ≤ 2 * n := by dsimp only [j, n]; omega
  have hf := CorrectedLQThreesHeadFrame.exit_two m k i
  change texV1Even (SiteInduction.curE w) = U ∧
    texV2 (SiteInduction.curE w) = (U.2 - U.1, U.1 + U.2) ∧
    eHeadPos w true i = ((1, -1) : Site) + j • B ∧
    adjAlt (w ++ [Digit.three]) true = -U + B at hf
  obtain ⟨hU, hV, hpos, hoff⟩ := hf
  let z := y - eHeadPos w true i
  have he : y = z + eHeadPos w true i := by dsimp only [z]; abel
  have hz : z ∈ shift (PaperAltBase.ladderAltF d) (1, 1) := by
    change y - eHeadPos w true i ∈ shift (PaperAltBase.ladderAltF d) (1, 1)
    rw [← LDisjointBase.head_shape_threes m hm]
    exact hy
  obtain ⟨a, b⟩ := z
  let X := a + 1 + j * (1 - d)
  let Y := b - 1 + j * (d + 1)
  have hxy : y = (X, Y) := by
    rw [he, hpos]
    apply Prod.ext <;> simp [X, Y, B] <;> ring
  have hs := CorrectedLQThreesHeadPositive.exit_two d n j a b hd hn hj hj' hz
  change (j = 2 * n → Band (u, t) (t - u, u + t) 0 0
    (X + u - (1 - d), Y + t - (d + 1))) → Band (u, t) (t - u, u + t) 0 0 (X, Y) at hs
  rw [CorrectedCellsBands.even_band, hU, hV, hxy]
  change Band (u, t) (t - u, u + t) 0 0 (X, Y)
  apply hs
  intro hlast
  have hlast' : i = 2 * (k + 1) - 1 := by dsimp only [j, n] at hlast; omega
  have hcopy := hadj hlast'
  have hxy' : y - adjAlt (w ++ [Digit.three]) true =
      (X + u - (1 - d), Y + t - (d + 1)) := by
    rw [hxy, hoff]
    apply Prod.ext <;> simp [U, B] <;> ring
  rw [CorrectedCellsBands.even_band, hU, hV, hxy'] at hcopy
  exact hcopy

private theorem positive (m k i : ℕ) (s : Digit) (hs : s ≠ Digit.three)
    (hm : 1 ≤ m) (hi : i < 2 * (k + 1)) (y : Site) :
    let w := List.replicate m Digit.three ++ [s] ++ List.replicate k Digit.three
    y - eHeadPos w true i ∈ altOddT (List.replicate m Digit.three) →
      (i = 2 * (k + 1) - 1 → y - adjAlt (w ++ [Digit.three]) true ∈ evenTile w) →
      y ∈ evenTile w := by
  cases s with
  | one => exact positive_one m k i hm hi y
  | two => exact positive_two m k i hm hi y
  | three => exact (hs rfl).elim

private theorem head_eq (m k : ℕ) (s : Digit) (hs : s ≠ Digit.three) :
    let w := List.replicate m Digit.three ++ [s] ++ List.replicate k Digit.three
    LCorrecRecursion.headE (stripTrailing Digit.three w) = altOddT (List.replicate m Digit.three) := by
  dsimp only
  have hpre : stripTrailing Digit.three
      (List.replicate m Digit.three ++ [s] ++ List.replicate k Digit.three) =
      List.replicate m Digit.three ++ [s] := JointRot.strip_of_defined _ _ hs _ _
  have hreg : (SurgicalWeak.regsAt (List.replicate m Digit.three ++ [s])).1 =
      some (List.replicate m Digit.three) := by
    rw [WeakStepPaper.regsAt_snoc]
    cases s <;> first | rfl | exact (hs rfl).elim
  rw [LCorrecRecursion.headE, hpre, hreg]
  rfl

/-- Every short head over a nonempty pure-three register is contained in the even tile. -/
theorem short_head_subset (m k i : ℕ) (s : Digit) (hs : s ≠ Digit.three) (hm : 1 ≤ m)
    (hi : i < 2 * (k + 1) - 1) (plus : Bool) (y : Site) :
    let w := List.replicate m Digit.three ++ [s] ++ List.replicate k Digit.three
    y - eHeadPos w plus i ∈ LCorrecRecursion.headE (stripTrailing Digit.three w) → y ∈ evenTile w := by
  dsimp only
  let v := List.replicate m Digit.three
  let w := v ++ [s] ++ List.replicate k Digit.three
  change y - eHeadPos w plus i ∈ LCorrecRecursion.headE (stripTrailing Digit.three w) → y ∈ evenTile w
  rw [head_eq m k s hs]
  intro hy
  have hpre : stripTrailing Digit.three w = v ++ [s] := JointRot.strip_of_defined _ _ hs v k
  have hplus : ∀ z : Site, z - eHeadPos w true i ∈ altOddT v → z ∈ evenTile w := by
    intro z hz
    exact positive m k i s hs hm (by omega) z hz (by intro h; omega)
  exact short_of_positive w v s hs hpre i hplus plus y hy

/-- A last elongated head meeting the adjacent copy is contained in the even tile. -/
theorem adjacent_last_head_subset (m k : ℕ) (s : Digit) (hs : s ≠ Digit.three) (hm : 1 ≤ m)
    (plus : Bool) (y : Site) :
    let w := List.replicate m Digit.three ++ [s] ++ List.replicate k Digit.three
    let i := 2 * (k + 1) - 1
    y - eHeadPos w plus i ∈ LCorrecRecursion.headE (stripTrailing Digit.three w) →
      y - adjAlt (w ++ [Digit.three]) plus ∈ evenTile w → y ∈ evenTile w := by
  dsimp only
  let v := List.replicate m Digit.three
  let w := v ++ [s] ++ List.replicate k Digit.three
  let i := 2 * (k + 1) - 1
  change y - eHeadPos w plus i ∈ LCorrecRecursion.headE (stripTrailing Digit.three w) →
    y - adjAlt (w ++ [Digit.three]) plus ∈ evenTile w → y ∈ evenTile w
  rw [head_eq m k s hs]
  intro hy hadj
  have hpre : stripTrailing Digit.three w = v ++ [s] := JointRot.strip_of_defined _ _ hs v k
  have hplus : ∀ z : Site, z - eHeadPos w true i ∈ altOddT v →
      z - adjAlt (w ++ [Digit.three]) true ∈ evenTile w → z ∈ evenTile w := by
    intro z hz ha
    exact positive m k i s hs hm (by dsimp only [i]; omega) z hz (by intro _; exact ha)
  exact adjacent_of_positive w v s hs hpre i hplus plus y hy hadj

end FLatticePaper.Tiles.CorrectedLQThreesHeadWord
