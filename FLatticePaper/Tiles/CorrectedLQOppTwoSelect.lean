import FLatticePaper.Tiles.CorrectedLQOppThreeTarget
import FLatticePaper.Tiles.CorrectedLQOppTwoSeparation

/-! # The selected even-register copy after an exit from twos

The two separation criteria apply to the actual six-piece decomposition of an
even tile, with the original even base tile as the zeroth register.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppTwoSelect

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open CorrectedLQOppTwoRegisters CorrectedLQOppThreeTarget

/-- The two periods of the fixed odd register. -/
def A (d : ℤ) : Site := (d + 1, d - 1)
def B (d : ℤ) : Site := (-1, d)

/-- The periods of the even register after `k` threes. -/
def U (d : ℤ) (k : ℕ) : Site := ((d, d - 2) : Site) + (k : ℤ) • A d
def V (d : ℤ) (k : ℕ) : Site := ((-2, 2 * d - 2) : Site) + (2 * (k : ℤ)) • B d

private theorem tile_child (m k : ℕ) :
    let d : ℤ := 2 * m + 3
    evenTile (word m k) = CorrectedLQOppThreeStrips.child (oddTile (List.replicate m Digit.two))
      (register m k) (A d) (B d) (U d k) (V d k) := by
  change register m (k + 1) = _
  simpa only [A, B, U, V] using register_succ m k

/-- A head satisfying the four separation tests lies in the selected register copy. -/
theorem head (m k : ℕ) (x : Site)
    (hq : let d : ℤ := 2 * m + 3
      d ^ 2 + d - 2 + (k : ℤ) * (d ^ 2 + 2 * d - 1) + 3 * d < CorrectedCellsBands.cross x (B d))
    (hp : let d : ℤ := 2 * m + 3
      d ^ 2 + 3 * d - 2 < CorrectedCellsBands.cross x (B d))
    (hfar : let d : ℤ := 2 * m + 3
      d + 1 < (x - (U d k + V d k)).1)
    (hfarB : let d : ℤ := 2 * m + 3
      d + 1 < (x - (U d k + V d k + B d)).1)
    (hx : x ∈ evenTile (word m k)) :
    let d : ℤ := 2 * m + 3
    x - A d ∈ register m k := by
  dsimp only at *
  let d : ℤ := 2 * m + 3
  change x - A d ∈ register m k
  have hP : ∀ z ∈ oddTile (List.replicate m Digit.two),
      z.1 ≤ d + 1 ∧ CorrectedCellsBands.cross z (B d) ≤ d ^ 2 + 3 * d - 2 := by
    intro z hz
    have h := CorrectedLQOppTwoBaseBounds.odd_base m z hz
    change 0 ≤ z.1 ∧ z.1 ≤ d + 1 ∧ _ ∧ _ ∧ CorrectedCellsBands.cross z (B d) ≤ _ at h
    exact ⟨h.2.1, h.2.2.2.2⟩
  have hQ : ∀ z ∈ register m k,
      CorrectedCellsBands.cross z (B d) ≤ d ^ 2 + d - 2 + (k : ℤ) * (d ^ 2 + 2 * d - 1) + 3 * d := by
    intro z hz
    exact (CorrectedLQOppTwoRegisters.bounds m k z hz).2
  rw [tile_child m k] at hx
  exact head_target _ _ (A d) (B d) (U d k) (V d k) x _ _ (d + 1) hP hQ hq hp hfar hfarB hx

/-- A stem or bridge satisfying the four separation tests lies in the selected register copy. -/
theorem foot (m k : ℕ) (x : Site)
    (hnear : let d : ℤ := 2 * m + 3
      d + 1 < x.1)
    (hnearB : let d : ℤ := 2 * m + 3
      d + 1 < (x - B d).1)
    (hfarQ : let d : ℤ := 2 * m + 3
      CorrectedCellsBands.cross (A d) x < 2 * (d ^ 2 + 2 * d - 1) - 2 * d)
    (hfarP : let d : ℤ := 2 * m + 3
      CorrectedCellsBands.cross (A d) x < 2 * d ^ 2 + 2 * d - 6 +
        2 * (k : ℤ) * (d ^ 2 + 2 * d - 1) - 2 * d)
    (hx : x ∈ evenTile (word m k)) :
    let d : ℤ := 2 * m + 3
    x - A d ∈ register m k := by
  dsimp only at *
  let d : ℤ := 2 * m + 3
  change x - A d ∈ register m k
  have hd : 3 ≤ d := by dsimp only [d]; omega
  have hF : 0 ≤ CorrectedCellsBands.cross (A d) (B d) := by
    simp only [A, B, CorrectedCellsBands.cross]
    nlinarith [sq_nonneg d]
  have hP : ∀ z ∈ oddTile (List.replicate m Digit.two),
      z.1 ≤ d + 1 ∧ -2 * d ≤ CorrectedCellsBands.cross (A d) z := by
    intro z hz
    have h := CorrectedLQOppTwoBaseBounds.odd_base m z hz
    change 0 ≤ z.1 ∧ z.1 ≤ d + 1 ∧ -2 * d ≤ CorrectedCellsBands.cross (A d) z ∧ _ at h
    exact ⟨h.2.1, h.2.2.1⟩
  have hQ : ∀ z ∈ register m k, -2 * d ≤ CorrectedCellsBands.cross (A d) z := by
    intro z hz
    exact (CorrectedLQOppTwoRegisters.bounds m k z hz).1
  have hdet : CorrectedCellsBands.cross (A d) (B d) = d ^ 2 + 2 * d - 1 := by
    simp only [A, B, CorrectedCellsBands.cross]; ring
  have hfar : CorrectedCellsBands.cross (A d) (U d k + V d k) = 2 * d ^ 2 + 2 * d - 6 +
      2 * (k : ℤ) * (d ^ 2 + 2 * d - 1) := by
    simp only [A, B, U, V, CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [tile_child m k] at hx
  apply foot_target _ _ (A d) (B d) (U d k) (V d k) x (2 * d) (d + 1) hF hP hQ hnear hnearB
  · rwa [hdet]
  · rwa [hfar]
  · exact hx

end FLatticePaper.Tiles.CorrectedLQOppTwoSelect
