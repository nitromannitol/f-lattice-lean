import FLatticePaper.Tiles.CorrectedLQOppThreeTarget

/-! # The selected even-register copy after an exit from threes

The two separation criteria apply to the actual six-piece decomposition of an
even tile, with the original even base tile as the zeroth register.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppThreeSelect

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open CorrectedLQOppThreeRegisters CorrectedLQOppThreeTarget

/-- The two periods of the fixed odd register. -/
def A (d : ℤ) : Site := (2 * d, 2)
def B (d : ℤ) : Site := (1 - d, d + 1)

/-- The periods of the even register after `k` threes. -/
def U (d : ℤ) (k : ℕ) : Site := ((d + 1, 1) : Site) + (k : ℤ) • A d
def V (d : ℤ) (k : ℕ) : Site := ((-d, d + 2) : Site) + (2 * (k : ℤ)) • B d

private theorem tile_child (m k : ℕ) :
    let d : ℤ := 2 * m + 2
    evenTile (word m k) = CorrectedLQOppThreeStrips.child (oddTile (List.replicate m Digit.three))
      (register m k) (A d) (B d) (U d k) (V d k) := by
  change register m (k + 1) = _
  simpa only [A, B, U, V] using register_succ m k

/-- A head satisfying the four separation tests lies in the selected register copy. -/
theorem head (m k : ℕ) (hm : 1 ≤ m) (x : Site)
    (hq : let d : ℤ := 2 * m + 2
      d ^ 2 + 3 * d + (k : ℤ) * (2 * d ^ 2 + 4 * d - 2) + (d ^ 2 - 1) < CorrectedCellsBands.cross x (B d))
    (hp : let d : ℤ := 2 * m + 2
      2 * d ^ 2 + 5 * d - 3 < CorrectedCellsBands.cross x (B d))
    (hfar : let d : ℤ := 2 * m + 2
      2 * d < (x - (U d k + V d k)).1)
    (hfarB : let d : ℤ := 2 * m + 2
      2 * d < (x - (U d k + V d k + B d)).1)
    (hx : x ∈ evenTile (word m k)) :
    let d : ℤ := 2 * m + 2
    x - A d ∈ register m k := by
  dsimp only at *
  let d : ℤ := 2 * m + 2
  change x - A d ∈ register m k
  have hP : ∀ z ∈ oddTile (List.replicate m Digit.three),
      z.1 ≤ 2 * d ∧ CorrectedCellsBands.cross z (B d) ≤ 2 * d ^ 2 + 5 * d - 3 := by
    intro z hz
    have h := CorrectedLQOppThreeBaseBounds.odd_base m hm z hz
    change 2 - d ≤ z.1 ∧ z.1 ≤ 2 * d ∧ _ ∧ _ ∧ CorrectedCellsBands.cross z (B d) ≤ _ at h
    exact ⟨h.2.1, h.2.2.2.2⟩
  have hQ : ∀ z ∈ register m k,
      CorrectedCellsBands.cross z (B d) ≤ d ^ 2 + 3 * d + (k : ℤ) * (2 * d ^ 2 + 4 * d - 2) + (d ^ 2 - 1) := by
    intro z hz
    exact (CorrectedLQOppThreeRegisters.bounds m k hm z hz).2
  rw [tile_child m k] at hx
  exact head_target _ _ (A d) (B d) (U d k) (V d k) x _ _ (2 * d) hP hQ hq hp hfar hfarB hx

/-- A stem or bridge satisfying the four separation tests lies in the selected register copy. -/
theorem foot (m k : ℕ) (hm : 1 ≤ m) (x : Site)
    (hnear : let d : ℤ := 2 * m + 2
      2 * d < x.1)
    (hnearB : let d : ℤ := 2 * m + 2
      2 * d < (x - B d).1)
    (hfarQ : let d : ℤ := 2 * m + 2
      CorrectedCellsBands.cross (A d) x < 2 * (2 * d ^ 2 + 4 * d - 2) - 2 * (d + 1))
    (hfarP : let d : ℤ := 2 * m + 2
      CorrectedCellsBands.cross (A d) x < 2 * d ^ 2 + 6 * d - 2 +
        2 * (k : ℤ) * (2 * d ^ 2 + 4 * d - 2) - 2 * (d + 1))
    (hx : x ∈ evenTile (word m k)) :
    let d : ℤ := 2 * m + 2
    x - A d ∈ register m k := by
  dsimp only at *
  let d : ℤ := 2 * m + 2
  change x - A d ∈ register m k
  have hd : 4 ≤ d := by dsimp only [d]; omega
  have hF : 0 ≤ CorrectedCellsBands.cross (A d) (B d) := by
    simp only [A, B, CorrectedCellsBands.cross]
    nlinarith [sq_nonneg d]
  have hP : ∀ z ∈ oddTile (List.replicate m Digit.three),
      z.1 ≤ 2 * d ∧ -2 * (d + 1) ≤ CorrectedCellsBands.cross (A d) z := by
    intro z hz
    have h := CorrectedLQOppThreeBaseBounds.odd_base m hm z hz
    change 2 - d ≤ z.1 ∧ z.1 ≤ 2 * d ∧ -2 * (d + 1) ≤ CorrectedCellsBands.cross (A d) z ∧ _ at h
    exact ⟨h.2.1, h.2.2.1⟩
  have hQ : ∀ z ∈ register m k, -2 * (d + 1) ≤ CorrectedCellsBands.cross (A d) z := by
    intro z hz
    exact (CorrectedLQOppThreeRegisters.bounds m k hm z hz).1
  have hdet : CorrectedCellsBands.cross (A d) (B d) = 2 * d ^ 2 + 4 * d - 2 := by
    simp only [A, B, CorrectedCellsBands.cross]; ring
  have hfar : CorrectedCellsBands.cross (A d) (U d k + V d k) = 2 * d ^ 2 + 6 * d - 2 +
      2 * (k : ℤ) * (2 * d ^ 2 + 4 * d - 2) := by
    simp only [A, B, U, V, CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [tile_child m k] at hx
  apply foot_target _ _ (A d) (B d) (U d k) (V d k) x (2 * (d + 1)) (2 * d) hF hP hQ hnear hnearB
  · rwa [hdet]
  · rwa [hfar]
  · exact hx

end FLatticePaper.Tiles.CorrectedLQOppThreeSelect
