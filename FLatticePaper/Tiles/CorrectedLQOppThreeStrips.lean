import FLatticePaper.Tiles.CorrectedLQOppThreeBaseBounds

/-! # Strip bounds for the even registers after a first exit

The six-piece even-child decomposition preserves a lower horizontal bound and
advances the upper transverse bound by one odd-tile determinant.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppThreeStrips

open FLatticePaper.Farey FLatticePaper.Tiles Standard

/-- The six standard pieces of an odd-first even child. -/
def child (P Q : Finset Site) (A B U V : Site) : Finset Site :=
  shift Q A ∪ shift Q (B + B) ∪ P ∪ shift P B ∪ shift P (U + V) ∪ shift P (U + V + B)

/-- The two strip estimates propagate through one odd-first even child. -/
theorem child_bounds (P Q : Finset Site) (A B U V : Site) (r : ℕ) (L M d : ℤ)
    (hF : 0 ≤ CorrectedCellsBands.cross A B) (hM : d - 3 ≤ M) (hC : 2 ≤ CorrectedCellsBands.cross U B)
    (hV : CorrectedCellsBands.cross V B = -2)
    (hUV : 0 ≤ CorrectedCellsBands.cross A (U + V))
    (hP : ∀ z ∈ P, -L ≤ CorrectedCellsBands.cross A z ∧ CorrectedCellsBands.cross z B ≤ CorrectedCellsBands.cross A B + d - 1)
    (hQ : ∀ z ∈ Q, -L ≤ CorrectedCellsBands.cross A z ∧ CorrectedCellsBands.cross z B ≤ CorrectedCellsBands.cross U B + (r : ℤ) * CorrectedCellsBands.cross A B + M)
    (z : Site) (hz : z ∈ child P Q A B (U + (r : ℤ) • A) (V + (2 * (r : ℤ)) • B)) :
    -L ≤ CorrectedCellsBands.cross A z ∧ CorrectedCellsBands.cross z B ≤ CorrectedCellsBands.cross U B + ((r : ℤ) + 1) * CorrectedCellsBands.cross A B + M := by
  have hr : 0 ≤ (r : ℤ) * CorrectedCellsBands.cross A B := mul_nonneg (by exact_mod_cast Nat.zero_le r) hF
  have gA : CorrectedCellsBands.cross A (z - A) = CorrectedCellsBands.cross A z := by
    simp only [CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub]; ring
  have kA : CorrectedCellsBands.cross (z - A) B = CorrectedCellsBands.cross z B - CorrectedCellsBands.cross A B := by
    simp only [CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub]; ring
  have gB : CorrectedCellsBands.cross A (z - B) = CorrectedCellsBands.cross A z - CorrectedCellsBands.cross A B := by
    simp only [CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub]; ring
  have kB : CorrectedCellsBands.cross (z - B) B = CorrectedCellsBands.cross z B := by
    simp only [CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub]; ring
  have g2B : CorrectedCellsBands.cross A (z - (B + B)) = CorrectedCellsBands.cross A z - 2 * CorrectedCellsBands.cross A B := by
    simp only [CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]; ring
  have k2B : CorrectedCellsBands.cross (z - (B + B)) B = CorrectedCellsBands.cross z B := by
    simp only [CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]; ring
  let W := U + (r : ℤ) • A + (V + (2 * (r : ℤ)) • B)
  have gW : CorrectedCellsBands.cross A (z - W) = CorrectedCellsBands.cross A z - CorrectedCellsBands.cross A (U + V) - 2 * (r : ℤ) * CorrectedCellsBands.cross A B := by
    simp only [W, CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have kW : CorrectedCellsBands.cross (z - W) B = CorrectedCellsBands.cross z B - CorrectedCellsBands.cross U B - (r : ℤ) * CorrectedCellsBands.cross A B + 2 := by
    simp only [W, CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hV ⊢
    nlinarith [hV]
  have gWB : CorrectedCellsBands.cross A (z - (W + B)) = CorrectedCellsBands.cross A z - CorrectedCellsBands.cross A (U + V) -
      2 * (r : ℤ) * CorrectedCellsBands.cross A B - CorrectedCellsBands.cross A B := by
    simp only [W, CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have kWB : CorrectedCellsBands.cross (z - (W + B)) B = CorrectedCellsBands.cross z B - CorrectedCellsBands.cross U B - (r : ℤ) * CorrectedCellsBands.cross A B + 2 := by
    simp only [W, CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hV ⊢
    nlinarith [hV]
  simp only [child, Finset.mem_union, mem_shift] at hz
  change ((((z - A ∈ Q ∨ z - (B + B) ∈ Q) ∨ z ∈ P) ∨ z - B ∈ P) ∨ z - W ∈ P) ∨ z - (W + B) ∈ P at hz
  rcases hz with (((((h | h) | h) | h) | h) | h)
  · obtain ⟨hg, hk⟩ := hQ _ h
    rw [gA] at hg
    rw [kA] at hk
    exact ⟨hg, by nlinarith only [hk]⟩
  · obtain ⟨hg, hk⟩ := hQ _ h
    rw [g2B] at hg
    rw [k2B] at hk
    exact ⟨by linarith only [hg, hF], by nlinarith only [hk, hF]⟩
  · obtain ⟨hg, hk⟩ := hP _ h
    exact ⟨hg, by nlinarith only [hk, hr, hM, hC]⟩
  · obtain ⟨hg, hk⟩ := hP _ h
    rw [gB] at hg
    rw [kB] at hk
    exact ⟨by linarith only [hg, hF], by nlinarith only [hk, hr, hM, hC]⟩
  · obtain ⟨hg, hk⟩ := hP _ h
    rw [gW] at hg
    rw [kW] at hk
    exact ⟨by nlinarith only [hg, hUV, hr], by nlinarith only [hk, hM]⟩
  · obtain ⟨hg, hk⟩ := hP _ h
    rw [gWB] at hg
    rw [kWB] at hk
    exact ⟨by nlinarith only [hg, hUV, hr, hF], by nlinarith only [hk, hM]⟩

/-- Iterating the six-piece decomposition gives strip bounds at every register. -/
theorem register_bounds (P : Finset Site) (Q : ℕ → Finset Site) (A B U V : Site) (L M d : ℤ)
    (hF : 0 ≤ CorrectedCellsBands.cross A B) (hM : d - 3 ≤ M) (hC : 2 ≤ CorrectedCellsBands.cross U B)
    (hV : CorrectedCellsBands.cross V B = -2) (hUV : 0 ≤ CorrectedCellsBands.cross A (U + V))
    (hP : ∀ z ∈ P, -L ≤ CorrectedCellsBands.cross A z ∧ CorrectedCellsBands.cross z B ≤ CorrectedCellsBands.cross A B + d - 1)
    (hQ : ∀ z ∈ Q 0, -L ≤ CorrectedCellsBands.cross A z ∧ CorrectedCellsBands.cross z B ≤ CorrectedCellsBands.cross U B + M)
    (hstep : ∀ r, Q (r + 1) = child P (Q r) A B
      (U + (r : ℤ) • A) (V + (2 * (r : ℤ)) • B)) :
    ∀ r z, z ∈ Q r → -L ≤ CorrectedCellsBands.cross A z ∧ CorrectedCellsBands.cross z B ≤ CorrectedCellsBands.cross U B + (r : ℤ) * CorrectedCellsBands.cross A B + M := by
  intro r
  induction r with
  | zero =>
    intro z hz
    simpa only [Nat.cast_zero, zero_mul, add_zero] using hQ z hz
  | succ r ih =>
    intro z hz
    rw [hstep r] at hz
    have h := child_bounds P (Q r) A B U V r L M d hF hM hC hV hUV hP ih z hz
    simpa only [Nat.cast_add, Nat.cast_one] using h

end FLatticePaper.Tiles.CorrectedLQOppThreeStrips
