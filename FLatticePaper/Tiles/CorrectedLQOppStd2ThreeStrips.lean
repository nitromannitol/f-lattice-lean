import FLatticePaper.Tiles.CorrectedLQOppStd2ThreeBounds

/-! # Lower transverse bounds for even-first children

The six-piece even-first decomposition preserves a lower bound in the second
odd-period coordinate when each offset has nonnegative transverse shift.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppStd2ThreeStrips

open FLatticePaper.Farey FLatticePaper.Tiles Standard

/-- The six standard pieces of an even-first even child. -/
def child (P Q : Finset Site) (A B U V : Site) : Finset Site :=
  Q ∪ shift Q (A + (B + B)) ∪ shift P U ∪ shift P (U + B) ∪ shift P V ∪ shift P (V + B)

/-- The lower transverse bound survives one even-first child. -/
theorem child_lower (P Q : Finset Site) (A B U V : Site) (r : ℕ) (pmin qmin : ℤ)
    (hF : 0 ≤ CorrectedCellsBands.cross A B) (hU : 0 ≤ CorrectedCellsBands.cross U B) (hV : 0 ≤ CorrectedCellsBands.cross V B) (hmin : qmin ≤ pmin)
    (hP : ∀ z ∈ P, pmin ≤ CorrectedCellsBands.cross z B) (hQ : ∀ z ∈ Q, qmin ≤ CorrectedCellsBands.cross z B)
    (z : Site) (hz : z ∈ child P Q A B (U + (r : ℤ) • A) (V + (2 * (r : ℤ)) • B)) :
    qmin ≤ CorrectedCellsBands.cross z B := by
  have hr : 0 ≤ (r : ℤ) * CorrectedCellsBands.cross A B := mul_nonneg (by exact_mod_cast Nat.zero_le r) hF
  have kQ : CorrectedCellsBands.cross (z - (A + (B + B))) B = CorrectedCellsBands.cross z B - CorrectedCellsBands.cross A B := by
    simp only [CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]; ring
  let W := U + (r : ℤ) • A
  let Z := V + (2 * (r : ℤ)) • B
  have kW : CorrectedCellsBands.cross (z - W) B = CorrectedCellsBands.cross z B - CorrectedCellsBands.cross U B - (r : ℤ) * CorrectedCellsBands.cross A B := by
    simp only [W, CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have kWB : CorrectedCellsBands.cross (z - (W + B)) B = CorrectedCellsBands.cross z B - CorrectedCellsBands.cross U B - (r : ℤ) * CorrectedCellsBands.cross A B := by
    simp only [W, CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have kZ : CorrectedCellsBands.cross (z - Z) B = CorrectedCellsBands.cross z B - CorrectedCellsBands.cross V B := by
    simp only [Z, CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have kZB : CorrectedCellsBands.cross (z - (Z + B)) B = CorrectedCellsBands.cross z B - CorrectedCellsBands.cross V B := by
    simp only [Z, CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  simp only [child, Finset.mem_union, mem_shift] at hz
  change ((((z ∈ Q ∨ z - (A + (B + B)) ∈ Q) ∨ z - W ∈ P) ∨ z - (W + B) ∈ P) ∨ z - Z ∈ P) ∨
    z - (Z + B) ∈ P at hz
  rcases hz with (((((h | h) | h) | h) | h) | h)
  · exact hQ _ h
  · have h := hQ _ h
    rw [kQ] at h
    omega
  · have h := hP _ h
    rw [kW] at h
    nlinarith
  · have h := hP _ h
    rw [kWB] at h
    nlinarith
  · have h := hP _ h
    rw [kZ] at h
    omega
  · have h := hP _ h
    rw [kZB] at h
    omega

/-- Iterated even-first children retain the original lower transverse bound. -/
theorem register_lower (P : Finset Site) (Q : ℕ → Finset Site) (A B U V : Site) (pmin qmin : ℤ)
    (hF : 0 ≤ CorrectedCellsBands.cross A B) (hU : 0 ≤ CorrectedCellsBands.cross U B) (hV : 0 ≤ CorrectedCellsBands.cross V B) (hmin : qmin ≤ pmin)
    (hP : ∀ z ∈ P, pmin ≤ CorrectedCellsBands.cross z B) (hQ : ∀ z ∈ Q 0, qmin ≤ CorrectedCellsBands.cross z B)
    (hstep : ∀ r, Q (r + 1) = child P (Q r) A B
      (U + (r : ℤ) • A) (V + (2 * (r : ℤ)) • B)) :
    ∀ r z, z ∈ Q r → qmin ≤ CorrectedCellsBands.cross z B := by
  intro r
  induction r with
  | zero => exact hQ
  | succ r ih =>
    intro z hz
    rw [hstep r] at hz
    exact child_lower P (Q r) A B U V r pmin qmin hF hU hV hmin hP ih z hz

/-- A lower horizontal strip also survives an even-first child. -/
theorem child_horizontal_lower (P Q : Finset Site) (A B U V : Site) (r : ℕ) (pmin qmin : ℤ)
    (hF : 0 ≤ CorrectedCellsBands.cross A B) (hU : qmin ≤ pmin + CorrectedCellsBands.cross A U)
    (hV : qmin ≤ pmin + CorrectedCellsBands.cross A V)
    (hP : ∀ z ∈ P, pmin ≤ CorrectedCellsBands.cross A z) (hQ : ∀ z ∈ Q, qmin ≤ CorrectedCellsBands.cross A z)
    (z : Site) (hz : z ∈ child P Q A B (U + (r : ℤ) • A) (V + (2 * (r : ℤ)) • B)) :
    qmin ≤ CorrectedCellsBands.cross A z := by
  have hr : 0 ≤ (r : ℤ) * CorrectedCellsBands.cross A B := mul_nonneg (by exact_mod_cast Nat.zero_le r) hF
  have gQ : CorrectedCellsBands.cross A (z - (A + (B + B))) = CorrectedCellsBands.cross A z - 2 * CorrectedCellsBands.cross A B := by
    simp only [CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]; ring
  let W := U + (r : ℤ) • A
  let Z := V + (2 * (r : ℤ)) • B
  have gW : CorrectedCellsBands.cross A (z - W) = CorrectedCellsBands.cross A z - CorrectedCellsBands.cross A U := by
    simp only [W, CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have gWB : CorrectedCellsBands.cross A (z - (W + B)) = CorrectedCellsBands.cross A z - CorrectedCellsBands.cross A U - CorrectedCellsBands.cross A B := by
    simp only [W, CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have gZ : CorrectedCellsBands.cross A (z - Z) = CorrectedCellsBands.cross A z - CorrectedCellsBands.cross A V - 2 * (r : ℤ) * CorrectedCellsBands.cross A B := by
    simp only [Z, CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have gZB : CorrectedCellsBands.cross A (z - (Z + B)) = CorrectedCellsBands.cross A z - CorrectedCellsBands.cross A V -
      2 * (r : ℤ) * CorrectedCellsBands.cross A B - CorrectedCellsBands.cross A B := by
    simp only [Z, CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  simp only [child, Finset.mem_union, mem_shift] at hz
  change ((((z ∈ Q ∨ z - (A + (B + B)) ∈ Q) ∨ z - W ∈ P) ∨ z - (W + B) ∈ P) ∨ z - Z ∈ P) ∨
    z - (Z + B) ∈ P at hz
  rcases hz with (((((h | h) | h) | h) | h) | h)
  · exact hQ _ h
  · have h := hQ _ h
    rw [gQ] at h
    omega
  · have h := hP _ h
    rw [gW] at h
    omega
  · have h := hP _ h
    rw [gWB] at h
    omega
  · have h := hP _ h
    rw [gZ] at h
    nlinarith
  · have h := hP _ h
    rw [gZB] at h
    nlinarith

/-- Iterated even-first children retain a lower horizontal strip. -/
theorem register_horizontal_lower (P : Finset Site) (Q : ℕ → Finset Site) (A B U V : Site) (pmin qmin : ℤ)
    (hF : 0 ≤ CorrectedCellsBands.cross A B) (hU : qmin ≤ pmin + CorrectedCellsBands.cross A U) (hV : qmin ≤ pmin + CorrectedCellsBands.cross A V)
    (hP : ∀ z ∈ P, pmin ≤ CorrectedCellsBands.cross A z) (hQ : ∀ z ∈ Q 0, qmin ≤ CorrectedCellsBands.cross A z)
    (hstep : ∀ r, Q (r + 1) = child P (Q r) A B
      (U + (r : ℤ) • A) (V + (2 * (r : ℤ)) • B)) :
    ∀ r z, z ∈ Q r → qmin ≤ CorrectedCellsBands.cross A z := by
  intro r
  induction r with
  | zero => exact hQ
  | succ r ih =>
    intro z hz
    rw [hstep r] at hz
    exact child_horizontal_lower P (Q r) A B U V r pmin qmin hF hU hV hP ih z hz

end FLatticePaper.Tiles.CorrectedLQOppStd2ThreeStrips
