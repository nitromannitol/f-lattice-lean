import FLatticePaper.Tiles.CorrectedLQOppThreeRegisters

/-! # Selecting the even-register piece of an odd-first child

Two sets of geometric inequalities select the first even-register copy from
the six-piece child: transverse separation for heads, and horizontal and
coordinate separation for stems and bridges.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppThreeTarget

open FLatticePaper.Farey FLatticePaper.Tiles Standard

/-- A point separated transversely from the near pieces and horizontally from the far pieces is in the first copy. -/
theorem head_target (P Q : Finset Site) (A B U V x : Site) (pmax qmax width : ℤ)
    (hP : ∀ z ∈ P, z.1 ≤ width ∧ CorrectedCellsBands.cross z B ≤ pmax)
    (hQ : ∀ z ∈ Q, CorrectedCellsBands.cross z B ≤ qmax)
    (hq : qmax < CorrectedCellsBands.cross x B) (hp : pmax < CorrectedCellsBands.cross x B)
    (hfar : width < (x - (U + V)).1) (hfarB : width < (x - (U + V + B)).1)
    (hx : x ∈ CorrectedLQOppThreeStrips.child P Q A B U V) : x - A ∈ Q := by
  have kB : CorrectedCellsBands.cross (x - B) B = CorrectedCellsBands.cross x B := by
    simp only [CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub]; ring
  have k2B : CorrectedCellsBands.cross (x - (B + B)) B = CorrectedCellsBands.cross x B := by
    simp only [CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]; ring
  simp only [CorrectedLQOppThreeStrips.child, Finset.mem_union, mem_shift] at hx
  rcases hx with (((((h | h) | h) | h) | h) | h)
  · exact h
  · have hk := hQ _ h
    rw [k2B] at hk
    omega
  · have hk := (hP _ h).2
    omega
  · have hk := (hP _ h).2
    rw [kB] at hk
    omega
  · have hh := (hP _ h).1
    omega
  · have hh := (hP _ h).1
    omega

/-- A point separated horizontally from the far pieces and by its first coordinate from the near odd copies is in the first copy. -/
theorem foot_target (P Q : Finset Site) (A B U V x : Site) (L width : ℤ)
    (hF : 0 ≤ CorrectedCellsBands.cross A B) (hP : ∀ z ∈ P, z.1 ≤ width ∧ -L ≤ CorrectedCellsBands.cross A z)
    (hQ : ∀ z ∈ Q, -L ≤ CorrectedCellsBands.cross A z)
    (hnear : width < x.1) (hnearB : width < (x - B).1)
    (hfarQ : CorrectedCellsBands.cross A x < 2 * CorrectedCellsBands.cross A B - L)
    (hfarP : CorrectedCellsBands.cross A x < CorrectedCellsBands.cross A (U + V) - L)
    (hx : x ∈ CorrectedLQOppThreeStrips.child P Q A B U V) : x - A ∈ Q := by
  have g2B : CorrectedCellsBands.cross A (x - (B + B)) = CorrectedCellsBands.cross A x - 2 * CorrectedCellsBands.cross A B := by
    simp only [CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]; ring
  have gUV : CorrectedCellsBands.cross A (x - (U + V)) = CorrectedCellsBands.cross A x - CorrectedCellsBands.cross A (U + V) := by
    simp only [CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]; ring
  have gUVB : CorrectedCellsBands.cross A (x - (U + V + B)) = CorrectedCellsBands.cross A x - CorrectedCellsBands.cross A (U + V) - CorrectedCellsBands.cross A B := by
    simp only [CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]; ring
  simp only [CorrectedLQOppThreeStrips.child, Finset.mem_union, mem_shift] at hx
  rcases hx with (((((h | h) | h) | h) | h) | h)
  · exact h
  · have hg := hQ _ h
    rw [g2B] at hg
    omega
  · have hg := (hP _ h).1
    omega
  · have hg := (hP _ h).1
    omega
  · have hg := (hP _ h).2
    rw [gUV] at hg
    omega
  · have hg := (hP _ h).2
    rw [gUVB] at hg
    omega

end FLatticePaper.Tiles.CorrectedLQOppThreeTarget
