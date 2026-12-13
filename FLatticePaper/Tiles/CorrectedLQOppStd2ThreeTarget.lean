import FLatticePaper.Tiles.CorrectedLQOppStd2ThreeRegisters

/-! # Selecting the two copies of an even-first child

The transverse, horizontal and coordinate inequalities exclude the other
four pieces, leaving the unshifted even register and the odd copy at `V`.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppStd2ThreeTarget

open FLatticePaper.Farey FLatticePaper.Tiles Standard

/-- The four separation tests select the even copy at zero or the odd copy at `V`. -/
theorem select (P Q : Finset Site) (A B U V x : Site) (L pmin qmin qgmin amin : ℤ)
    (hP : ∀ z ∈ P, amin ≤ z.1 ∧ 0 ≤ z.2 ∧ -L ≤ CorrectedCellsBands.cross A z ∧ pmin ≤ CorrectedCellsBands.cross z B)
    (hQ : ∀ z ∈ Q, qmin ≤ CorrectedCellsBands.cross z B ∧ qgmin ≤ CorrectedCellsBands.cross A z)
    (hQfar : CorrectedCellsBands.cross x B < qmin + CorrectedCellsBands.cross A B ∨ CorrectedCellsBands.cross A x < qgmin + 2 * CorrectedCellsBands.cross A B)
    (hU : CorrectedCellsBands.cross x B < pmin + CorrectedCellsBands.cross U B ∨ (x - U).1 < amin ∨ (x - U).2 < 0)
    (hUB : CorrectedCellsBands.cross x B < pmin + CorrectedCellsBands.cross U B ∨ (x - (U + B)).1 < amin ∨ (x - (U + B)).2 < 0)
    (hVB : CorrectedCellsBands.cross A x < CorrectedCellsBands.cross A (V + B) - L)
    (hx : x ∈ CorrectedLQOppStd2ThreeStrips.child P Q A B U V) : x ∈ Q ∨ x - V ∈ P := by
  have kQ : CorrectedCellsBands.cross (x - (A + (B + B))) B = CorrectedCellsBands.cross x B - CorrectedCellsBands.cross A B := by
    simp only [CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]; ring
  have gQ : CorrectedCellsBands.cross A (x - (A + (B + B))) = CorrectedCellsBands.cross A x - 2 * CorrectedCellsBands.cross A B := by
    simp only [CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]; ring
  have kU : CorrectedCellsBands.cross (x - U) B = CorrectedCellsBands.cross x B - CorrectedCellsBands.cross U B := by
    simp only [CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub]; ring
  have kUB : CorrectedCellsBands.cross (x - (U + B)) B = CorrectedCellsBands.cross x B - CorrectedCellsBands.cross U B := by
    simp only [CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]; ring
  have gVB : CorrectedCellsBands.cross A (x - (V + B)) = CorrectedCellsBands.cross A x - CorrectedCellsBands.cross A (V + B) := by
    simp only [CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]; ring
  simp only [CorrectedLQOppStd2ThreeStrips.child, Finset.mem_union, mem_shift] at hx
  rcases hx with (((((h | h) | h) | h) | h) | h)
  · exact Or.inl h
  · obtain ⟨hq, hg⟩ := hQ _ h
    rw [kQ] at hq
    rw [gQ] at hg
    rcases hQfar with h | h <;> omega
  · obtain ⟨ha, hb, _, hk⟩ := hP _ h
    rw [kU] at hk
    rcases hU with h | h | h <;> omega
  · obtain ⟨ha, hb, _, hk⟩ := hP _ h
    rw [kUB] at hk
    rcases hUB with h | h | h <;> omega
  · exact Or.inr h
  · have hg := (hP _ h).2.2.1
    rw [gVB] at hg
    omega

end FLatticePaper.Tiles.CorrectedLQOppStd2ThreeTarget
