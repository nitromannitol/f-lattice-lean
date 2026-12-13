import FLatticePaper.Tiles.FamilyWalks
import FLatticePaper.Tiles.StackedPaths
import FLatticePaper.Tiles.WalkDecomp
import FLatticePaper.Tiles.BaseCaseTiling

/-! # The facing paths of the repeated-q family

The two walks use the horizontal facing displacement. Their intersection is
computed directly from the rows of the actual boundary walks.
-/

namespace FLatticePaper.Tiles.RepeatedQFacing

open FLatticePaper.Tiles

/-- The forward and reversed boundary words agree for `q^(m+1) p`. -/
theorem reversed_path_eq (m : ℕ) :
    StackedPaths.Dp (List.replicate (m + 1) Letter.q ++ [Letter.p]) =
      StackedPaths.Bp (List.replicate (m + 1) Letter.q ++ [Letter.p]) := by
  simp only [StackedPaths.Dp, StackedPaths.Bp, FamilyWalks.gH_q_pow_p]
  have hs := flat_shift m
  have hr := flat_reverse m
  have h2 : (List.replicate m [Unit4.one, Unit4.i]).flatten ++ [Unit4.one, Unit4.one] =
      Unit4.one :: ((List.replicate m [Unit4.i, Unit4.one]).flatten ++ [Unit4.one]) := by
    rw [show [Unit4.one, Unit4.one] = [Unit4.one] ++ [Unit4.one] from rfl,
      ← List.append_assoc, hs]
    simp
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, hr,
    List.append_assoc, List.cons_append]
  rw [h2]

/-- Rows of an alternating north-east walk followed by one east step. -/
theorem walk_alternating_rows (m : ℕ) (c z : GInt) :
    z ∈ F2Word.walk c ((List.replicate m [Unit4.i, Unit4.one]).flatten ++ [Unit4.one]) ↔
      (0 ≤ z.1 - c.1 ∧ z.1 - c.1 ≤ (m : ℤ) ∧ z.2 - c.2 = z.1 - c.1) ∨
      (0 ≤ z.1 - c.1 ∧ z.1 - c.1 < (m : ℤ) ∧ z.2 - c.2 = z.1 - c.1 + 1) ∨
      (z.1 = c.1 + (m : ℤ) + 1 ∧ z.2 = c.2 + (m : ℤ)) := by
  induction m generalizing c with
  | zero =>
    simp [WalkDecomp.walk_cons, WalkDecomp.walk_nil, Unit4.vec, Prod.ext_iff]; omega
  | succ m ih =>
    have he : (List.replicate (m + 1) [Unit4.i, Unit4.one]).flatten ++ [Unit4.one] =
        Unit4.i :: Unit4.one ::
          ((List.replicate m [Unit4.i, Unit4.one]).flatten ++ [Unit4.one]) := by
      simp [List.replicate_succ, List.flatten_cons]
    rw [he, WalkDecomp.walk_cons, List.mem_cons, WalkDecomp.walk_cons, List.mem_cons, ih]
    simp only [Unit4.vec, Prod.fst_add, Prod.snd_add, Prod.ext_iff, Nat.cast_succ]
    omega

/-- The bottom walk has two points in each row, plus its two outer endpoints. -/
theorem bottom_walk_rows (m : ℕ) (z : GInt) :
    z ∈ F2Word.walk 0 (StackedPaths.Bp (List.replicate (m + 1) Letter.q ++ [Letter.p])) ↔
      z = (0, 0) ∨ z = (1, 0) ∨
      (0 ≤ z.2 ∧ z.2 ≤ (m : ℤ) ∧ z.1 = z.2 + 2) ∨
      (1 ≤ z.2 ∧ z.2 ≤ (m : ℤ) ∧ z.1 = z.2 + 1) ∨
      z = ((m : ℤ) + 3, (m : ℤ)) := by
  rw [StackedPaths.Bp, FamilyWalks.gH_q_pow_p]
  change z ∈ F2Word.walk 0 (Unit4.one :: Unit4.one ::
    ((List.replicate m [Unit4.i, Unit4.one]).flatten ++ [Unit4.one])) ↔ _
  rw [WalkDecomp.walk_cons, List.mem_cons, WalkDecomp.walk_cons, List.mem_cons,
    walk_alternating_rows]
  simp only [Unit4.vec, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, Prod.ext_iff]
  omega

/-- The corrected facing intersection, expressed by integer row coordinates. -/
theorem facing_intersection_rows (m : ℕ) (z : GInt) :
    (z ∈ F2Word.walk 0 (StackedPaths.Bp (List.replicate (m + 1) Letter.q ++ [Letter.p])) ∧
      z - (1, 0) ∈ F2Word.walk 0
        (StackedPaths.Dp (List.replicate (m + 1) Letter.q ++ [Letter.p]))) ↔
      z = (1, 0) ∨ z = ((m : ℤ) + 3, (m : ℤ)) ∨
        (0 ≤ z.2 ∧ z.2 ≤ (m : ℤ) ∧ z.1 = z.2 + 2) := by
  rw [reversed_path_eq, bottom_walk_rows, bottom_walk_rows]
  simp only [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
  omega

/-- The two endpoints and the diagonal row points give the exact facing set. -/
theorem facing_intersection (m : ℕ) (z : GInt) :
    (z ∈ F2Word.walk 0 (StackedPaths.Bp (List.replicate (m + 1) Letter.q ++ [Letter.p])) ∧
      z - (1, 0) ∈ F2Word.walk 0
        (StackedPaths.Dp (List.replicate (m + 1) Letter.q ++ [Letter.p]))) ↔
      z = (1, 0) ∨ z = ((m : ℤ) + 3, (m : ℤ)) ∨
        ∃ j : ℕ, j ≤ m ∧ z = ((j : ℤ) + 2, (j : ℤ)) := by
  rw [facing_intersection_rows]
  constructor
  · rintro (h | h | ⟨h0, hm, hx⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have hj : ((Int.toNat z.2 : ℕ) : ℤ) = z.2 := Int.toNat_of_nonneg h0
      refine Or.inr (Or.inr ⟨z.2.toNat, ?_, ?_⟩)
      · omega
      · apply Prod.ext <;> omega
  · rintro (h | h | ⟨j, hj, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · right
      right
      rw [h]
      constructor
      · exact Int.natCast_nonneg j
      · constructor
        · change (j : ℤ) ≤ (m : ℤ)
          exact_mod_cast hj
        · trivial

/-- For `m = 0`, all three consecutive vertices occur. -/
theorem facing_intersection_zero (z : GInt) :
    (z ∈ F2Word.walk 0 (StackedPaths.Bp [Letter.q, Letter.p]) ∧
      z - (1, 0) ∈ F2Word.walk 0 (StackedPaths.Dp [Letter.q, Letter.p])) ↔
      z = (1, 0) ∨ z = (2, 0) ∨ z = (3, 0) := by
  simpa [or_left_comm, or_comm, or_assoc] using facing_intersection 0 z

end FLatticePaper.Tiles.RepeatedQFacing
