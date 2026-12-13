import FLatticePaper.Tiles.CorrectedLQThreesHeadBandTransport
import FLatticePaper.Tiles.CorrectedLQ
import FLatticePaper.Tiles.CorrectedHeadColumn

/-! # Periods and positive head positions after an exit from threes

The two exits from a pure word of threes determine the periods of the even
tile and the initial offset and step of its positive head column.
-/

namespace FLatticePaper.Tiles.CorrectedLQThreesHeadFrame

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily LCorrecProps SurgicalWeak SurgicalAlt SurgicalDict
open ConnectedAltL CorrectedLQ

/-- The number of trailing threes after an exit from a word. -/
theorem trailing_count (v : Word) (s : Digit) (hs : s ≠ Digit.three) (k : ℕ) :
    trailingCount Digit.three (v ++ [s] ++ List.replicate k Digit.three) = k := by
  induction k with
  | zero => simp [JointRot.trailingCount_snoc, hs]
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, JointRot.trailingCount_snoc, ih]
    simp

/-- The periods, positive head and adjacent displacement after the first exit. -/
theorem exit_one (m k i : ℕ) :
    let w := List.replicate m Digit.three ++ [Digit.one] ++ List.replicate k Digit.three
    let d : ℤ := 2 * m + 2
    let n : ℤ := k + 1
    let U : Site := (d + 1 + 2 * d * n, 1 + 2 * n)
    let B : Site := (1 - d, d + 1)
    texV1Even (SiteInduction.curE w) = U ∧
      texV2 (SiteInduction.curE w) = (U.2 - U.1, U.1 + U.2) ∧
      eHeadPos w true i = U - ((2 * d, 2) : Site) + ((i : ℤ) + 1) • B ∧
      adjAlt (w ++ [Digit.three]) true = U + B := by
  dsimp only
  let v := List.replicate m Digit.three
  let w := v ++ [Digit.one] ++ List.replicate k Digit.three
  let d : ℤ := 2 * m + 2
  let n : ℤ := k + 1
  let U : Site := (d + 1 + 2 * d * n, 1 + 2 * n)
  let B : Site := (1 - d, d + 1)
  change texV1Even (SiteInduction.curE w) = U ∧
    texV2 (SiteInduction.curE w) = (U.2 - U.1, U.1 + U.2) ∧
    eHeadPos w true i = U - ((2 * d, 2) : Site) + ((i : ℤ) + 1) • B ∧
    adjAlt (w ++ [Digit.three]) true = U + B
  have hpre : stripTrailing Digit.three w = v ++ [Digit.one] :=
    JointRot.strip_of_defined _ _ (by decide) v k
  have hcnt : trailingCount Digit.three w = k := trailing_count v Digit.one (by decide) k
  have hphase : W1Odd w = true := by
    rw [JointRot.W1Odd_append_replicate _ _ _ (by decide), W1Odd_snoc_one]
    simp [v, W1Odd, BaseTileProps.phase_three]
  have hp := JointRot.parents_append_threes (v ++ [Digit.one]) k
  have hvp := BaseTileProps.parents_three m
  change parentsAt v = _ at hvp
  have hU : texV1Even (SiteInduction.curE w) = U := by
    change texV1Even ((parentsAt w).current .even) = U
    rw [hp, parentsAt_append_singleton, hvp]
    apply Prod.ext <;> simp [U, d, n, Parents.step, Parents.current, Parents.combine, texV1Even] <;> ring
  have hV : texV2 (SiteInduction.curE w) = (U.2 - U.1, U.1 + U.2) := by
    change texV2 ((parentsAt w).current .even) = _
    rw [hp, parentsAt_append_singleton, hvp]
    apply Prod.ext <;> simp [U, d, n, Parents.step, Parents.current, Parents.combine, texV2] <;> ring
  have hpos : eHeadPos w true i = U - ((2 * d, 2) : Site) + ((i : ℤ) + 1) • B := by
    unfold eHeadPos
    simp only [evenLInitOff, if_true, q0Off]
    rw [hcnt, hphase, hpre]
    simp only [altOff, vP1, vP2, vQ1, vQ2]
    rw [hp, parentsAt_append_singleton, hvp]
    apply Prod.ext <;> simp [U, B, d, n, evenKCoeff, SurgicalDict.offsetQ0, coeffOff,
      Parents.step, Parents.current, Parents.combine, texV1Odd, texV1Even, texV2] <;> ring
  have hB : vP2 (w ++ [Digit.three]) = B := by
    rw [vP2, parentsAt_append_singleton]
    change texV2 (parentsAt w).odd = B
    rw [hp, parentsAt_append_singleton, hvp]
    apply Prod.ext <;> simp [B, d, Parents.step, Parents.current, Parents.combine, texV2] <;> ring
  have hQ : vQ1 (w ++ [Digit.three]) = U := by
    rw [vQ1, parentsAt_append_singleton]
    exact hU
  have hadj : adjAlt (w ++ [Digit.three]) true = U + B := by
    rw [adjAlt, hB, hQ, W1Odd_snoc_three, hphase]
    simp [altShifts]
  exact ⟨hU, hV, hpos, hadj⟩

/-- The periods, positive head and adjacent displacement after the second exit. -/
theorem exit_two (m k i : ℕ) :
    let w := List.replicate m Digit.three ++ [Digit.two] ++ List.replicate k Digit.three
    let d : ℤ := 2 * m + 2
    let n : ℤ := k + 1
    let U : Site := (d - 1 + 2 * d * n, 1 + 2 * n)
    let B : Site := (1 - d, d + 1)
    texV1Even (SiteInduction.curE w) = U ∧
      texV2 (SiteInduction.curE w) = (U.2 - U.1, U.1 + U.2) ∧
      eHeadPos w true i = ((1, -1) : Site) + ((i : ℤ) + 1) • B ∧
      adjAlt (w ++ [Digit.three]) true = -U + B := by
  dsimp only
  let v := List.replicate m Digit.three
  let w := v ++ [Digit.two] ++ List.replicate k Digit.three
  let d : ℤ := 2 * m + 2
  let n : ℤ := k + 1
  let U : Site := (d - 1 + 2 * d * n, 1 + 2 * n)
  let B : Site := (1 - d, d + 1)
  change texV1Even (SiteInduction.curE w) = U ∧
    texV2 (SiteInduction.curE w) = (U.2 - U.1, U.1 + U.2) ∧
    eHeadPos w true i = ((1, -1) : Site) + ((i : ℤ) + 1) • B ∧
    adjAlt (w ++ [Digit.three]) true = -U + B
  have hpre : stripTrailing Digit.three w = v ++ [Digit.two] :=
    JointRot.strip_of_defined _ _ (by decide) v k
  have hcnt : trailingCount Digit.three w = k := trailing_count v Digit.two (by decide) k
  have hphase : W1Odd w = false := by
    rw [JointRot.W1Odd_append_replicate _ _ _ (by decide), W1Odd_snoc_two]
    simp [v, W1Odd, BaseTileProps.phase_three]
  have hp := JointRot.parents_append_threes (v ++ [Digit.two]) k
  have hvp := BaseTileProps.parents_three m
  change parentsAt v = _ at hvp
  have hU : texV1Even (SiteInduction.curE w) = U := by
    change texV1Even ((parentsAt w).current .even) = U
    rw [hp, parentsAt_append_singleton, hvp]
    apply Prod.ext <;> simp [U, d, n, Parents.step, Parents.current, Parents.combine, texV1Even] <;> ring
  have hV : texV2 (SiteInduction.curE w) = (U.2 - U.1, U.1 + U.2) := by
    change texV2 ((parentsAt w).current .even) = _
    rw [hp, parentsAt_append_singleton, hvp]
    apply Prod.ext <;> simp [U, d, n, Parents.step, Parents.current, Parents.combine, texV2] <;> ring
  have hpos : eHeadPos w true i = ((1, -1) : Site) + ((i : ℤ) + 1) • B := by
    unfold eHeadPos
    simp only [evenLInitOff, if_true, q0Off]
    rw [hcnt, hphase, hpre]
    simp only [altOff, vP1, vP2, vQ1, vQ2]
    rw [hp, parentsAt_append_singleton, hvp]
    apply Prod.ext <;> simp [B, d, evenKCoeff, SurgicalDict.offsetQ0, coeffOff,
      Parents.step, Parents.current, Parents.combine, texV1Odd, texV1Even, texV2] <;> ring
  have hB : vP2 (w ++ [Digit.three]) = B := by
    rw [vP2, parentsAt_append_singleton]
    change texV2 (parentsAt w).odd = B
    rw [hp, parentsAt_append_singleton, hvp]
    apply Prod.ext <;> simp [B, d, Parents.step, Parents.current, Parents.combine, texV2] <;> ring
  have hQ : vQ1 (w ++ [Digit.three]) = U := by
    rw [vQ1, parentsAt_append_singleton]
    exact hU
  have hadj : adjAlt (w ++ [Digit.three]) true = -U + B := by
    rw [adjAlt, hB, hQ, W1Odd_snoc_three, hphase]
    simp [altShifts]
  exact ⟨hU, hV, hpos, hadj⟩

end FLatticePaper.Tiles.CorrectedLQThreesHeadFrame
