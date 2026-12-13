import FLatticePaper.Tiles.LOppContact
import FLatticePaper.Tiles.CorrectedLQThreesHeadFrame

/-! # Base-predecessor frame after an exit two

The all-twos guard leaves only nonempty pure-three base predecessors. Their
periods and the two selected subcopy offsets are recorded in the even-tile
frame.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppStd2BaseFrame

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily LCorrecProps SurgicalDict

/-- An all-twos predecessor followed by two fails the all-twos exclusion. -/
theorem all_twos_after_exit (v : Word) (hv : ∀ d ∈ v, d = Digit.two) :
    (v ++ [Digit.two]).all (fun d => decide (d = Digit.two)) = true := by
  apply List.all_eq_true.2
  intro d hd
  simp only [List.mem_append, List.mem_singleton] at hd
  rcases hd with hd | rfl
  · simp [hv d hd]
  · decide

/-- Among base predecessors, the all-twos guard permits only nonempty pure-three words. -/
theorem base_predecessor (v : Word) (hv : IsBase v)
    (hguard : (v ++ [Digit.two]).all (fun d => decide (d = Digit.two)) = false) :
    ∃ m : ℕ, 1 ≤ m ∧ v = List.replicate m Digit.three := by
  have hne : v ≠ [] := by
    intro h
    subst v
    simp at hguard
  rcases hv with hnil | hthree | htwo
  · exact (hne hnil).elim
  · refine ⟨v.length, ?_, List.eq_replicate_iff.2 ⟨rfl, hthree⟩⟩
    cases v with
    | nil => exact (hne rfl).elim
    | cons d rest => simp
  · have hall := all_twos_after_exit v htwo
    rw [hall] at hguard
    cases hguard

/-- Ending in three requires a nonempty trailing run after the exit two. -/
theorem trailing_nonzero (v : Word) (k : ℕ)
    (hlast : (v ++ [Digit.two] ++ List.replicate k Digit.three).getLast? = some Digit.three) : 1 ≤ k := by
  cases k with
  | zero => simp at hlast
  | succ k => omega

/-- The four parent periods for a pure-three predecessor and exit two. -/
theorem periods (m k : ℕ) :
    let u := List.replicate m Digit.three ++ [Digit.two] ++ List.replicate k Digit.three
    let d : ℤ := 2 * m + 2
    let A : Site := (2 * d, 2)
    let B : Site := (1 - d, d + 1)
    let U : Site := (d - 1, 1)
    let V : Site := (2 - d, d)
    vP1 u = A ∧ vP2 u = B ∧ vQ1 u = U + (k : ℤ) • A ∧ vQ2 u = V + (2 * (k : ℤ)) • B := by
  dsimp only
  have hp := JointRot.parents_append_threes (List.replicate m Digit.three ++ [Digit.two]) k
  simp only [vP1, vP2, vQ1, vQ2]
  rw [hp, parentsAt_append_singleton, BaseTileProps.parents_three]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Prod.ext <;>
    simp [Parents.step, Parents.current, Parents.combine, texV1Odd, texV1Even, texV2] <;> ring

/-- In the even phase, the selected Q and P offsets for both signs. -/
theorem selected_offsets (u : Word) (hphase : W1Odd u = false) :
    q0Off u (CorrectedLQOpp.oppSub true) = 0 ∧ q0Off u (CorrectedLQOpp.oppSub false) = vP1 u + vP2 u + vP2 u ∧
      CorrectedLQOppStd2.pSubOff u true = vQ2 u ∧ CorrectedLQOppStd2.pSubOff u false = vQ1 u + vP2 u := by
  simp [CorrectedLQOpp.oppSub, CorrectedLQOppStd2.pSubOff, q0Off, offsetQ0, hphase]

/-- A pure-three predecessor followed by two has even phase throughout the trailing run. -/
theorem phase (m k : ℕ) :
    W1Odd (List.replicate m Digit.three ++ [Digit.two] ++ List.replicate k Digit.three) = false := by
  rw [JointRot.W1Odd_append_replicate _ _ _ (by decide), ConnectedAltL.W1Odd_snoc_two]
  simp [W1Odd, BaseTileProps.phase_three]

end FLatticePaper.Tiles.CorrectedLQOppStd2BaseFrame
