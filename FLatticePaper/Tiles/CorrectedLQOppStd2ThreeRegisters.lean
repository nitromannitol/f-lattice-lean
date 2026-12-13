import FLatticePaper.Tiles.CorrectedLQOppStd2ThreeStrips
import FLatticePaper.Tiles.CorrectedLQOppStd2BaseFrame

/-! # Even registers following an exit two from threes

The original even tile is the zeroth register. Each subsequent register is the
even-first even child of the fixed odd base tile and the preceding register.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppStd2ThreeRegisters

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily LCorrecProps ConnectedAltL
open CorrectedLQOppStd2ThreeStrips CorrectedLQOppStd2ThreeBounds

/-- A nonempty run of threes followed by two and a further run of threes. -/
def word (m k : ℕ) : Word := List.replicate (m + 1) Digit.three ++ [Digit.two] ++ List.replicate k Digit.three

/-- Even register at a given number of threes after the first exit. -/
def register (m : ℕ) : ℕ → Finset Site
  | 0 => evenTile (List.replicate m Digit.three)
  | k + 1 => evenTile (word m k)

theorem word_succ (m k : ℕ) : word m (k + 1) = word m k ++ [Digit.three] := by
  simp [word, List.replicate_succ', List.append_assoc]

theorem nonbase (m k : ℕ) : ¬ IsBase (word m k) := by
  have htwo : Digit.two ∈ word m k := by simp [word]
  have hthree : Digit.three ∈ word m k := by simp [word]
  rintro (h | h | h)
  · rw [h] at htwo
    simp at htwo
  · exact absurd (h Digit.two htwo) (by decide)
  · exact absurd (h Digit.three hthree) (by decide)

theorem phase (m k : ℕ) : W1Odd (word m k) = false :=
  CorrectedLQOppStd2BaseFrame.phase (m + 1) k

theorem odd_register (m k : ℕ) :
    (stateAt (word m k)).tOdd = oddTile (List.replicate (m + 1) Digit.three) := by
  induction k with
  | zero => simpa [word] using Standard.tOdd_snoc_two (List.replicate (m + 1) Digit.three)
  | succ k ih => rw [word_succ, Standard.tOdd_snoc_three, ih]

theorem even_register (m k : ℕ) : (stateAt (word m k)).tEven = register m k := by
  cases k with
  | zero =>
    simp only [word, List.replicate_zero, List.append_nil, Standard.tEven_snoc_two, register]
    rw [List.replicate_succ', Standard.tEven_snoc_three]
  | succ k =>
    rw [word_succ, Standard.tEven_snoc_three]
    rfl

/-- The four parent periods after the exit and its trailing threes. -/
theorem periods (m k : ℕ) :
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    let A : Site := (2 * d, 2)
    let B : Site := (1 - d, d + 1)
    let U : Site := (d - 1, 1)
    let V : Site := (2 - d, d)
    vP1 (word m k) = A ∧ vP2 (word m k) = B ∧
      vQ1 (word m k) = U + (k : ℤ) • A ∧ vQ2 (word m k) = V + (2 * (k : ℤ)) • B := by
  exact CorrectedLQOppStd2BaseFrame.periods (m + 1) k

/-- The even-child recursion, with the zeroth register equal to the base even tile. -/
theorem register_succ (m k : ℕ) :
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    let A : Site := (2 * d, 2)
    let B : Site := (1 - d, d + 1)
    let U : Site := (d - 1, 1)
    let V : Site := (2 - d, d)
    register m (k + 1) = child (oddTile (List.replicate (m + 1) Digit.three)) (register m k) A B
      (U + (k : ℤ) • A) (V + (2 * (k : ℤ)) • B) := by
  dsimp only
  have htile : evenTile (word m k) = evenChildB false (stateAt (word m k)).tOdd (stateAt (word m k)).tEven
      (parentsAt (word m k)).odd (parentsAt (word m k)).even := by
    unfold evenTile
    rw [SiteInduction.childTiles_nonbase _ (nonbase m k), stateAt_par]
    change evenChildB (W1Odd (word m k)) _ _ _ _ = _
    rw [phase]
  have hp := periods m k
  dsimp only at hp
  obtain ⟨hp1, hp2, hq1, hq2⟩ := hp
  change texV1Odd (parentsAt (word m k)).odd = _ at hp1
  change texV2 (parentsAt (word m k)).odd = _ at hp2
  change texV1Even (parentsAt (word m k)).even = _ at hq1
  change texV2 (parentsAt (word m k)).even = _ at hq2
  change evenTile (word m k) = _
  rw [htile, odd_register, even_register]
  simp only [evenChildB, child, hp1, hp2, hq1, hq2]

/-- Every even register has the uniform lower transverse bound. -/
theorem lower_bound (m k : ℕ) (z : Site) (hz : z ∈ register m k) :
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    (3 - d) * (d + 1) ≤ CorrectedCellsBands.cross z ((1 - d, d + 1) : Site) := by
  dsimp only
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  let A : Site := (2 * d, 2)
  let B : Site := (1 - d, d + 1)
  let U : Site := (d - 1, 1)
  let V : Site := (2 - d, d)
  let pmin : ℤ := 3 - d
  let qmin : ℤ := (3 - d) * (d + 1)
  have hd : 4 ≤ d := by dsimp only [d]; omega
  have hF : 0 ≤ CorrectedCellsBands.cross A B := by simp only [A, B, CorrectedCellsBands.cross]; nlinarith [sq_nonneg d]
  have hU : 0 ≤ CorrectedCellsBands.cross U B := by simp only [U, B, CorrectedCellsBands.cross]; nlinarith [sq_nonneg d]
  have hV : 0 ≤ CorrectedCellsBands.cross V B := by simp only [V, B, CorrectedCellsBands.cross]; nlinarith
  have hmin : qmin ≤ pmin := by
    dsimp only [qmin, pmin]
    nlinarith [mul_nonneg (show 0 ≤ d - 3 by omega) (show 0 ≤ d by omega)]
  have hP : ∀ z ∈ oddTile (List.replicate (m + 1) Digit.three), pmin ≤ CorrectedCellsBands.cross z B := by
    intro x hx
    exact odd_transverse_lower (m + 1) (by omega) x hx
  have hQ : ∀ z ∈ register m 0, qmin ≤ CorrectedCellsBands.cross z B := by
    intro x hx
    exact (even_base_determinants m x hx).1
  have hstep : ∀ r, register m (r + 1) = child (oddTile (List.replicate (m + 1) Digit.three))
      (register m r) A B (U + (r : ℤ) • A) (V + (2 * (r : ℤ)) • B) := by
    intro r
    exact register_succ m r
  exact register_lower _ _ A B U V pmin qmin hF hU hV hmin hP hQ hstep k z hz

/-- Every even register has a uniform lower horizontal bound. -/
theorem horizontal_lower (m k : ℕ) (z : Site) (hz : z ∈ register m k) :
    let d : ℤ := 2 * (m + 1 : ℕ) + 2;
    -2 * d ≤ CorrectedCellsBands.cross ((2 * d, 2) : Site) z := by
  dsimp only
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  let A : Site := (2 * d, 2)
  let B : Site := (1 - d, d + 1)
  let U : Site := (d - 1, 1)
  let V : Site := (2 - d, d)
  have hd : 4 ≤ d := by dsimp only [d]; omega
  have hF : 0 ≤ CorrectedCellsBands.cross A B := by simp only [A, B, CorrectedCellsBands.cross]; nlinarith [sq_nonneg d]
  have hU : -2 * d ≤ -2 * (d + 1) + CorrectedCellsBands.cross A U := by simp only [A, U, CorrectedCellsBands.cross]; nlinarith
  have hV : -2 * d ≤ -2 * (d + 1) + CorrectedCellsBands.cross A V := by
    simp only [A, V, CorrectedCellsBands.cross]
    nlinarith [sq_nonneg d]
  have hP : ∀ z ∈ oddTile (List.replicate (m + 1) Digit.three), -2 * (d + 1) ≤ CorrectedCellsBands.cross A z := by
    intro x hx
    exact (CorrectedLQOppThreeBaseBounds.odd_base (m + 1) (by omega) x hx).2.2.1
  have hQ : ∀ z ∈ register m 0, -2 * d ≤ CorrectedCellsBands.cross A z := by
    intro x hx
    have h := even_base_coordinates m x hx
    change 3 - d ≤ x.1 ∧ x.1 ≤ d - 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ d at h
    have hm := mul_nonneg (show 0 ≤ 2 * d by omega) h.2.2.1
    simp only [A, CorrectedCellsBands.cross]
    nlinarith
  have hstep : ∀ r, register m (r + 1) = child (oddTile (List.replicate (m + 1) Digit.three))
      (register m r) A B (U + (r : ℤ) • A) (V + (2 * (r : ℤ)) • B) := by
    intro r
    exact register_succ m r
  exact register_horizontal_lower _ _ A B U V (-2 * (d + 1)) (-2 * d) hF hU hV hP hQ hstep k z hz

/-- The even register odometer has the domain of the indexed even register. -/
theorem register_domain (m k : ℕ) :
    (SurgicalWeak.regOdo LCorrecProps.cellData (fun w => LCorrecProps.domOdo (oddTile w))
      (fun w => LCorrecProps.domOdo (evenTile w)) (SurgicalWeak.regsAt (word m k)).2 false).dom = register m k := by
  have h := (WeakStepPaper.regsAt_tiles (word m k)).2.2
  cases hr : (SurgicalWeak.regsAt (word m k)).2 with
  | none =>
    have he := h.2 hr
    rw [← even_register m k, he]
    rfl
  | some v =>
    have he := h.1 v hr
    rw [← even_register m k, he]
    rfl

/-- The odd register odometer has the fixed odd-base domain. -/
theorem odd_register_domain (m k : ℕ) :
    (SurgicalWeak.regOdo LCorrecProps.cellData (fun w => LCorrecProps.domOdo (oddTile w))
      (fun w => LCorrecProps.domOdo (evenTile w)) (SurgicalWeak.regsAt (word m k)).1 true).dom =
      oddTile (List.replicate (m + 1) Digit.three) := by
  have h := WeakStepPaper.regsAt_tiles (word m k)
  cases hr : (SurgicalWeak.regsAt (word m k)).1 with
  | none =>
    have he := h.2.1 hr
    rw [← odd_register m k, he]
    rfl
  | some v =>
    have he := h.1 v hr
    rw [← odd_register m k, he]
    rfl

end FLatticePaper.Tiles.CorrectedLQOppStd2ThreeRegisters
