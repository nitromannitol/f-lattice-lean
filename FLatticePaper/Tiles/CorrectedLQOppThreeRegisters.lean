import FLatticePaper.Tiles.CorrectedLQOppThreeSeparation
import FLatticePaper.Tiles.CorrectedLQThreesHeadFrame

/-! # Even registers following a first exit from threes

The original even tile is the zeroth register. Each subsequent register is the
odd-first even child of the fixed odd base tile and the preceding register.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppThreeRegisters

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily LCorrecProps ConnectedAltL
open CorrectedLQOppThreeStrips CorrectedLQOppThreeBaseBounds

/-- A nonempty run of threes followed by one and a further run of threes. -/
def word (m k : ℕ) : Word := List.replicate m Digit.three ++ [Digit.one] ++ List.replicate k Digit.three

/-- Even register at a given number of threes after the first exit. -/
def register (m : ℕ) : ℕ → Finset Site
  | 0 => evenTile (List.replicate m Digit.three)
  | k + 1 => evenTile (word m k)

theorem word_succ (m k : ℕ) : word m (k + 1) = word m k ++ [Digit.three] := by
  simp [word, List.replicate_succ', List.append_assoc]

private theorem nonbase (m k : ℕ) : ¬ IsBase (word m k) := by
  have hone : Digit.one ∈ word m k := by simp [word]
  rintro (h | h | h)
  · rw [h] at hone
    simp at hone
  · exact absurd (h Digit.one hone) (by decide)
  · exact absurd (h Digit.one hone) (by decide)

theorem phase (m k : ℕ) : W1Odd (word m k) = true := by
  rw [word, JointRot.W1Odd_append_replicate _ _ _ (by decide), W1Odd_snoc_one]
  simp [W1Odd, BaseTileProps.phase_three]

theorem odd_register (m k : ℕ) :
    (stateAt (word m k)).tOdd = oddTile (List.replicate m Digit.three) := by
  induction k with
  | zero => simpa [word] using Standard.tOdd_snoc_one (List.replicate m Digit.three)
  | succ k ih => rw [word_succ, Standard.tOdd_snoc_three, ih]

theorem even_register (m k : ℕ) : (stateAt (word m k)).tEven = register m k := by
  cases k with
  | zero => simpa [word, register] using Standard.tEven_snoc_one (List.replicate m Digit.three)
  | succ k =>
    rw [word_succ, Standard.tEven_snoc_three]
    rfl

/-- The four parent periods after the exit and its trailing threes. -/
theorem periods (m k : ℕ) :
    let d : ℤ := 2 * m + 2
    let A : Site := (2 * d, 2)
    let B : Site := (1 - d, d + 1)
    let U : Site := (d + 1, 1)
    let V : Site := (-d, d + 2)
    vP1 (word m k) = A ∧ vP2 (word m k) = B ∧
      vQ1 (word m k) = U + (k : ℤ) • A ∧ vQ2 (word m k) = V + (2 * (k : ℤ)) • B := by
  dsimp only
  have hp := JointRot.parents_append_threes (List.replicate m Digit.three ++ [Digit.one]) k
  change parentsAt (word m k) = _ at hp
  simp only [vP1, vP2, vQ1, vQ2]
  rw [hp, parentsAt_append_singleton, BaseTileProps.parents_three]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Prod.ext <;>
    simp [Parents.step, Parents.current, Parents.combine, texV1Odd, texV1Even, texV2] <;> ring

/-- The even-child recursion, with the zeroth register equal to the base even tile. -/
theorem register_succ (m k : ℕ) :
    let d : ℤ := 2 * m + 2
    let A : Site := (2 * d, 2)
    let B : Site := (1 - d, d + 1)
    let U : Site := (d + 1, 1)
    let V : Site := (-d, d + 2)
    register m (k + 1) = child (oddTile (List.replicate m Digit.three)) (register m k) A B
      (U + (k : ℤ) • A) (V + (2 * (k : ℤ)) • B) := by
  dsimp only
  have htile : evenTile (word m k) = evenChildB true (stateAt (word m k)).tOdd (stateAt (word m k)).tEven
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

/-- Bounds on every even register, including the original tile at index zero. -/
theorem bounds (m k : ℕ) (hm : 1 ≤ m) (z : Site) (hz : z ∈ register m k) :
    let d : ℤ := 2 * m + 2
    let A : Site := (2 * d, 2)
    let B : Site := (1 - d, d + 1);
    -2 * (d + 1) ≤ CorrectedCellsBands.cross A z ∧
      CorrectedCellsBands.cross z B ≤ d ^ 2 + 3 * d + (k : ℤ) * (2 * d ^ 2 + 4 * d - 2) + (d ^ 2 - 1) := by
  dsimp only
  let d : ℤ := 2 * m + 2
  let A : Site := (2 * d, 2)
  let B : Site := (1 - d, d + 1)
  let U : Site := (d + 1, 1)
  let V : Site := (-d, d + 2)
  let L : ℤ := 2 * (d + 1)
  let M : ℤ := d ^ 2 - 1
  have hd : 4 ≤ d := by dsimp only [d]; omega
  have hF : 0 ≤ CorrectedCellsBands.cross A B := by simp only [A, B, CorrectedCellsBands.cross]; nlinarith [sq_nonneg d]
  have hM : d - 3 ≤ M := by dsimp only [M]; nlinarith [sq_nonneg d]
  have hC : 2 ≤ CorrectedCellsBands.cross U B := by simp only [U, B, CorrectedCellsBands.cross]; nlinarith [sq_nonneg d]
  have hV : CorrectedCellsBands.cross V B = -2 := by simp only [V, B, CorrectedCellsBands.cross]; ring
  have hUV : 0 ≤ CorrectedCellsBands.cross A (U + V) := by
    simp only [A, U, V, CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add]
    nlinarith [sq_nonneg d]
  have hP : ∀ z ∈ oddTile (List.replicate m Digit.three),
      -L ≤ CorrectedCellsBands.cross A z ∧ CorrectedCellsBands.cross z B ≤ CorrectedCellsBands.cross A B + d - 1 := by
    intro x hx
    have h := odd_base m hm x hx
    change 2 - d ≤ x.1 ∧ x.1 ≤ 2 * d ∧ -L ≤ CorrectedCellsBands.cross A x ∧
      CorrectedCellsBands.cross A x ≤ 2 * d ^ 2 + 4 * d - 2 ∧ CorrectedCellsBands.cross x B ≤ 2 * d ^ 2 + 5 * d - 3 at h
    simp only [A, B, CorrectedCellsBands.cross, L] at h ⊢
    constructor <;> nlinarith [h.2.2.1, h.2.2.2.2]
  have hQ : ∀ z ∈ register m 0, -L ≤ CorrectedCellsBands.cross A z ∧ CorrectedCellsBands.cross z B ≤ CorrectedCellsBands.cross U B + M := by
    intro x hx
    have h := even_base m hm x hx
    change 1 - d ≤ x.1 ∧ x.1 ≤ d + 1 ∧ -L ≤ CorrectedCellsBands.cross A x ∧
      CorrectedCellsBands.cross A x ≤ 2 * d ^ 2 + 6 * d - 2 ∧ CorrectedCellsBands.cross x B ≤ 2 * d ^ 2 + 3 * d - 1 at h
    simp only [A, U, B, CorrectedCellsBands.cross, L, M] at h ⊢
    constructor <;> nlinarith [h.2.2.1, h.2.2.2.2]
  have hstep : ∀ r, register m (r + 1) = child (oddTile (List.replicate m Digit.three))
      (register m r) A B (U + (r : ℤ) • A) (V + (2 * (r : ℤ)) • B) := by
    intro r
    exact register_succ m r
  have h := register_bounds _ _ A B U V L M d hF hM hC hV hUV hP hQ hstep k z hz
  change -L ≤ CorrectedCellsBands.cross A z ∧ CorrectedCellsBands.cross z B ≤ CorrectedCellsBands.cross U B + (k : ℤ) * CorrectedCellsBands.cross A B + M at h
  simp only [U, A, B, CorrectedCellsBands.cross, L, M] at h ⊢
  constructor <;> nlinarith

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

end FLatticePaper.Tiles.CorrectedLQOppThreeRegisters
