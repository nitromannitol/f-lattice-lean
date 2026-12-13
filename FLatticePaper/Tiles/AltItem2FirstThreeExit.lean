import FLatticePaper.Tiles.AltItem2NeighborCover
import FLatticePaper.Tiles.AltRotStep
import FLatticePaper.Tiles.BaseTileProps
import FLatticePaper.Tiles.PaperAltDomains

/-! # Standard copy inclusions at the first exit from a run of threes -/

namespace FLatticePaper.Tiles.AltItem2FirstThreeExit

open FLatticePaper.Farey
open Standard (ladderF stairF)
open PaperAltBase (ladderAltF)
open PaperAltDomains (ladderAltF_iff)
open BaseTileProps (mem_ladAlt mem_ladderF_ab mem_stairF_ab)

set_option maxHeartbeats 400000 in
/-- The second placed ladder is covered by the alternate parent and a staircase. -/
theorem ladder_second (d : ℤ) (hd : 4 ≤ d) (z : Site) (hz : z ∈ ladderF d) :
    z + (-d - 2, -2) ∈ ladderAltF d ∨ z ∈ stairF (d + 1) := by
  obtain ⟨x, y⟩ := z
  rw [mem_ladderF_ab d hd] at hz
  by_cases h : x ≤ d + 1 ∧ x + y ≤ d + 3
  · right
    rw [mem_stairF_ab (d + 1) (by omega)]
    omega
  · left
    rw [Prod.mk_add_mk, ladderAltF_iff d (by omega), mem_ladAlt]
    refine ⟨Or.inr ?_, ?_⟩ <;> omega

set_option maxHeartbeats 400000 in
/-- The third placed ladder is covered by the alternate parent and two staircases. -/
theorem ladder_third (d : ℤ) (hd : 4 ≤ d) (z : Site) (hz : z ∈ ladderF d) :
    z + (-2, 0) ∈ ladderAltF d ∨ z + (d, 2) ∈ stairF (d + 1) ∨
      z + (d - 2, -d) ∈ stairF (d + 1) := by
  obtain ⟨x, y⟩ := z
  rw [mem_ladderF_ab d hd] at hz
  have hq : 3 ≤ d + 1 := by omega
  simp only [Prod.mk_add_mk]
  by_cases h0 : x = 0 ∧ y = 0
  · right; left
    rw [mem_stairF_ab (d + 1) hq]
    omega
  by_cases htop : x = d + 2 ∧ y = d + 2
  · left
    rw [ladderAltF_iff d (by omega), mem_ladAlt]
    omega
  by_cases hleft : x = 2 - d
  · by_cases hlow : y ≤ d
    · right; left
      rw [mem_stairF_ab (d + 1) hq]
      omega
    · right; right
      rw [mem_stairF_ab (d + 1) hq]
      omega
  by_cases hhigh : x ≤ 1 ∧ d + 1 ≤ y
  · right; right
    rw [mem_stairF_ab (d + 1) hq]
    omega
  · left
    rw [ladderAltF_iff d (by omega), mem_ladAlt]
    refine ⟨Or.inr ?_, ?_⟩ <;> omega

set_option maxHeartbeats 400000 in
/-- The fourth placed ladder is covered by two ladder translates and a staircase. -/
theorem ladder_fourth (d : ℤ) (hd : 4 ≤ d) (z : Site) (hz : z ∈ ladderF d) :
    z + (-d - 1, -1) ∈ ladderF d ∨ z + (-1, 1) ∈ stairF (d + 1) ∨
      z + (2 * d, 2) ∈ ladderF d := by
  obtain ⟨x, y⟩ := z
  rw [mem_ladderF_ab d hd] at hz
  simp only [Prod.mk_add_mk]
  by_cases h0 : x = 0 ∧ y = 0
  · right; right
    rw [mem_ladderF_ab d hd]
    omega
  by_cases hs : x + y ≤ d + 3
  · right; left
    rw [mem_stairF_ab (d + 1) (by omega)]
    omega
  · left
    rw [mem_ladderF_ab d hd]
    omega

set_option maxHeartbeats 400000 in
/-- The second staircase is covered by two copies of each standard parent. -/
theorem staircase_second (d : ℤ) (hd : 4 ≤ d) (z : Site) (hz : z ∈ stairF (d + 1)) :
    z + (1 - d, d + 1) ∈ stairF (d + 1) ∨ z + (-d - 1, -1) ∈ stairF (d + 1) ∨
      z + (d, 0) ∈ ladderF d ∨ z + (d, -d - 2) ∈ ladderF d := by
  obtain ⟨x, y⟩ := z
  have hq : 3 ≤ d + 1 := by omega
  rw [mem_stairF_ab (d + 1) hq] at hz
  simp only [Prod.mk_add_mk]
  by_cases hlow : y ≤ 1
  · left
    rw [mem_stairF_ab (d + 1) hq]
    omega
  by_cases hhigh : 2 ≤ x ∧ d + 3 ≤ x + y
  · right; left
    rw [mem_stairF_ab (d + 1) hq]
    omega
  by_cases htop : y = d + 2 ∧ x ≤ 2 - d
  · right; right; right
    rw [mem_ladderF_ab d hd]
    omega
  · right; right; left
    rw [mem_ladderF_ab d hd]
    omega

end FLatticePaper.Tiles.AltItem2FirstThreeExit

namespace FLatticePaper.Tiles.AltItem2FirstThreeExit

open FLatticePaper.Farey
open Standard (shift mem_shift ladderF stairF)
open PaperAltBase (ladderAltF)

private def evenStandard (d : ℤ) : Finset Site :=
  shift (stairF (d + 1)) (2 * d, 2) ∪ shift (stairF (d + 1)) (2 - 2 * d, 2 * d + 2) ∪
    ladderF d ∪ shift (ladderF d) (1 - d, d + 1) ∪ shift (ladderF d) (1, d + 3) ∪
    shift (ladderF d) (2 - d, 2 * d + 4)

private def evenAlternate (d : ℤ) : Finset Site :=
  ladderF d ∪ shift (ladderF d) (3, 2 * d + 5) ∪
    shift (stairF (d + 1)) (2 * d, 2) ∪ shift (stairF (d + 1)) (2 * d + 2, d + 4) ∪
    shift (stairF (d + 1)) (1 - d, d + 1) ∪ shift (stairF (d + 1)) (3 - d, 2 * d + 3) ∪
    shift (ladderAltF d) (3, d + 3)

private def evenThreeNeighbors (d : ℤ) : Finset Site :=
  shift (evenAlternate d) (-3 * d - 1, -3) ∪ evenAlternate d ∪
    shift (evenAlternate d) (2 - 3 * d, 3 * d + 4)

set_option maxHeartbeats 400000 in
private theorem even_model_subset (d : ℤ) (hd : 4 ≤ d) :
    evenStandard d ⊆ evenThreeNeighbors d := by
  rintro ⟨x, y⟩ hz
  have fromLeft (h : (x - (-3 * d - 1), y - (-3)) ∈ evenAlternate d) :
      (x, y) ∈ evenThreeNeighbors d :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (mem_shift.mpr h))))
  have fromCenter (h : (x, y) ∈ evenAlternate d) :
      (x, y) ∈ evenThreeNeighbors d := Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr h)))
  have fromTop (h : (x - (2 - 3 * d), y - (3 * d + 4)) ∈ evenAlternate d) :
      (x, y) ∈ evenThreeNeighbors d := Finset.mem_union.mpr (Or.inr (mem_shift.mpr h))
  simp only [evenStandard, Finset.mem_union, mem_shift, Prod.mk_sub_mk, or_assoc] at hz
  rcases hz with hq | hq | hp | hp | hp | hp
  · apply fromCenter
    simp [evenAlternate, mem_shift, hq]
  · rcases staircase_second d hd _ hq with h | h | h | h
    · have hq' : (x - (1 - d), y - (d + 1)) ∈ stairF (d + 1) := by
        convert h using 1
        simp only [Prod.mk_add_mk]
        congr 1
        all_goals ring
      apply fromCenter
      simp [evenAlternate, mem_shift, hq']
    · have hq' : (x - (3 - d), y - (2 * d + 3)) ∈ stairF (d + 1) := by
        convert h using 1
        simp only [Prod.mk_add_mk]
        congr 1
        all_goals ring
      apply fromCenter
      simp [evenAlternate, mem_shift, hq']
    · have hp' : (x - (-3 * d - 1) - 3, y - (-3) - (2 * d + 5)) ∈ ladderF d := by
        convert h using 1
        simp only [Prod.mk_add_mk]
        congr 1
        all_goals ring
      apply fromLeft
      simp only [evenAlternate, Finset.mem_union, mem_shift, Prod.mk_sub_mk, or_assoc]
      exact Or.inr (Or.inl hp')
    · have hp' : (x - (2 - 3 * d), y - (3 * d + 4)) ∈ ladderF d := by
        convert h using 1
        simp only [Prod.mk_add_mk]
        congr 1
        all_goals ring
      apply fromTop
      simp [evenAlternate, mem_shift, hp']
  · apply fromCenter
    simp [evenAlternate, mem_shift, hp]
  · rcases ladder_second d hd _ hp with h | h
    · have hp' : (x - 3, y - (d + 3)) ∈ ladderAltF d := by
        convert h using 1
        simp only [Prod.mk_add_mk]
        congr 1
        all_goals ring
      apply fromCenter
      simp [evenAlternate, mem_shift, hp']
    · apply fromCenter
      simp [evenAlternate, mem_shift, h]
  · rcases ladder_third d hd _ hp with h | h | h
    · have hp' : (x - 3, y - (d + 3)) ∈ ladderAltF d := by
        convert h using 1
        simp only [Prod.mk_add_mk]
        congr 1
        all_goals ring
      apply fromCenter
      simp [evenAlternate, mem_shift, hp']
    · have hq' : (x - (1 - d), y - (d + 1)) ∈ stairF (d + 1) := by
        convert h using 1
        simp only [Prod.mk_add_mk]
        congr 1
        all_goals ring
      apply fromCenter
      simp [evenAlternate, mem_shift, hq']
    · have hq' : (x - (3 - d), y - (2 * d + 3)) ∈ stairF (d + 1) := by
        convert h using 1
        simp only [Prod.mk_add_mk]
        congr 1
        all_goals ring
      apply fromCenter
      simp [evenAlternate, mem_shift, hq']
  · rcases ladder_fourth d hd _ hp with h | h | h
    · have hp' : (x - 3, y - (2 * d + 5)) ∈ ladderF d := by
        convert h using 1
        simp only [Prod.mk_add_mk]
        congr 1
        all_goals ring
      apply fromCenter
      simp [evenAlternate, mem_shift, hp']
    · have hq' : (x - (3 - d), y - (2 * d + 3)) ∈ stairF (d + 1) := by
        convert h using 1
        simp only [Prod.mk_add_mk]
        congr 1
        all_goals ring
      apply fromCenter
      simp [evenAlternate, mem_shift, hq']
    · have hp' : (x - (-3 * d - 1) - 3, y - (-3) - (2 * d + 5)) ∈ ladderF d := by
        convert h using 1
        simp only [Prod.mk_add_mk]
        congr 1
        all_goals ring
      apply fromLeft
      simp only [evenAlternate, Finset.mem_union, mem_shift, Prod.mk_sub_mk, or_assoc]
      exact Or.inr (Or.inl hp')

end FLatticePaper.Tiles.AltItem2FirstThreeExit
namespace FLatticePaper.Tiles.AltItem2FirstThreeExit

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction
open FLatticePaper.Tiles.Standard FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SurgicalAltTiles FLatticePaper.Tiles.PaperAltBase
open FLatticePaper.Tiles.AltItem2NeighborCover

private def firstThreeP (d : ℤ) : Fraction := ⟨1, d⟩
private def firstThreeQ (d : ℤ) : Fraction := ⟨1, d + 1⟩
private def firstThreeWord (n : ℕ) : Word := List.replicate n Digit.three ++ [Digit.one]

private theorem firstThree_nonbase (n : ℕ) : ¬ IsBase (firstThreeWord n) := by
  intro hb
  have hone : Digit.one ∈ firstThreeWord n := by simp [firstThreeWord]
  rcases hb with h | h | h
  · rw [h] at hone
    simp at hone
  · have he := h Digit.one hone
    cases he
  · have he := h Digit.one hone
    cases he

private theorem firstThree_phase (n : ℕ) : phase (firstThreeWord n) = 1 := by
  have h := AltRotStep.phase_snoc_one (List.replicate n Digit.three)
  simp only [AltRotStep.phase_replicate_three] at h
  simpa [firstThreeWord] using h

private theorem firstThree_parents (n : ℕ) :
    parentsAt (firstThreeWord n) =
      ⟨firstThreeP (2 * (n : ℤ) + 2), firstThreeQ (2 * (n : ℤ) + 2)⟩ := by
  unfold firstThreeWord
  rw [parentsAt_append_singleton]
  change (⟨(parentsAt (List.replicate n Digit.three)).current .odd,
    (parentsAt (List.replicate n Digit.three)).current .even⟩ : Parents) = _
  rw [BaseTileProps.cur_odd_three, BaseTileProps.cur_even_three]
  simp only [firstThreeP, firstThreeQ]
  rfl

private theorem firstThree_std_regs (n : ℕ) (hn : 1 ≤ n) :
    (stateAt (firstThreeWord n)).tOdd = ladderF (2 * (n : ℤ) + 2) ∧
      (stateAt (firstThreeWord n)).tEven = stairF (2 * (n : ℤ) + 3) := by
  unfold firstThreeWord
  rw [tOdd_snoc_one, tEven_snoc_one]
  simp [oddTile, evenTile, childTiles_three hn]

private theorem firstThree_alt_reg (n : ℕ) (hn : 1 ≤ n) :
    (altRegs paperAltBaseTiles (firstThreeWord n)).1 =
      shift (ladderAltF (2 * (n : ℤ) + 2)) (1, 1) := by
  unfold firstThreeWord
  rw [AltRotStep.altRegs_snoc]
  simp only [altStep, altChild, if_pos (AltRotStep.isBase_replicate_three n)]
  change (AltRotStep.B (List.replicate n Digit.three)).1 = _
  rw [AltRotStep.B_three n hn]

/-- The standard phase-one expansion agrees with the explicit six-copy model. -/
private theorem even_child_model (d : ℤ) :
    evenChildB true (ladderF d) (stairF (d + 1)) (firstThreeP d) (firstThreeQ d) =
      evenStandard d := by
  have hA : texV1Odd (firstThreeP d) = (2 * d, 2) := by
    ext <;> simp [texV1Odd, firstThreeP]
  have hB : texV2 (firstThreeP d) = (1 - d, d + 1) := by
    ext <;> simp [texV2, firstThreeP, add_comm]
  have hBB : texV2 (firstThreeP d) + texV2 (firstThreeP d) = (2 - 2 * d, 2 * d + 2) := by
    ext <;> simp [texV2, firstThreeP] <;> ring
  have hUV : texV1Even (firstThreeQ d) + texV2 (firstThreeQ d) = (1, d + 3) := by
    ext <;> simp [texV1Even, texV2, firstThreeQ]
    all_goals ring
  have hUVB : texV1Even (firstThreeQ d) + texV2 (firstThreeQ d) + texV2 (firstThreeP d) =
      (2 - d, 2 * d + 4) := by
    ext <;> simp [texV1Even, texV2, firstThreeP, firstThreeQ] <;> ring
  simp only [evenChildB]
  rw [hUVB, hUV, hBB, hA, hB]
  rfl

set_option maxHeartbeats 400000 in
/-- All seven alternate pieces, including the raw alternate parent, have the model offsets. -/
private theorem even_alternate_model (d : ℤ) :
    AltRotStep.evenStd true (ladderF d) (stairF (d + 1)) (firstThreeP d) (firstThreeQ d) ∪
      AltRotStep.altP1Part true Digit.one (shift (ladderAltF d) (1, 1)) (firstThreeP d) (firstThreeQ d) =
        evenAlternate d := by
  have hP₀ : AltRotStep.offQ0 true (firstThreeP d) (firstThreeQ d) .p1Plus = 0 := by
    ext <;> simp [AltRotStep.offQ0, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff,
      texV1Odd, texV1Even, texV2, firstThreeP, firstThreeQ]
  have hP₁ : AltRotStep.offQ0 true (firstThreeP d) (firstThreeQ d) .p1Minus = (3, 2 * d + 5) := by
    ext <;> simp [AltRotStep.offQ0, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff,
      texV1Odd, texV1Even, texV2, firstThreeP, firstThreeQ] <;> ring
  have hQ₀ : AltRotStep.offQ0 true (firstThreeP d) (firstThreeQ d) .dsQ1Plus = (2 * d, 2) := by
    ext <;> simp [AltRotStep.offQ0, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff,
      texV1Odd, texV1Even, texV2, firstThreeP, firstThreeQ]
  have hQ₁ : AltRotStep.offQ0 true (firstThreeP d) (firstThreeQ d) .dsQ1Minus = (1 - d, d + 1) := by
    ext <;> simp [AltRotStep.offQ0, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff,
      texV1Odd, texV1Even, texV2, firstThreeP, firstThreeQ]; ring
  have hS : AltRotStep.shQ true (firstThreeP d) (firstThreeQ d) = (2, d + 2) := by
    ext <;> simp [AltRotStep.shQ, SurgicalDict.altShifts, texV1Even, texV2,
      firstThreeP, firstThreeQ] <;> ring
  have hParentOff : SurgicalAlt.coeffOff (texV1Odd (firstThreeP d)) (texV2 (firstThreeP d))
      (texV1Even (firstThreeQ d)) (texV2 (firstThreeQ d)) (0, 1, 1, 0) = (2, d + 2) := by
    ext <;> simp [SurgicalAlt.coeffOff, texV1Odd, texV1Even, texV2, firstThreeP, firstThreeQ] <;> ring
  have hParent : AltRotStep.altP1Part true Digit.one (shift (ladderAltF d) (1, 1))
      (firstThreeP d) (firstThreeQ d) = shift (ladderAltF d) (3, d + 3) := by
    simp only [AltRotStep.altP1Part, SurgicalAlt.altP1Coeff, ↓reduceIte, hParentOff, shift_shift]
    congr 1
    ext <;> simp
    all_goals ring
  have hqPlus : ((2, d + 2) : Site) + (2 * d, 2) = (2 * d + 2, d + 4) := by
    ext <;> simp <;> ring
  have hqMinus : ((2, d + 2) : Site) + (1 - d, d + 1) = (3 - d, 2 * d + 3) := by
    ext <;> simp <;> ring
  rw [hParent]
  simp only [AltRotStep.evenStd, hP₀, hP₁, hQ₀, hQ₁, hS, SurgicalDict.doubled,
    shift_union, shift_shift, AltRotStep.shift_zero, hqPlus, hqMinus, evenAlternate]
  ac_rfl

private theorem firstThree_standard (n : ℕ) (hn : 1 ≤ n) :
    evenTile (firstThreeWord n) = evenStandard (2 * (n : ℤ) + 2) := by
  rw [evenTile_eq_of_not_base (firstThree_nonbase n)]
  have hr := firstThree_std_regs n hn
  have hdim : 2 * (n : ℤ) + 3 = (2 * (n : ℤ) + 2) + 1 := by ring
  rw [hdim] at hr
  rw [hr.1, hr.2, firstThree_parents n]
  simp only [firstThree_phase n, beq_self_eq_true]
  exact even_child_model (2 * (n : ℤ) + 2)

private theorem firstThree_alternate (n : ℕ) (hn : 1 ≤ n) :
    altEvenTile paperAltBaseTiles (firstThreeWord n) = evenAlternate (2 * (n : ℤ) + 2) := by
  rw [AltRotStep.altEvenTile_of_not_base paperAltBaseTiles (firstThree_nonbase n)]
  unfold firstThreeWord at *
  rw [AltRotStep.altEvenPieces_snoc]
  have hr := firstThree_std_regs n hn
  have ha := firstThree_alt_reg n hn
  have hp := firstThree_parents n
  have hf := firstThree_phase n
  unfold firstThreeWord at hr ha hp hf
  have hdim : 2 * (n : ℤ) + 3 = (2 * (n : ℤ) + 2) + 1 := by ring
  rw [hdim] at hr
  rw [hr.1, hr.2, ha, hp]
  simp only [hf, beq_self_eq_true]
  exact even_alternate_model (2 * (n : ℤ) + 2)

private theorem firstThree_neighbors (n : ℕ) (hn : 1 ≤ n) :
    evenNeighbors (firstThreeWord n) = evenThreeNeighbors (2 * (n : ℤ) + 2) := by
  let d : ℤ := 2 * (n : ℤ) + 2
  let w := firstThreeWord n
  have hp : parentsAt w = ⟨firstThreeP d, firstThreeQ d⟩ := firstThree_parents n
  have hf : (parentsAt w).current .even = ⟨3, 3 * d + 1⟩ := by
    rw [hp]
    simp only [Parents.current, Parents.combine, firstThreeP, firstThreeQ]
    congr 1; ring
  have hkernel : (fracEven w).modifiedDeck.kernel = (3 * d + 1, 3) := by
    change ((parentsAt w).current .even).modifiedDeck.kernel = _
    rw [DeckCoverage.modifiedDeck_kernel_of_even (parentsAt_valid w).current_even_parity]
    rw [hf]
    rfl
  have htrans : (fracEven w).modifiedDeck.transverse = (2 - 3 * d, 3 * d + 4) := by
    rw [DeckCoverage.modifiedDeck_transverse]
    change texV2 ((parentsAt w).current .even) = _
    rw [hf]
    ext <;> simp [texV2] <;> ring
  have hleft : (fracEven w).modifiedDeck.combine (-1) 0 = (-3 * d - 1, -3) := by
    ext <;> simp [PeriodDeck.combine, hkernel, htrans]
    all_goals ring
  have hzero : (fracEven w).modifiedDeck.combine 0 0 = 0 := by
    simp [PeriodDeck.combine]
  have htop : (fracEven w).modifiedDeck.combine 0 1 = (2 - 3 * d, 3 * d + 4) := by
    simp [PeriodDeck.combine, htrans]
  have hphase : phase w ≠ 0 := by
    dsimp [w]
    rw [firstThree_phase]
    decide
  have ha : altEvenTile paperAltBaseTiles w = evenAlternate d := firstThree_alternate n hn
  change evenNeighbors w = evenThreeNeighbors d
  simp only [evenNeighbors, if_neg hphase, ha, hleft, hzero, htop, AltRotStep.shift_zero,
    evenThreeNeighbors]

/-- The even child at the first exit from a positive three-run lies in its three alternate neighbors. -/
theorem even_neighbor_containment_first_three (k : ℕ) :
    EvenNeighborContainment (List.replicate (k + 1) Digit.three ++ [Digit.one]) := by
  change EvenNeighborContainment (firstThreeWord (k + 1))
  unfold EvenNeighborContainment
  rw [firstThree_standard (k + 1) (by omega), firstThree_neighbors (k + 1) (by omega)]
  apply even_model_subset
  simp only [Nat.cast_add, Nat.cast_one]
  omega

/-- The literal even alternate covering statement at the first exit from a positive three-run. -/
theorem even_alt_item2_first_three (k : ℕ) :
    AltItem2Covers (altEvenTile paperAltBaseTiles (List.replicate (k + 1) Digit.three ++ [Digit.one]))
      ((parentsAt (List.replicate (k + 1) Digit.three ++ [Digit.one])).current .even).num
      ((parentsAt (List.replicate (k + 1) Digit.three ++ [Digit.one])).current .even).den :=
  even_covers_of_neighbor_containment _ (even_neighbor_containment_first_three k)

end FLatticePaper.Tiles.AltItem2FirstThreeExit
