import FLatticePaper.Tiles.PaperAltDomains
import FLatticePaper.Tiles.AltItem2NeighborCover
import FLatticePaper.Tiles.AltRotStep
import FLatticePaper.Tiles.BaseRegistersTeX

/-! # Standard copy inclusions at the second exit from a run of threes -/

namespace FLatticePaper.Tiles.AltItem2SecondThreeExit

open FLatticePaper.Farey
open Standard (ladderF stairF mem_ladderF mem_stairF)
open PaperAltBase (ladderAltF)
open PaperAltDomains (ladderAltF_iff)
open BaseTileProps (mem_ladAlt)

set_option maxHeartbeats 400000 in
/-- The second standard ladder copy is covered by the indicated actual
alternate parent, ladder, staircase, and translated ladder copies. -/
theorem ladder_second (d : ℤ) (hd : 4 ≤ d) (z : Site) (hz : z ∈ ladderF d) :
    z + (d - 3, 1) ∈ ladderAltF d ∨
      z + (3 * d - 4, 2 - d) ∈ ladderF d ∨
      z + (-d - 1, -1) ∈ stairF (d - 1) ∨
      z + (-3, -d - 1) ∈ ladderF d := by
  obtain ⟨a, b⟩ := z
  rw [BaseTileProps.mem_ladderF_ab d hd] at hz
  simp only [Prod.mk_add_mk]
  by_cases hsum : a + b ≤ d + 3
  · by_cases hleft : a + d ≤ 2
    · right; left
      rw [BaseTileProps.mem_ladderF_ab d hd]
      omega
    · by_cases hmid : a ≤ d
      · left
        rw [ladderAltF_iff d (by omega), mem_ladAlt]
        omega
      · right; right; left
        rw [BaseTileProps.mem_stairF_ab (d - 1) (by omega)]
        omega
  · by_cases hheight : b ≤ d
    · right; right; left
      rw [BaseTileProps.mem_stairF_ab (d - 1) (by omega)]
      omega
    · right; right; right
      rw [BaseTileProps.mem_ladderF_ab d hd]
      omega

set_option maxHeartbeats 400000 in
/-- The third standard ladder copy is covered by the actual alternate parent,
the first ladder copy, and a staircase copy. -/
theorem ladder_third (d : ℤ) (hd : 4 ≤ d) (z : Site) (hz : z ∈ ladderF d) :
    z + (-1, -1) ∈ ladderAltF d ∨
      z + (3 - 2 * d, d - 1) ∈ ladderF d ∨
      z + (1 - 2 * d, -3) ∈ stairF (d - 1) := by
  obtain ⟨a, b⟩ := z
  rw [BaseTileProps.mem_ladderF_ab d hd] at hz
  simp only [Prod.mk_add_mk]
  by_cases htop : a = d + 2 ∧ b = d + 2
  · right; right
    rw [BaseTileProps.mem_stairF_ab (d - 1) (by omega)]
    omega
  · by_cases hright : (d + 1 ≤ a ∧ b ≤ 1) ∨ a = 2 * d
    · right; left
      rw [BaseTileProps.mem_ladderF_ab d hd]
      omega
    · left
      rw [ladderAltF_iff d (by omega), mem_ladAlt]
      omega

set_option maxHeartbeats 400000 in
/-- The fourth standard ladder copy is covered by the five indicated pieces
of the three alternate neighbors. -/
theorem ladder_fourth (d : ℤ) (hd : 4 ≤ d) (z : Site) (hz : z ∈ ladderF d) :
    z + (-d, d) ∈ ladderAltF d ∨
      z + (d - 1, 1) ∈ ladderF d ∨
      z + (-d, -2) ∈ stairF (d - 1) ∨
      z + (-2 * d, -2) ∈ ladderF d ∨
      z + (d - 1, -d - 1) ∈ stairF (d - 1) := by
  obtain ⟨a, b⟩ := z
  rw [BaseTileProps.mem_ladderF_ab d hd] at hz
  simp only [Prod.mk_add_mk]
  by_cases htopLeft : d + 1 ≤ b ∧ a ≤ 3 - d
  · right; right; right; right
    rw [BaseTileProps.mem_stairF_ab (d - 1) (by omega)]
    omega
  · by_cases hbottomRight : d + 1 ≤ a ∧ b ≤ 2
    · left
      rw [ladderAltF_iff d (by omega), mem_ladAlt]
      omega
    · by_cases hedge : 2 * d ≤ a ∧ 3 ≤ b
      · right; right; right; left
        rw [BaseTileProps.mem_ladderF_ab d hd]
        omega
      · by_cases hupper : d + 4 ≤ a + b ∧ 3 ≤ b
        · right; right; left
          rw [BaseTileProps.mem_stairF_ab (d - 1) (by omega)]
          omega
        · right; left
          rw [BaseTileProps.mem_ladderF_ab d hd]
          omega

set_option maxHeartbeats 400000 in
/-- The second standard staircase copy is covered by a staircase and a
translated ladder copy. -/
theorem staircase_second (d : ℤ) (hd : 4 ≤ d) (z : Site) (hz : z ∈ stairF (d - 1)) :
    z + (d - 1, 1) ∈ stairF (d - 1) ∨
      z + (-1, 1) ∈ ladderF d := by
  obtain ⟨a, b⟩ := z
  rw [BaseTileProps.mem_stairF_ab (d - 1) (by omega)] at hz
  simp only [Prod.mk_add_mk]
  by_cases hsum : a + b ≤ 0
  · left
    rw [BaseTileProps.mem_stairF_ab (d - 1) (by omega)]
    omega
  · right
    rw [BaseTileProps.mem_ladderF_ab d hd]
    omega

end FLatticePaper.Tiles.AltItem2SecondThreeExit

namespace FLatticePaper.Tiles.AltItem2SecondThreeExit

open FLatticePaper.Farey
open Standard (shift mem_shift ladderF stairF)
open PaperAltBase (ladderAltF)

/-- The six standard copies in the normalized second-three-exit frame. -/
def evenStandard (d : ℤ) : Finset Site :=
  stairF (d - 1) ∪ shift (stairF (d - 1)) (2, 2 * d + 4) ∪
    shift (ladderF d) (d - 1, 1) ∪ shift (ladderF d) (0, d + 2) ∪
    shift (ladderF d) (2 - d, d) ∪ shift (ladderF d) (3 - 2 * d, 2 * d + 1)

/-- The six standard copies and the alternate parent in the actual frame. -/
def evenAlternate (d : ℤ) : Finset Site :=
  shift (ladderF d) (d - 1, 1) ∪ shift (ladderF d) (4 - 3 * d, 2 * d) ∪
    stairF (d - 1) ∪ shift (stairF (d - 1)) (2 - 2 * d, d) ∪
    shift (stairF (d - 1)) (d + 1, d + 3) ∪
    shift (stairF (d - 1)) (3 - d, 2 * d + 3) ∪
    shift (ladderAltF d) (3 - d, d + 1)

/-- The original-deck neighbors at zero, the first vector, and the second vector. -/
def evenThreeNeighbors (d : ℤ) : Finset Site :=
  evenAlternate d ∪ shift (evenAlternate d) (3 * d - 1, 3) ∪
    shift (evenAlternate d) (4 - 3 * d, 3 * d + 2)

set_option maxHeartbeats 400000 in
/-- The exact six-copy standard model lies in the three alternate neighbors. -/
theorem even_model_subset (d : ℤ) (hd : 4 ≤ d) :
    evenStandard d ⊆ evenThreeNeighbors d := by
  rintro ⟨x, y⟩ hz
  have fromCenter (h : (x, y) ∈ evenAlternate d) :
      (x, y) ∈ evenThreeNeighbors d :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h)))
  have fromRight (h : (x - (3 * d - 1), y - 3) ∈ evenAlternate d) :
      (x, y) ∈ evenThreeNeighbors d :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (mem_shift.mpr h))))
  have fromTop (h : (x - (4 - 3 * d), y - (3 * d + 2)) ∈ evenAlternate d) :
      (x, y) ∈ evenThreeNeighbors d := Finset.mem_union.mpr (Or.inr (mem_shift.mpr h))
  simp only [evenStandard, Finset.mem_union, mem_shift, Prod.mk_sub_mk, or_assoc] at hz
  rcases hz with hq | hq | hp | hp | hp | hp
  · apply fromCenter
    simp [evenAlternate, hq]
  · rcases staircase_second d hd _ hq with h | h
    · have hq' : (x - (3 - d), y - (2 * d + 3)) ∈ stairF (d - 1) := by
        convert h using 1
        simp only [Prod.mk_add_mk]
        congr 1
        all_goals ring
      apply fromCenter
      simp [evenAlternate, mem_shift, hq']
    · have hp' : (x - (3 * d - 1) - (4 - 3 * d), y - 3 - 2 * d) ∈ ladderF d := by
        convert h using 1
        simp only [Prod.mk_add_mk]
        congr 1
        all_goals ring
      apply fromRight
      simp [evenAlternate, mem_shift, hp']
  · apply fromCenter
    simp [evenAlternate, mem_shift, hp]
  · rcases ladder_second d hd _ hp with h | h | h | h
    · have hp' : (x - (3 - d), y - (d + 1)) ∈ ladderAltF d := by
        convert h using 1
        simp only [Prod.mk_add_mk]
        congr 1
        all_goals ring
      apply fromCenter
      simp [evenAlternate, mem_shift, hp']
    · have hp' : (x - (4 - 3 * d), y - 2 * d) ∈ ladderF d := by
        convert h using 1
        simp only [Prod.mk_add_mk]
        congr 1
        all_goals ring
      apply fromCenter
      simp [evenAlternate, mem_shift, hp']
    · have hq' : (x - (d + 1), y - (d + 3)) ∈ stairF (d - 1) := by
        convert h using 1
        simp only [Prod.mk_add_mk]
        congr 1
        all_goals ring
      apply fromCenter
      simp [evenAlternate, mem_shift, hq']
    · have hp' : (x - (3 * d - 1) - (4 - 3 * d), y - 3 - 2 * d) ∈ ladderF d := by
        convert h using 1
        simp only [Prod.mk_add_mk]
        congr 1
        all_goals ring
      apply fromRight
      simp [evenAlternate, mem_shift, hp']
  · rcases ladder_third d hd _ hp with h | h | h
    · have hp' : (x - (3 - d), y - (d + 1)) ∈ ladderAltF d := by
        convert h using 1
        simp only [Prod.mk_add_mk]
        congr 1
        all_goals ring
      apply fromCenter
      simp [evenAlternate, mem_shift, hp']
    · have hp' : (x - (d - 1), y - 1) ∈ ladderF d := by
        convert h using 1
        simp only [Prod.mk_add_mk]
        congr 1
        all_goals ring
      apply fromCenter
      simp [evenAlternate, mem_shift, hp']
    · have hq' : (x - (d + 1), y - (d + 3)) ∈ stairF (d - 1) := by
        convert h using 1
        simp only [Prod.mk_add_mk]
        congr 1
        all_goals ring
      apply fromCenter
      simp [evenAlternate, mem_shift, hq']
  · rcases ladder_fourth d hd _ hp with h | h | h | h | h
    · have hp' : (x - (3 - d), y - (d + 1)) ∈ ladderAltF d := by
        convert h using 1
        simp only [Prod.mk_add_mk]
        congr 1
        all_goals ring
      apply fromCenter
      simp [evenAlternate, mem_shift, hp']
    · have hp' : (x - (4 - 3 * d), y - 2 * d) ∈ ladderF d := by
        convert h using 1
        simp only [Prod.mk_add_mk]
        congr 1
        all_goals ring
      apply fromCenter
      simp [evenAlternate, mem_shift, hp']
    · have hq' : (x - (3 - d), y - (2 * d + 3)) ∈ stairF (d - 1) := by
        convert h using 1
        simp only [Prod.mk_add_mk]
        congr 1
        all_goals ring
      apply fromCenter
      simp [evenAlternate, mem_shift, hq']
    · have hp' : (x - (3 * d - 1) - (4 - 3 * d), y - 3 - 2 * d) ∈ ladderF d := by
        convert h using 1
        simp only [Prod.mk_add_mk]
        congr 1
        all_goals ring
      apply fromRight
      simp [evenAlternate, mem_shift, hp']
    · have hq' : (x - (4 - 3 * d), y - (3 * d + 2)) ∈ stairF (d - 1) := by
        convert h using 1
        simp only [Prod.mk_add_mk]
        congr 1
        all_goals ring
      apply fromTop
      simp [evenAlternate, hq']

end FLatticePaper.Tiles.AltItem2SecondThreeExit

namespace FLatticePaper.Tiles.AltItem2SecondThreeExit

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction
open Standard StandardClause SurgicalAltTiles PaperAltBase
open AltItem2NeighborCover

private def secondThreeWord (k : ℕ) : Word :=
  List.replicate (k + 1) Digit.three ++ [Digit.two]

private def secondThreeDimension (k : ℕ) : ℤ := 2 * ((k + 1 : ℕ) : ℤ) + 2
private def secondThreeP (d : ℤ) : Fraction := ⟨1, d⟩
private def secondThreeQ (d : ℤ) : Fraction := ⟨1, d - 1⟩

private theorem secondThree_nonbase (k : ℕ) : ¬ IsBase (secondThreeWord k) := by
  intro hb
  have hthree : Digit.three ∈ secondThreeWord k := by simp [secondThreeWord]
  have htwo : Digit.two ∈ secondThreeWord k := by simp [secondThreeWord]
  rcases hb with h | h | h
  · rw [h] at htwo
    simp at htwo
  · have he := h Digit.two htwo
    cases he
  · have he := h Digit.three hthree
    cases he

private theorem secondThree_phase (k : ℕ) : phase (secondThreeWord k) = 0 := by
  simp [secondThreeWord, phase, List.count_append, List.count_replicate]

private theorem secondThree_parents (k : ℕ) :
    parentsAt (secondThreeWord k) =
      ⟨secondThreeP (secondThreeDimension k), secondThreeQ (secondThreeDimension k)⟩ := by
  unfold secondThreeWord
  rw [parentsAt_append_singleton, BaseTileProps.parents_three]
  simp only [Parents.step, Parents.current, Parents.combine, secondThreeP, secondThreeQ,
    secondThreeDimension]
  congr 2 <;> push_cast <;> ring

/-- The second register is the even child of the preceding three-run, also for
`k = 0`; the first register is the odd child of the positive run. -/
private theorem secondThree_std_regs (k : ℕ) :
    (stateAt (secondThreeWord k)).tOdd = ladderF (secondThreeDimension k) ∧
      (stateAt (secondThreeWord k)).tEven = stairF (secondThreeDimension k - 1) := by
  unfold secondThreeWord
  constructor
  · rw [tOdd_snoc_two]
    unfold oddTile
    rw [childTiles_three (by omega)]
    rfl
  · rw [tEven_snoc_two, (BaseRegistersTeX.stateAt_three k).1]
    congr 1
    simp only [secondThreeDimension, Nat.cast_add, Nat.cast_one]
    ring

private theorem secondThree_alt_reg (k : ℕ) :
    (altRegs paperAltBaseTiles (secondThreeWord k)).1 =
      shift (ladderAltF (secondThreeDimension k)) (1, 1) := by
  unfold secondThreeWord
  rw [AltRotStep.altRegs_snoc]
  simp only [altStep, altChild,
    if_pos (AltRotStep.isBase_replicate_three (k + 1))]
  change (AltRotStep.B (List.replicate (k + 1) Digit.three)).1 = _
  rw [AltRotStep.B_three (k + 1) (by omega)]
  rfl

/-- The phase-zero standard offsets are exactly the six model offsets. -/
private theorem even_child_model (d : ℤ) :
    evenChildB false (ladderF d) (stairF (d - 1)) (secondThreeP d) (secondThreeQ d) =
      evenStandard d := by
  have hA2B : texV1Odd (secondThreeP d) +
      (texV2 (secondThreeP d) + texV2 (secondThreeP d)) = (2, 2 * d + 4) := by
    ext <;> simp [texV1Odd, texV2, secondThreeP] <;> ring
  have hU : texV1Even (secondThreeQ d) = (d - 1, 1) := by
    ext <;> simp [texV1Even, secondThreeQ]
  have hUB : texV1Even (secondThreeQ d) + texV2 (secondThreeP d) = (0, d + 2) := by
    ext <;> simp [texV1Even, texV2, secondThreeP, secondThreeQ]
    all_goals ring
  have hV : texV2 (secondThreeQ d) = (2 - d, d) := by
    ext <;> simp [texV2, secondThreeQ]
    all_goals ring
  have hVB : texV2 (secondThreeQ d) + texV2 (secondThreeP d) = (3 - 2 * d, 2 * d + 1) := by
    ext <;> simp [texV2, secondThreeP, secondThreeQ]
    all_goals ring
  simp only [evenChildB]
  rw [hA2B, hUB, hVB, hU, hV]
  rfl

set_option maxHeartbeats 400000 in
/-- The complete phase-zero alternate union includes the shifted alternate parent. -/
private theorem even_alternate_model (d : ℤ) :
    AltRotStep.evenStd false (ladderF d) (stairF (d - 1)) (secondThreeP d) (secondThreeQ d) ∪
      AltRotStep.altP1Part false Digit.two (shift (ladderAltF d) (1, 1))
        (secondThreeP d) (secondThreeQ d) = evenAlternate d := by
  have hP₀ : AltRotStep.offQ0 false (secondThreeP d) (secondThreeQ d) .p1Plus = (d - 1, 1) := by
    ext <;> simp [AltRotStep.offQ0, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff,
      texV1Odd, texV1Even, texV2, secondThreeP, secondThreeQ]
  have hP₁ : AltRotStep.offQ0 false (secondThreeP d) (secondThreeQ d) .p1Minus = (4 - 3 * d, 2 * d) := by
    ext <;> simp [AltRotStep.offQ0, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff,
      texV1Odd, texV1Even, texV2, secondThreeP, secondThreeQ] <;> ring
  have hQ₀ : AltRotStep.offQ0 false (secondThreeP d) (secondThreeQ d) .dsQ1Plus = 0 := by
    ext <;> simp [AltRotStep.offQ0, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff,
      texV1Odd, texV1Even, texV2, secondThreeP, secondThreeQ]
  have hQ₁ : AltRotStep.offQ0 false (secondThreeP d) (secondThreeQ d) .dsQ1Minus = (d + 1, d + 3) := by
    ext <;> simp [AltRotStep.offQ0, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff,
      texV1Odd, texV1Even, texV2, secondThreeP, secondThreeQ] <;> ring
  have hS : AltRotStep.shQ false (secondThreeP d) (secondThreeQ d) = (2 - 2 * d, d) := by
    ext <;> simp [AltRotStep.shQ, SurgicalDict.altShifts, texV1Even, texV2,
      secondThreeP, secondThreeQ]
    all_goals ring
  have hParentOff : SurgicalAlt.coeffOff (texV1Odd (secondThreeP d)) (texV2 (secondThreeP d))
      (texV1Even (secondThreeQ d)) (texV2 (secondThreeQ d)) (0, 0, 0, 1) = (2 - d, d) := by
    ext <;> simp [SurgicalAlt.coeffOff, texV1Odd, texV1Even, texV2,
      secondThreeP, secondThreeQ]
    all_goals ring
  have hParent : AltRotStep.altP1Part false Digit.two (shift (ladderAltF d) (1, 1))
      (secondThreeP d) (secondThreeQ d) = shift (ladderAltF d) (3 - d, d + 1) := by
    change shift (shift (ladderAltF d) (1, 1))
      (SurgicalAlt.coeffOff (texV1Odd (secondThreeP d)) (texV2 (secondThreeP d))
        (texV1Even (secondThreeQ d)) (texV2 (secondThreeQ d)) (0, 0, 0, 1)) = _
    rw [shift_shift, hParentOff]
    congr 1
    ext <;> simp [sub_eq_add_neg, add_comm, add_left_comm]
  have hqMinus : ((2 - 2 * d, d) : Site) + (d + 1, d + 3) = (3 - d, 2 * d + 3) := by
    ext <;> simp <;> ring
  rw [hParent]
  simp only [AltRotStep.evenStd, hP₀, hP₁, hQ₀, hQ₁, hS, SurgicalDict.doubled,
    shift_union, shift_shift, AltRotStep.shift_zero, hqMinus, evenAlternate]
  ac_rfl

private theorem secondThree_standard (k : ℕ) :
    evenTile (secondThreeWord k) = evenStandard (secondThreeDimension k) := by
  rw [evenTile_eq_of_not_base (secondThree_nonbase k)]
  have hr := secondThree_std_regs k
  have hb : (phase (secondThreeWord k) == 1) = false := by simp [secondThree_phase k]
  rw [hr.1, hr.2, secondThree_parents k]
  simp only [hb]
  exact even_child_model (secondThreeDimension k)

private theorem secondThree_alternate (k : ℕ) :
    altEvenTile paperAltBaseTiles (secondThreeWord k) = evenAlternate (secondThreeDimension k) := by
  rw [AltRotStep.altEvenTile_of_not_base paperAltBaseTiles (secondThree_nonbase k)]
  unfold secondThreeWord at *
  rw [AltRotStep.altEvenPieces_snoc]
  have hr := secondThree_std_regs k
  have ha := secondThree_alt_reg k
  have hp := secondThree_parents k
  have hf := secondThree_phase k
  unfold secondThreeWord at hr ha hp hf
  have hb : (phase (List.replicate (k + 1) Digit.three ++ [Digit.two]) == 1) = false := by
    simp [hf]
  rw [hr.1, hr.2, ha, hp]
  simp only [hb]
  exact even_alternate_model (secondThreeDimension k)

set_option maxHeartbeats 400000 in
private theorem secondThree_neighbors (k : ℕ) :
    evenNeighbors (secondThreeWord k) = evenThreeNeighbors (secondThreeDimension k) := by
  let d := secondThreeDimension k
  let w := secondThreeWord k
  have hp : parentsAt w = ⟨secondThreeP d, secondThreeQ d⟩ := secondThree_parents k
  have hf : (parentsAt w).current .even = ⟨3, 3 * d - 1⟩ := by
    rw [hp]
    simp only [Parents.current, Parents.combine, secondThreeP, secondThreeQ]
    congr 1; ring
  have hkernel : (fracEven w).modifiedDeck.kernel = (3 * d - 1, 3) := by
    change ((parentsAt w).current .even).modifiedDeck.kernel = _
    rw [DeckCoverage.modifiedDeck_kernel_of_even (parentsAt_valid w).current_even_parity]
    rw [hf]
    rfl
  have htrans : (fracEven w).modifiedDeck.transverse = (4 - 3 * d, 3 * d + 2) := by
    rw [DeckCoverage.modifiedDeck_transverse]
    change texV2 ((parentsAt w).current .even) = _
    rw [hf]
    ext <;> simp [texV2] <;> ring
  have hzero : (fracEven w).modifiedDeck.combine 0 0 = 0 := by
    simp [PeriodDeck.combine]
  have hright : (fracEven w).modifiedDeck.combine 1 0 = (3 * d - 1, 3) := by
    simp [PeriodDeck.combine, hkernel]
  have htop : (fracEven w).modifiedDeck.combine 0 1 = (4 - 3 * d, 3 * d + 2) := by
    simp [PeriodDeck.combine, htrans]
  have hphase : phase w = 0 := secondThree_phase k
  have halt : altEvenTile paperAltBaseTiles w = evenAlternate d := secondThree_alternate k
  change evenNeighbors w = evenThreeNeighbors d
  simp only [evenNeighbors, hphase, if_true, halt,
    hzero, hright, htop, AltRotStep.shift_zero, evenThreeNeighbors]
  ac_rfl

/-- The even child at the second exit from a positive three-run lies in its
three specified alternate neighbors. -/
theorem even_neighbor_containment_second_three (k : ℕ) :
    EvenNeighborContainment (List.replicate (k + 1) Digit.three ++ [Digit.two]) := by
  change EvenNeighborContainment (secondThreeWord k)
  unfold EvenNeighborContainment
  rw [secondThree_standard k, secondThree_neighbors k]
  apply even_model_subset
  simp only [secondThreeDimension, Nat.cast_add, Nat.cast_one]
  omega

/-- The literal even alternate coverage statement at the second exit from a
positive three-run. -/
theorem even_alt_item2_second_three (k : ℕ) :
    AltItem2Covers (altEvenTile paperAltBaseTiles (List.replicate (k + 1) Digit.three ++ [Digit.two]))
      ((parentsAt (List.replicate (k + 1) Digit.three ++ [Digit.two])).current .even).num
      ((parentsAt (List.replicate (k + 1) Digit.three ++ [Digit.two])).current .even).den :=
  even_covers_of_neighbor_containment _ (even_neighbor_containment_second_three k)

end FLatticePaper.Tiles.AltItem2SecondThreeExit
