import FLatticePaper.Tiles.StackedFormDBase
import FLatticePaper.Tiles.SiteBase
import FLatticePaper.Tiles.BaseTileProps

/-! # Even-child contacts after a run of threes and two

The four representatives against the unshifted even register are computed on
full parent site sets and placed on the actual opposite strands.
-/

namespace FLatticePaper.Tiles.ThreeTwoEven

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings MixedCompatEdges MixedCompatGeneral
open MixedStripStrands MixedVerticalStrands JointRot

/-- The odd register. -/
def oddRun (k : ℕ) : Word := List.replicate (k + 1) Digit.three

/-- The even register, including the empty word when `k = 0`. -/
def evenRun (k : ℕ) : Word := List.replicate k Digit.three

/-- Exit from the three-run by two. -/
def exitWord (k : ℕ) : Word := oddRun k ++ [Digit.two]

/-- The half-denominator of the odd parent. -/
def halfDen (k : ℕ) : ℤ := (k : ℤ) + 2

/-- The denominator of the odd parent. -/
def den (k : ℕ) : ℤ := 2 * halfDen k

private theorem halfDen_ge (k : ℕ) : 2 ≤ halfDen k := by
  dsimp [halfDen]
  omega

private theorem den_ge (k : ℕ) : 4 ≤ den k := by
  dsimp [den, halfDen]
  omega

/-- The actual register words at the exit. -/
theorem registers_exit (k : ℕ) :
    regsAt (exitWord k) = (some (oddRun k), some (evenRun k)) := by
  exact StackedFormDBase.registers_three_run_two k

theorem phase_exit (k : ℕ) : phase (exitWord k) = 0 := by
  simp [exitWord, oddRun, phase, List.count_replicate]

private theorem parent_odd (k : ℕ) :
    (parentsAt (exitWord k)).odd = ⟨1, den k⟩ := by
  dsimp [exitWord, oddRun, den, halfDen]
  rw [parentsAt_append_singleton]
  change (parentsAt (List.replicate (k + 1) Digit.three)).current .odd = _
  rw [BaseTileProps.cur_odd_three]
  congr 1

private theorem parent_even (k : ℕ) :
    (parentsAt (exitWord k)).even = ⟨1, den k - 1⟩ := by
  dsimp [exitWord, oddRun, den, halfDen]
  rw [parentsAt_append_singleton]
  change (parentsAt (List.replicate (k + 1) Digit.three)).even = _
  rw [BaseTileProps.parents_three]
  push_cast
  ring

private theorem frac_odd (k : ℕ) : fracOdd (oddRun k) = ⟨1, den k⟩ := by
  dsimp [fracOdd, oddRun, den, halfDen]
  rw [BaseTileProps.cur_odd_three]
  congr 1

private theorem frac_even (k : ℕ) : fracEven (evenRun k) = ⟨1, den k - 1⟩ := by
  dsimp [fracEven, evenRun, den, halfDen]
  rw [BaseTileProps.cur_even_three]
  congr 1
  ring

private theorem rotated_odd (k : ℕ) :
    fracEven (swapW (oddRun k)) = ⟨den k - 1, den k + 1⟩ := by
  show (parentsAt (swapW (oddRun k))).current .even = _
  rw [SiteHullOdd.curE_swapW, Fraction.rotate_of_odd (SiteHullOdd.curO_odd (oddRun k))]
  change (⟨(fracOdd (oddRun k)).den - (fracOdd (oddRun k)).num,
    (fracOdd (oddRun k)).den + (fracOdd (oddRun k)).num⟩ : Fraction) = _
  rw [frac_odd]

private theorem rotated_even (k : ℕ) :
    fracOdd (swapW (evenRun k)) = ⟨halfDen k - 1, halfDen k⟩ := by
  show (parentsAt (swapW (evenRun k))).current .odd = _
  rw [parentsAt_swapW, ← (parentsAt_valid (evenRun k)).rotate_current_even,
    Fraction.rotate_of_even (SiteHullEven.curE_even (evenRun k))]
  change (⟨((fracEven (evenRun k)).den - (fracEven (evenRun k)).num) / 2,
    ((fracEven (evenRun k)).den + (fracEven (evenRun k)).num) / 2⟩ : Fraction) = _
  rw [frac_even]
  dsimp [den]
  congr 1 <;> omega

theorem p0 (k : ℕ) :
    (evenP (exitWord k)).getD 0 0 = (den k - 1, 1) := by
  simp [evenP, pOffsetsEven, phase_exit, parent_odd, parent_even, texV1Even]

theorem p1 (k : ℕ) :
    (evenP (exitWord k)).getD 1 0 = (0, den k + 2) := by
  simp [evenP, pOffsetsEven, phase_exit, parent_odd, parent_even, texV1Even, texV2,
    Prod.ext_iff]; omega

theorem p2 (k : ℕ) :
    (evenP (exitWord k)).getD 2 0 = (2 - den k, den k) := by
  simp [evenP, pOffsetsEven, phase_exit, parent_odd, parent_even, texV2]; omega

theorem p3 (k : ℕ) :
    (evenP (exitWord k)).getD 3 0 = (3 - 2 * den k, 2 * den k + 1) := by
  simp [evenP, pOffsetsEven, phase_exit, parent_odd, parent_even, texV2,
    Prod.ext_iff]; omega

theorem q0 (k : ℕ) : (evenQ (exitWord k)).getD 0 0 = 0 := by
  simp [evenQ, qOffsetsEven, phase_exit]

/-- The second even-parent offset in the phase-zero child. -/
theorem q1 (k : ℕ) :
    (evenQ (exitWord k)).getD 1 0 = (2, 2 * den k + 4) := by
  simp [evenQ, qOffsetsEven, phase_exit, parent_odd, texV1Odd, texV2,
    Prod.ext_iff]; omega

private theorem odd_tile (k : ℕ) : oddTile (oddRun k) = ladderF (den k) := by
  rw [oddRun, SiteBase.oddTile_rep_three (k + 1) (by omega)]
  congr 1

private theorem even_tile (k : ℕ) : evenTile (evenRun k) = stairF (den k - 1) := by
  rw [evenRun, SiteBase.evenTile_rep_three]
  congr 1
  simp [den, halfDen]
  ring

private theorem vertical_coordinates (d : ℤ) (hd : 4 ≤ d) (x y : ℤ) :
    ((x - (d - 1), y - 1) ∈ ladderF d ∧ (x, y) ∈ stairF (d - 1)) ↔
      (x = d - 1 ∧ y = 1) ∨ (1 ≤ x ∧ x ≤ d - 1 ∧ x + y = d + 1) ∨
      (x = 2 ∧ y = d) := by
  have hq : 3 ≤ d - 1 := by omega
  rw [BaseTileProps.mem_ladderF_ab d hd, BaseTileProps.mem_stairF_ab (d - 1) hq]
  omega

private theorem horizontal_coordinates (d : ℤ) (hd : 4 ≤ d) (x y : ℤ) :
    ((x - (2 - d), y - d) ∈ ladderF d ∧ (x, y) ∈ stairF (d - 1)) ↔
      y = d ∧ 3 - d ≤ x ∧ x ≤ 1 := by
  have hq : 3 ≤ d - 1 := by omega
  rw [BaseTileProps.mem_ladderF_ab d hd, BaseTileProps.mem_stairF_ab (d - 1) hq]
  omega

private theorem above_coordinates (d : ℤ) (hd : 4 ≤ d) (a b x y : ℤ) (hb : d < b)
    (hp : (x - a, y - b) ∈ ladderF d) : (x, y) ∉ stairF (d - 1) := by
  have hq : 3 ≤ d - 1 := by omega
  rw [BaseTileProps.mem_ladderF_ab d hd] at hp
  rw [BaseTileProps.mem_stairF_ab (d - 1) hq]
  omega

/-- The first actual pair is the diagonal and its two endpoints. -/
theorem p0_overlap (k : ℕ) (z : Site) :
    (z ∈ shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 0 0) ∧
      z ∈ shift (evenTile (evenRun k)) ((evenQ (exitWord k)).getD 0 0)) ↔
      (z.1 = den k - 1 ∧ z.2 = 1) ∨
      (1 ≤ z.1 ∧ z.1 ≤ den k - 1 ∧ z.1 + z.2 = den k + 1) ∨
      (z.1 = 2 ∧ z.2 = den k) := by
  rcases z with ⟨x,y⟩
  rw [Standard.mem_shift, Standard.mem_shift, p0, q0, odd_tile, even_tile]
  simpa only [Prod.mk_sub_mk, sub_zero] using
    vertical_coordinates (den k) (den_ge k) x y

/-- The second actual odd copy misses the unshifted even copy. -/
theorem p1_disjoint (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 1 0)) :
    z ∉ shift (evenTile (evenRun k)) ((evenQ (exitWord k)).getD 0 0) := by
  rcases z with ⟨x,y⟩
  rw [Standard.mem_shift, p1, odd_tile] at hp
  rw [Standard.mem_shift, q0, even_tile]
  simpa using above_coordinates (den k) (den_ge k) 0 (den k + 2) x y (by omega) hp

/-- The third actual pair is the indicated horizontal row. -/
theorem p2_overlap (k : ℕ) (z : Site) :
    (z ∈ shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 2 0) ∧
      z ∈ shift (evenTile (evenRun k)) ((evenQ (exitWord k)).getD 0 0)) ↔
      z.2 = den k ∧ 3 - den k ≤ z.1 ∧ z.1 ≤ 1 := by
  rcases z with ⟨x,y⟩
  rw [Standard.mem_shift, Standard.mem_shift, p2, q0, odd_tile, even_tile]
  simpa only [Prod.mk_sub_mk, sub_zero] using
    horizontal_coordinates (den k) (den_ge k) x y

/-- The fourth actual odd copy misses the unshifted even copy. -/
theorem p3_disjoint (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 3 0)) :
    z ∉ shift (evenTile (evenRun k)) ((evenQ (exitWord k)).getD 0 0) := by
  rcases z with ⟨x,y⟩
  rw [Standard.mem_shift, p3, odd_tile] at hp
  rw [Standard.mem_shift, q0, even_tile]
  simpa using above_coordinates (den k) (den_ge k) (3 - 2 * den k) (2 * den k + 1) x y
    (by have := den_ge k; omega) hp

/-- The horizontal row lies on the actual opposite horizontal strands. -/
theorem p2_strands (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 2 0))
    (hq : z ∈ shift (evenTile (evenRun k)) ((evenQ (exitWord k)).getD 0 0)) :
    z - (evenP (exitWord k)).getD 2 0 ∈ oddStr (oddRun k) 0 ∧
      z - (evenQ (exitWord k)).getD 0 0 ∈ evenStr (evenRun k) 2 := by
  have hr := (p2_overlap k z).1 ⟨hp,hq⟩
  rw [Standard.mem_shift] at hp hq
  constructor
  · apply strand0_odd
    change oddStrip (oddRun k) (z - (evenP (exitWord k)).getD 2 0)
    refine ⟨hp, ?_⟩
    rw [frac_odd, p2]
    simp only [tCo, Prod.fst_sub, Prod.snd_sub]
    rw [hr.1]
    ring_nf
    omega
  · apply strand2_even
    change evenStrip (evenRun k) (D (XE (evenRun k)) (texV2 (fracEven (evenRun k))) -
      (z - (evenQ (exitWord k)).getD 0 0))
    refine ⟨half_even (evenRun k) _ hq, ?_⟩
    rw [frac_even, q0]
    simp only [XE, frac_even, texV1Even, texV2, D, tCo, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_add, Prod.snd_add, sub_zero]
    rw [hr.1]
    ring_nf
    have := den_ge k
    omega

private theorem p0_odd_grade (k : ℕ) (z : Site) :
    tCo (fracEven (swapW (oddRun k)))
      (cut (XO (oddRun k)) (D (XO (oddRun k)) (texV2 (fracOdd (oddRun k))) -
        (z - (evenP (exitWord k)).getD 0 0))) =
      (den k - 1) * (den k + 2 - z.2) - (den k + 1) * (z.1 - 1) := by
  rw [p0]
  simp [rotated_odd, frac_odd, cut, D, XO, tCo, texV1Odd, texV2, rotR]; ring

private theorem p0_even_grade (k : ℕ) (z : Site) :
    tCo (fracOdd (swapW (evenRun k)))
      (cut (XE (evenRun k)) (z - (evenQ (exitWord k)).getD 0 0)) =
      (halfDen k - 1) * z.2 - halfDen k * (den k - 1 - z.1) := by
  rw [q0]
  simp [rotated_even, frac_even, cut, XE, tCo, texV1Even, rotR]

private theorem p0_grade_bounds (k : ℕ) (z : Site)
    (hr : (z.1 = den k - 1 ∧ z.2 = 1) ∨
      (1 ≤ z.1 ∧ z.1 ≤ den k - 1 ∧ z.1 + z.2 = den k + 1) ∨
      (z.1 = 2 ∧ z.2 = den k)) :
    -(den k - 1) < (den k - 1) * (den k + 2 - z.2) -
        (den k + 1) * (z.1 - 1) ∧
      -(halfDen k - 1) < (halfDen k - 1) * z.2 -
        halfDen k * (den k - 1 - z.1) := by
  have hd := den_ge k
  have hj := halfDen_ge k
  rcases hr with ⟨hx,hy⟩ | ⟨hx0,hx1,hxy⟩ | ⟨hx,hy⟩
  · rw [hx,hy]
    dsimp [den]
    constructor <;> nlinarith
  · have hy : z.2 = den k + 1 - z.1 := by omega
    rw [hy]
    dsimp [den] at *
    constructor <;> nlinarith
  · rw [hx,hy]
    dsimp [den]
    constructor <;> nlinarith

/-- The first contact lies on the actual opposite vertical strands. -/
theorem p0_strands (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 0 0))
    (hq : z ∈ shift (evenTile (evenRun k)) ((evenQ (exitWord k)).getD 0 0)) :
    z - (evenP (exitWord k)).getD 0 0 ∈ oddStr (oddRun k) 1 ∧
      z - (evenQ (exitWord k)).getD 0 0 ∈ evenStr (evenRun k) 3 := by
  have hr := (p0_overlap k z).1 ⟨hp,hq⟩
  have hg := p0_grade_bounds k z hr
  rw [Standard.mem_shift] at hp hq
  constructor
  · apply strand1_odd
    change ∃ y, evenStrip (swapW (oddRun k)) y ∧
      D (XO (oddRun k)) (texV2 (fracOdd (oddRun k))) -
          (z - (evenP (exitWord k)).getD 0 0) =
        mulI y + (XO (oddRun k) - (0,1))
    let a := D (XO (oddRun k)) (texV2 (fracOdd (oddRun k))) -
      (z - (evenP (exitWord k)).getD 0 0)
    refine ⟨cut (XO (oddRun k)) a, ⟨?_, ?_⟩, ?_⟩
    · apply turn_odd
      exact half_odd (oddRun k) _ hp
    · change -(fracEven (swapW (oddRun k))).num <
        tCo (fracEven (swapW (oddRun k)))
          (cut (XO (oddRun k)) (D (XO (oddRun k)) (texV2 (fracOdd (oddRun k))) -
            (z - (evenP (exitWord k)).getD 0 0)))
      rw [p0_odd_grade, rotated_odd]
      exact hg.1
    · exact (cut_inv (XO (oddRun k)) a).symm
  · apply strand3_even
    change ∃ y, oddStrip (swapW (evenRun k)) y ∧
      z - (evenQ (exitWord k)).getD 0 0 = mulI y + (XE (evenRun k) - (0,1))
    refine ⟨cut (XE (evenRun k)) (z - (evenQ (exitWord k)).getD 0 0), ⟨?_, ?_⟩, ?_⟩
    · exact turn_even (evenRun k) _ hq
    · rw [p0_even_grade, rotated_even]
      exact hg.2
    · exact (cut_inv (XE (evenRun k)) (z - (evenQ (exitWord k)).getD 0 0)).symm

/-- The first pair is stacked on the actual registers. -/
theorem p0_stacked (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 0 0))
    (hq : z ∈ shift (evenTile (evenRun k)) ((evenQ (exitWord k)).getD 0 0)) :
    StackedFormD.StackedAt (oddRun k) (evenRun k)
      (z - (evenP (exitWord k)).getD 0 0) (z - (evenQ (exitWord k)).getD 0 0) :=
  Or.inr (Or.inr (Or.inl (p0_strands k z hp hq)))

/-- The third pair is stacked on the actual registers. -/
theorem p2_stacked (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 2 0))
    (hq : z ∈ shift (evenTile (evenRun k)) ((evenQ (exitWord k)).getD 0 0)) :
    StackedFormD.StackedAt (oddRun k) (evenRun k)
      (z - (evenP (exitWord k)).getD 2 0) (z - (evenQ (exitWord k)).getD 0 0) :=
  Or.inl (p2_strands k z hp hq)

end FLatticePaper.Tiles.ThreeTwoEven
