import FLatticePaper.Tiles.ThreeTwoEven

/-! # Opposite vertical strips at the second three-run exit -/

namespace FLatticePaper.Tiles.ThreeTwoEvenSides

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings MixedCompatEdges MixedCompatGeneral
open MixedStripStrands MixedVerticalStrands JointRot ThreeTwoEven

private theorem halfDen_ge (k : ℕ) : 2 ≤ halfDen k := by
  dsimp [halfDen]
  omega

private theorem den_ge (k : ℕ) : 4 ≤ den k := by
  dsimp [den, halfDen]
  omega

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

/-- The unshifted even copy and first odd copy lie in opposite vertical strips. -/
theorem p0_sides (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 0 0))
    (hq : z ∈ shift (evenTile (evenRun k)) ((evenQ (exitWord k)).getD 0 0)) :
    OS (oddRun k) .vMinus (z - (evenP (exitWord k)).getD 0 0) ∧
      ES (evenRun k) .vPlus (z - (evenQ (exitWord k)).getD 0 0) := by
  have hr := (p0_overlap k z).1 ⟨hp,hq⟩
  have hg := p0_grade_bounds k z hr
  rw [Standard.mem_shift] at hp hq
  constructor
  · change ∃ y, evenStrip (swapW (oddRun k)) y ∧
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
  · change ∃ y, oddStrip (swapW (evenRun k)) y ∧
      z - (evenQ (exitWord k)).getD 0 0 = mulI y + (XE (evenRun k) - (0,1))
    refine ⟨cut (XE (evenRun k)) (z - (evenQ (exitWord k)).getD 0 0), ⟨?_, ?_⟩, ?_⟩
    · exact turn_even (evenRun k) _ hq
    · rw [p0_even_grade, rotated_even]
      exact hg.2
    · exact (cut_inv (XE (evenRun k)) (z - (evenQ (exitWord k)).getD 0 0)).symm

end FLatticePaper.Tiles.ThreeTwoEvenSides
