import FLatticePaper.Tiles.ThreeOneHorizontal
import FLatticePaper.Tiles.ThreeTwoEven
import FLatticePaper.Tiles.StackedStripRotation

/-! # Horizontal grade strips at the two even three-run exits -/

namespace FLatticePaper.Tiles.ThreeRunEvenHorizontal

open FLatticePaper.Farey FLatticePaper.Construction
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak ChildGlue MixedPieces
open MixedCompatGeneral StackedStripRotation

namespace First

open ThreeOneHorizontal

private theorem phase_exit (k : ℕ) : phase (exitWord k) = 1 := by
  simp [exitWord, run, phase, List.count_replicate]

private theorem parent_odd (k : ℕ) :
    (parentsAt (exitWord k)).odd = ⟨1, denominator k⟩ := by
  dsimp [exitWord, run, denominator]
  rw [parentsAt_append_singleton]
  exact BaseTileProps.cur_odd_three (k + 1)

private theorem parent_even (k : ℕ) :
    (parentsAt (exitWord k)).even = ⟨1, denominator k + 1⟩ := by
  dsimp [exitWord, run, denominator]
  rw [parentsAt_append_singleton]
  change (parentsAt (List.replicate (k + 1) Digit.three)).current .even = _
  rw [BaseTileProps.cur_even_three]
  congr 1

private theorem frac_odd (k : ℕ) : fracOdd (run k) = ⟨1, denominator k⟩ := by
  exact BaseTileProps.cur_odd_three (k + 1)

private theorem frac_even (k : ℕ) : fracEven (run k) = ⟨1, denominator k + 1⟩ := by
  dsimp [fracEven, run, denominator]
  rw [BaseTileProps.cur_even_three]
  congr 1

private theorem p_offset_two (k : ℕ) :
    (evenP (exitWord k)).getD 2 0 = (1, denominator k + 3) := by
  simp [evenP, pOffsetsEven, phase_exit, parent_odd, parent_even, texV1Even, texV2,
    Prod.ext_iff]; ring

private theorem q_offset_zero (k : ℕ) :
    (evenQ (exitWord k)).getD 0 0 = (2 * denominator k, 2) := by
  simp [evenQ, qOffsetsEven, phase_exit, parent_odd, texV1Odd]

theorem horizontal_sides (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (run k)) ((evenP (exitWord k)).getD 2 0))
    (hq : z ∈ shift (evenTile (run k)) ((evenQ (exitWord k)).getD 0 0)) :
    OS (run k) .hPlus (z - (evenP (exitWord k)).getD 2 0) ∧
      ES (run k) .hMinus (z - (evenQ (exitWord k)).getD 0 0) := by
  have hr := (actual_horizontal_overlap k z).1 ⟨hp, hq⟩
  rw [Standard.mem_shift] at hp hq
  constructor
  · change oddStrip (run k) (z - (evenP (exitWord k)).getD 2 0)
    refine ⟨hp, ?_⟩
    rw [frac_odd, p_offset_two]
    simp only [tCo, Prod.fst_sub, Prod.snd_sub]
    rw [hr.1]
    ring_nf
    omega
  · change evenStrip (run k) (D (XE (run k)) (texV2 (fracEven (run k))) -
      (z - (evenQ (exitWord k)).getD 0 0))
    refine ⟨half_even (run k) _ hq, ?_⟩
    rw [frac_even, q_offset_zero]
    simp only [XE, frac_even, texV1Even, texV2, D, tCo, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_add, Prod.snd_add]
    rw [hr.1]
    ring_nf
    omega

end First

namespace Second

open ThreeTwoEven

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

theorem p2_sides (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (oddRun k)) ((evenP (exitWord k)).getD 2 0))
    (hq : z ∈ shift (evenTile (evenRun k)) ((evenQ (exitWord k)).getD 0 0)) :
    OS (oddRun k) .hPlus (z - (evenP (exitWord k)).getD 2 0) ∧
      ES (evenRun k) .hMinus (z - (evenQ (exitWord k)).getD 0 0) := by
  have hr := (p2_overlap k z).1 ⟨hp,hq⟩
  rw [Standard.mem_shift] at hp hq
  constructor
  · change oddStrip (oddRun k) (z - (evenP (exitWord k)).getD 2 0)
    refine ⟨hp, ?_⟩
    rw [frac_odd, p2]
    simp only [tCo, Prod.fst_sub, Prod.snd_sub]
    rw [hr.1]
    ring_nf
    omega
  · change evenStrip (evenRun k) (D (XE (evenRun k)) (texV2 (fracEven (evenRun k))) -
      (z - (evenQ (exitWord k)).getD 0 0))
    refine ⟨half_even (evenRun k) _ hq, ?_⟩
    rw [frac_even, q0]
    simp only [XE, frac_even, texV1Even, texV2, D, tCo, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_add, Prod.snd_add, sub_zero]
    rw [hr.1]
    ring_nf
    have := den_ge k
    omega

end Second

end FLatticePaper.Tiles.ThreeRunEvenHorizontal
