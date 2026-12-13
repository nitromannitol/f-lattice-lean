import FLatticePaper.Tiles.PairedGradeStrips
import FLatticePaper.Tiles.ThreeOneHorizontal
import FLatticePaper.Tiles.ThreeExitCoordinates
import FLatticePaper.Tiles.ThreeOneVerticalGeometry
import FLatticePaper.Tiles.StackedHalfTurn

/-! # Mixed odd-child geometry at the first exit from a three-run -/

namespace FLatticePaper.Tiles.ThreeOneOddGeometry

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle
open MixedCompatGeneral MixedCompatEdges ThreeOneHorizontal

private theorem denominator_ge (k : ℕ) : 4 ≤ denominator k := by
  dsimp [denominator]
  omega

private theorem odd_fraction (k : ℕ) : fracOdd (run k) = ⟨1, denominator k⟩ :=
  BaseTileProps.cur_odd_three (k + 1)

private theorem even_fraction (k : ℕ) : fracEven (run k) = ⟨1, denominator k + 1⟩ := by
  dsimp [fracEven, run, denominator]
  rw [BaseTileProps.cur_even_three]
  congr 1

private theorem odd_tile (k : ℕ) : oddTile (run k) = ladderF (denominator k) :=
  SiteBase.oddTile_rep_three (k + 1) (by omega)

private theorem even_tile (k : ℕ) : evenTile (run k) = stairF (denominator k + 1) := by
  dsimp [run, denominator]
  rw [SiteBase.evenTile_rep_three]
  congr 1

/-- Grade bounds on the actual parents imply the opposite horizontal paired strands. -/
private theorem horizontal_of_grades (k : ℕ) (z b : Site)
    (hp : z ∈ oddTile (run k)) (hq : z - b ∈ evenTile (run k))
    (hpg : 0 ≤ tCo (fracOdd (run k)) (D (XO (run k)) (texV2 (fracOdd (run k))) - z))
    (hqg : 0 ≤ tCo (fracEven (run k)) (z - b)) :
    PairedGradeStrips.Paired (run k) (run k) z (z - b) := by
  have hpSide : OS (run k) .hMinus z := by
    change oddStrip (run k) (D (XO (run k)) (texV2 (fracOdd (run k))) - z)
    refine ⟨half_odd (run k) z hp, ?_⟩
    have hnum : (fracOdd (run k)).num = 1 := by rw [odd_fraction]
    rw [hnum]
    omega
  have hqSide : ES (run k) .hPlus (z - b) := by
    change evenStrip (run k) (z - b)
    refine ⟨hq, ?_⟩
    have hnum : (fracEven (run k)).num = 1 := by rw [even_fraction]
    rw [hnum]
    omega
  exact ⟨.hMinus, hpSide, hqSide⟩

/-- The left horizontal representative is on the actual opposite horizontal strands. -/
theorem horizontal_left_paired (k : ℕ) (z : Site)
    (hp : z ∈ oddTile (run k))
    (hq : z - (1 - denominator k, denominator k + 1) ∈ evenTile (run k)) :
    PairedGradeStrips.Paired (run k) (run k) z (z - (1 - denominator k, denominator k + 1)) := by
  have hp' : z ∈ ladderF (denominator k) := by simpa only [odd_tile] using hp
  have hq' : z - (1 - denominator k, denominator k + 1) ∈ stairF (denominator k + 1) := by
    simpa only [even_tile] using hq
  have hc : z.2 = denominator k + 1 ∧ 2 - denominator k ≤ z.1 ∧ z.1 ≤ 2 := by
    obtain ⟨x, y⟩ := z
    simpa only [Prod.mk_sub_mk, Prod.fst, Prod.snd] using
      (ThreeExitCoordinates.odd_one_horizontal_left (denominator k) (denominator_ge k) x y).mp ⟨hp', hq'⟩
  apply horizontal_of_grades k z (1 - denominator k, denominator k + 1) hp hq
  · simp only [D, XO, odd_fraction, texV1Odd, texV2, tCo, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub]
    rw [hc.1]
    nlinarith [hc.2.2]
  · simp only [even_fraction, tCo, Prod.fst_sub, Prod.snd_sub]
    rw [hc.1]
    nlinarith [hc.2.1]


/-- The left contact lies on the original paired strands. -/
theorem horizontal_left (k : ℕ) (z : Site)
    (hp : z ∈ oddTile (run k))
    (hq : z - (1 - denominator k, denominator k + 1) ∈ evenTile (run k)) :
    StackedFormD.StackedAt (run k) (run k) z (z - (1 - denominator k, denominator k + 1)) :=
  PairedGradeStrips.stacked_of_paired (horizontal_left_paired k z hp hq)

/-- The right horizontal representative is on the actual opposite horizontal strands. -/
theorem horizontal_right_paired (k : ℕ) (z : Site)
    (hp : z ∈ oddTile (run k))
    (hq : z - (2, denominator k + 2) ∈ evenTile (run k)) :
    PairedGradeStrips.Paired (run k) (run k) z (z - (2, denominator k + 2)) := by
  have hp' : z ∈ ladderF (denominator k) := by simpa only [odd_tile] using hp
  have hq' : z - (2, denominator k + 2) ∈ stairF (denominator k + 1) := by
    simpa only [even_tile] using hq
  have hc : z.2 = denominator k + 2 ∧ 3 ≤ z.1 ∧ z.1 ≤ denominator k + 2 := by
    obtain ⟨x, y⟩ := z
    simpa only [Prod.mk_sub_mk, Prod.fst, Prod.snd] using
      (ThreeExitCoordinates.odd_one_horizontal_right (denominator k) (denominator_ge k) x y).mp ⟨hp', hq'⟩
  apply horizontal_of_grades k z (2, denominator k + 2) hp hq
  · simp only [D, XO, odd_fraction, texV1Odd, texV2, tCo, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub]
    rw [hc.1]
    nlinarith [hc.2.2]
  · simp only [even_fraction, tCo, Prod.fst_sub, Prod.snd_sub]
    rw [hc.1]
    nlinarith [hc.2.1]


/-- The right contact lies on the original paired strands. -/
theorem horizontal_right (k : ℕ) (z : Site)
    (hp : z ∈ oddTile (run k))
    (hq : z - (2, denominator k + 2) ∈ evenTile (run k)) :
    StackedFormD.StackedAt (run k) (run k) z (z - (2, denominator k + 2)) :=
  PairedGradeStrips.stacked_of_paired (horizontal_right_paired k z hp hq)

/-- The second even copy is disjoint from the origin odd copy. -/
theorem right_empty (k : ℕ) (z : Site) (hp : z ∈ oddTile (run k)) :
    z - (3 * denominator k + 1, 3) ∉ evenTile (run k) := by
  have hp' : z ∈ ladderF (denominator k) := by simpa only [odd_tile] using hp
  obtain ⟨x, y⟩ := z
  simpa only [even_tile, Prod.mk_sub_mk] using
    ThreeExitCoordinates.odd_one_right_empty (denominator k) (denominator_ge k) x y hp'

end FLatticePaper.Tiles.ThreeOneOddGeometry
