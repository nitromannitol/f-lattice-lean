import FLatticePaper.Tiles.ThreeOneHorizontal
import FLatticePaper.Tiles.ThreeTwoEven

/-! Whole-site separation of the far odd-parent copies at the three-run exits. -/

namespace FLatticePaper.Tiles.SameParentSeparatedExits

open FLatticePaper.Farey FLatticePaper.Construction
open Standard StandardClause MixedPieces ChildGlue

private theorem separated {T : Tile} {a b : Site} {height : ℤ}
    (h : ∀ z ∈ T, 0 ≤ z.2 ∧ z.2 ≤ height) (hgap : a.2 + height < b.2) :
    Disjoint (shift T a) (shift T b) := by
  apply Finset.disjoint_left.mpr
  intro z hz₁ hz₂
  have h₁ := (h _ (Standard.mem_shift.mp hz₁)).2
  have h₂ := (h _ (Standard.mem_shift.mp hz₂)).1
  simp only [Prod.snd_sub] at h₁ h₂
  omega

private theorem ladder_span (d : ℤ) (hd : 4 ≤ d) (z : Site) (hz : z ∈ ladderF d) :
    0 ≤ z.2 ∧ z.2 ≤ d + 2 := by
  have hz' := (BaseTileProps.mem_ladderF_ab d hd z.1 z.2).mp hz
  exact hz'.1.2.2

private abbrev first := ThreeOneHorizontal.exitWord
private abbrev firstRun := ThreeOneHorizontal.run
private abbrev den := ThreeOneHorizontal.denominator

private theorem first_offsets (k : ℕ) :
    (evenP (first k)).getD 0 0 = 0 ∧
    (evenP (first k)).getD 1 0 = (1 - den k, den k + 1) ∧
    (evenP (first k)).getD 2 0 = (1, den k + 3) ∧
    (evenP (first k)).getD 3 0 = (2 - den k, 2 * den k + 4) := by
  have hph : phase (first k) = 1 := by
    simp [phase, first, ThreeOneHorizontal.exitWord, ThreeOneHorizontal.run, List.count_replicate]
  have hp : (parentsAt (first k)).odd = ⟨1, den k⟩ := by
    dsimp [first, ThreeOneHorizontal.exitWord, ThreeOneHorizontal.run, den, ThreeOneHorizontal.denominator]
    rw [parentsAt_append_singleton]
    exact BaseTileProps.cur_odd_three (k + 1)
  have hq : (parentsAt (first k)).even = ⟨1, den k + 1⟩ := by
    dsimp [first, ThreeOneHorizontal.exitWord, ThreeOneHorizontal.run, den, ThreeOneHorizontal.denominator]
    rw [parentsAt_append_singleton]
    change (parentsAt (List.replicate (k + 1) Digit.three)).current .even = _
    rw [BaseTileProps.cur_even_three]
    congr 1
  simp [evenP, pOffsetsEven, hph, hp, hq, texV1Even, texV2, Prod.ext_iff]
  all_goals omega

private abbrev firstP (k i : ℕ) : Tile := shift (oddTile (firstRun k)) ((evenP (first k)).getD i 0)

/-- Three cross-pairs at the first exit have disjoint site sets. -/
theorem first_even_P_separated (k : ℕ) :
    Disjoint (firstP k 0) (firstP k 2) ∧
    Disjoint (firstP k 0) (firstP k 3) ∧
    Disjoint (firstP k 1) (firstP k 3) := by
  obtain ⟨h0, h1, h2, h3⟩ := first_offsets k
  have hd : 4 ≤ den k := by unfold den ThreeOneHorizontal.denominator; omega
  have ht : oddTile (firstRun k) = ladderF (den k) := SiteBase.oddTile_rep_three (k + 1) (by omega)
  simp only [firstP, ht, h0, h1, h2, h3]
  refine ⟨separated (ladder_span _ hd) ?_, separated (ladder_span _ hd) ?_,
    separated (ladder_span _ hd) ?_⟩ <;> simp <;> omega

private abbrev secondP (k i : ℕ) : Tile :=
  shift (oddTile (ThreeTwoEven.oddRun k)) ((evenP (ThreeTwoEven.exitWord k)).getD i 0)

/-- The outer cross-pair at the second exit has disjoint site sets. -/
theorem second_even_P_separated (k : ℕ) : Disjoint (secondP k 0) (secondP k 3) := by
  have hd : 4 ≤ ThreeTwoEven.den k := by dsimp [ThreeTwoEven.den, ThreeTwoEven.halfDen]; omega
  have ht : oddTile (ThreeTwoEven.oddRun k) = ladderF (ThreeTwoEven.den k) := by
    rw [ThreeTwoEven.oddRun, SiteBase.oddTile_rep_three (k + 1) (by omega)]
    congr 1
  simp only [secondP, ht, ThreeTwoEven.p0, ThreeTwoEven.p3]
  apply separated (ladder_span _ hd)
  dsimp
  omega

end FLatticePaper.Tiles.SameParentSeparatedExits
