import FLatticePaper.Tiles.StackedFormD
import FLatticePaper.Tiles.SiteBase
import FLatticePaper.Tiles.BaseTileProps
import FLatticePaper.Tiles.WeakStepPaper
import FLatticePaper.Tiles.CommonExtensionWitness

/-! # Mixed contacts at a first exit from a run of threes

The two specified overlaps use the full ladder and staircase site sets, at the
actual even-child offsets. The horizontal contact lies on opposite horizontal
strands of the nonempty register.
-/

namespace FLatticePaper.Tiles.ThreeOneHorizontal

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings MixedCompatEdges MixedCompatGeneral
open StandardBoundary CommonExtWitness

/-- The common register at the first exit. -/
def run (k : ℕ) : Word := List.replicate (k + 1) Digit.three

/-- A run of threes followed by one. -/
def exitWord (k : ℕ) : Word := run k ++ [Digit.one]

/-- Denominator of the odd parent at the first exit. -/
def denominator (k : ℕ) : ℤ := 2 * ((k + 1 : ℕ) : ℤ) + 2

/-- The two registers are the nonempty run at its first exit. -/
theorem registers_exit (k : ℕ) :
    regsAt (exitWord k) = (some (run k), some (run k)) := by
  rw [exitWord, WeakStepPaper.regsAt_snoc]
  rfl

private theorem denominator_ge (k : ℕ) : 4 ≤ denominator k := by
  dsimp [denominator]
  omega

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

private theorem p_offset_one (k : ℕ) :
    (evenP (exitWord k)).getD 1 0 = (1 - denominator k, denominator k + 1) := by
  simp [evenP, pOffsetsEven, phase_exit, parent_odd, parent_even, texV2, add_comm]

private theorem p_offset_two (k : ℕ) :
    (evenP (exitWord k)).getD 2 0 = (1, denominator k + 3) := by
  simp [evenP, pOffsetsEven, phase_exit, parent_odd, parent_even, texV1Even, texV2,
    Prod.ext_iff]; ring

private theorem q_offset_zero (k : ℕ) :
    (evenQ (exitWord k)).getD 0 0 = (2 * denominator k, 2) := by
  simp [evenQ, qOffsetsEven, phase_exit, parent_odd, texV1Odd]

private theorem odd_tile (k : ℕ) : oddTile (run k) = ladderF (denominator k) := by
  exact SiteBase.oddTile_rep_three (k + 1) (by omega)

private theorem even_tile (k : ℕ) : evenTile (run k) = stairF (denominator k + 1) := by
  dsimp [run, denominator]
  rw [SiteBase.evenTile_rep_three]
  congr 1

/-- Exact contact of the translates by `B` and `A`. -/
theorem vertical_coordinates (d : ℤ) (hd : 4 ≤ d) (x y : ℤ) :
    ((x - (1 - d), y - (d + 1)) ∈ ladderF d ∧
      (x - 2 * d, y - 2) ∈ stairF (d + 1)) ↔
      x = d + 1 ∧ d + 2 ≤ y ∧ y ≤ d + 4 := by
  have he : 3 ≤ d + 1 := by omega
  rw [BaseTileProps.mem_ladderF_ab d hd, BaseTileProps.mem_stairF_ab (d + 1) he]
  omega

/-- Exact contact of the translates by `U + V` and `A`. -/
theorem horizontal_coordinates (d : ℤ) (hd : 4 ≤ d) (x y : ℤ) :
    ((x - 1, y - (d + 3)) ∈ ladderF d ∧
      (x - 2 * d, y - 2) ∈ stairF (d + 1)) ↔
      y = d + 4 ∧ d + 1 ≤ x ∧ x ≤ 2 * d + 1 := by
  have he : 3 ≤ d + 1 := by omega
  rw [BaseTileProps.mem_ladderF_ab d hd, BaseTileProps.mem_stairF_ab (d + 1) he]
  omega

/-- The vertical three-site segment at the actual first-exit offsets. -/
theorem actual_vertical_overlap (k : ℕ) (z : Site) :
    (z ∈ shift (oddTile (run k)) ((evenP (exitWord k)).getD 1 0) ∧
      z ∈ shift (evenTile (run k)) ((evenQ (exitWord k)).getD 0 0)) ↔
      z.1 = denominator k + 1 ∧ denominator k + 2 ≤ z.2 ∧
        z.2 ≤ denominator k + 4 := by
  rcases z with ⟨x, y⟩
  rw [Standard.mem_shift, Standard.mem_shift, p_offset_one, q_offset_zero, odd_tile, even_tile]
  simpa only [Prod.mk_sub_mk] using
    vertical_coordinates (denominator k) (denominator_ge k) x y

/-- The horizontal row at the actual first-exit offsets. -/
theorem actual_horizontal_overlap (k : ℕ) (z : Site) :
    (z ∈ shift (oddTile (run k)) ((evenP (exitWord k)).getD 2 0) ∧
      z ∈ shift (evenTile (run k)) ((evenQ (exitWord k)).getD 0 0)) ↔
      z.2 = denominator k + 4 ∧ denominator k + 1 ≤ z.1 ∧
        z.1 ≤ 2 * denominator k + 1 := by
  rcases z with ⟨x, y⟩
  rw [Standard.mem_shift, Standard.mem_shift, p_offset_two, q_offset_zero, odd_tile, even_tile]
  simpa only [Prod.mk_sub_mk] using
    horizontal_coordinates (denominator k) (denominator_ge k) x y

/-- The horizontal contact lies on the actual opposite horizontal strands. -/
theorem horizontal_strands (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (run k)) ((evenP (exitWord k)).getD 2 0))
    (hq : z ∈ shift (evenTile (run k)) ((evenQ (exitWord k)).getD 0 0)) :
    z - (evenP (exitWord k)).getD 2 0 ∈ oddStr (run k) 0 ∧
      z - (evenQ (exitWord k)).getD 0 0 ∈ evenStr (run k) 2 := by
  have hr := (actual_horizontal_overlap k z).1 ⟨hp, hq⟩
  rw [Standard.mem_shift] at hp hq
  constructor
  · apply MixedStripStrands.strand0_odd
    change oddStrip (run k) (z - (evenP (exitWord k)).getD 2 0)
    refine ⟨hp, ?_⟩
    rw [frac_odd, p_offset_two]
    simp only [tCo, Prod.fst_sub, Prod.snd_sub]
    rw [hr.1]
    ring_nf
    omega
  · apply MixedStripStrands.strand2_even
    change evenStrip (run k) (D (XE (run k)) (texV2 (fracEven (run k))) -
      (z - (evenQ (exitWord k)).getD 0 0))
    refine ⟨half_even (run k) _ hq, ?_⟩
    rw [frac_even, q_offset_zero]
    simp only [XE, frac_even, texV1Even, texV2, D, tCo, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_add, Prod.snd_add]
    rw [hr.1]
    ring_nf
    omega

private theorem odd_terminal_column (k : ℕ) (t : ℤ) (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    ((2 * denominator k, 1 + t) : Site) ∈ oddStr (run k) 0 := by
  have hlo := StringCorners.clauseB_forward_last (run k)
  have hll := (FLatticePaper.Tiles.hWordOf_head_last (run k) false).2
  have hb : ∀ f : Bool, ((1, t) : Site) ∈ baseSites Letter.p f := by
    intro f
    interval_cases t <;> simp [baseSites]
  have hm := mem_stringSites_last false false (hWordOf (run k) false)
    (almostV₁ (oddBottom (run k)) - (1, 1)) Letter.p hlo hll (1, t) hb
  have hm' : ((2 * denominator k, 1 + t) : Site) ∈
      stringSites false false (hWordOf (run k) false) := by
    convert hm using 1;
      simp [sum_oddBottom, frac_odd, texV1Odd]
  simpa [oddStr, strSet, strPart, SiteLowLeft.lowLeft_oddTile] using hm'

private theorem even_terminal_column (k : ℕ) (t : ℤ) (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    ((denominator k + 1, t) : Site) ∈ evenStr (run k) 0 := by
  have hlo := StringCorners.clauseB_forward_last_even (run k)
  have hll := (FLatticePaper.Tiles.hWordOf_head_last (run k) true).2
  have hb : ∀ f : Bool, ((1, t) : Site) ∈ baseSites Letter.p f := by
    intro f
    interval_cases t <;> simp [baseSites]
  have hm := mem_stringSites_last false false (hWordOf (run k) true)
    (almostV₁ (evenBottom (run k)) - (1, 1)) Letter.p hlo hll (1, t) hb
  have hm' : ((denominator k + 1, t) : Site) ∈
      stringSites false false (hWordOf (run k) true) := by
    convert hm using 1;
      simp [sum_evenBottom, frac_even, texV1Even]
  simpa [evenStr, strSet, strPart, SiteLowLeft.lowLeft_evenTile] using hm'

/-- The three-site contact also lies on the two actual horizontal strands. -/
theorem vertical_strands (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (run k)) ((evenP (exitWord k)).getD 1 0))
    (hq : z ∈ shift (evenTile (run k)) ((evenQ (exitWord k)).getD 0 0)) :
    z - (evenP (exitWord k)).getD 1 0 ∈ oddStr (run k) 0 ∧
      z - (evenQ (exitWord k)).getD 0 0 ∈ evenStr (run k) 2 := by
  have hr := (actual_vertical_overlap k z).1 ⟨hp, hq⟩
  let t : ℤ := z.2 - denominator k - 2
  have ht0 : 0 ≤ t := by dsimp [t]; omega
  have ht2 : t ≤ 2 := by dsimp [t]; omega
  constructor
  · have h := odd_terminal_column k t ht0 ht2
    convert h using 1
    apply Prod.ext <;>
      simp only [p_offset_one, Prod.fst_sub, Prod.snd_sub] <;>
      omega
  · have h := even_terminal_column k (2 - t) (by omega) (by omega)
    have hs : ((denominator k + 1, 2 - t) : Site) ∈
        stringSites false false (hWordOf (run k) true) := by
      simpa [evenStr, strSet, strPart, SiteLowLeft.lowLeft_evenTile] using h
    have hm : halfTurn (evenTile (run k)) ((denominator k + 1, 2 - t) : Site) ∈
        (stringSites false false (hWordOf (run k) true)).map (halfTurn (evenTile (run k))) :=
      List.mem_map.mpr ⟨_, hs, rfl⟩
    have hmap :
        halfTurn (evenTile (run k)) ((denominator k + 1, 2 - t) : Site) ∈
          evenStr (run k) 2 := by
      simpa [evenStr, strSet, strPart, SiteLowLeft.lowLeft_evenTile] using hm
    convert hmap using 1
    rw [MixedStripStrands.halfTurn_even, frac_even, q_offset_zero]
    apply Prod.ext <;>
      simp only [XE, frac_even, texV1Even, texV2, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub] <;>
      omega

/-- The vertical contact is stacked on the two actual registers. -/
theorem vertical_stacked (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (run k)) ((evenP (exitWord k)).getD 1 0))
    (hq : z ∈ shift (evenTile (run k)) ((evenQ (exitWord k)).getD 0 0)) :
    StackedFormD.StackedAt (run k) (run k)
      (z - (evenP (exitWord k)).getD 1 0)
      (z - (evenQ (exitWord k)).getD 0 0) :=
  Or.inl (vertical_strands k z hp hq)

/-- The horizontal contact is stacked on the two actual registers. -/
theorem horizontal_stacked (k : ℕ) (z : Site)
    (hp : z ∈ shift (oddTile (run k)) ((evenP (exitWord k)).getD 2 0))
    (hq : z ∈ shift (evenTile (run k)) ((evenQ (exitWord k)).getD 0 0)) :
    StackedFormD.StackedAt (run k) (run k)
      (z - (evenP (exitWord k)).getD 2 0)
      (z - (evenQ (exitWord k)).getD 0 0) :=
  Or.inl (horizontal_strands k z hp hq)

end FLatticePaper.Tiles.ThreeOneHorizontal
