import FLatticePaper.Tiles.LDisjointArith
import FLatticePaper.Tiles.LBaseHeads

/-! # The separation of the L-corrections from the opposite copies at the base ancestors

When the odd register `u` of the prefix `u s` is a base word (`2^j`, `3^j`, or the empty word as `2^0`), the heads are copies of
the explicit base alternate odd tile, whose strip in `s = [z, v_{p,2}]` is read off the explicit tile: `0 ≤ s ≤ 4 j² + 18 j + 14`
for `2^j` (`p = (j + 1)/(j + 2)`) and `1 - 2 j ≤ s ≤ 8 j² + 26 j + 13` for `3^j` (`p = 1/(2 j + 2)`). The stems, the bridge and
the opposite copy are standard tiles, read through their bands as for the other ancestors; at the double prefix `2^(j+1)` the
bridge is `T_{1/1}` and the enlarged tile `T^d_{1/1}` is explicit. -/

namespace FLatticePaper.Tiles.LDisjointBase

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard JointFamily
open FLatticePaper.Tiles.CorrectedCellsBands (cross Band)
open FLatticePaper.Tiles.LCorrecProps (altOddT)
open FLatticePaper.Tiles.AltStrips
open FLatticePaper.Tiles.LBaseHeads (twos mem_head)

/-- The base word `3^j`. -/
abbrev threes (j : ℕ) : Word := List.replicate j Digit.three

/-! ### The strips of the base alternate odd tiles -/

theorem bO_twos (j : ℕ) : bO (twos j) = ((-1 : ℤ), 2 * (j : ℤ) + 3) := by
  simp only [bO, nO, dO, BaseTileProps.parents_two]; ext <;> ring

theorem bO_threes (j : ℕ) : bO (threes j) = (-(2 * (j : ℤ) + 1), 2 * (j : ℤ) + 3) := by
  simp only [bO, nO, dO, BaseTileProps.parents_three]; ext <;> ring

/-- **The strip of the base alternate odd tile of `2^j`**: `0 ≤ s ≤ 4 j² + 18 j + 14`. -/
theorem head_s_twos (j : ℕ) (z : Site) (hz : z ∈ altOddT (twos j)) :
    0 ≤ cross z (bO (twos j)) ∧ cross z (bO (twos j)) ≤ 4 * (j : ℤ) ^ 2 + 18 * j + 14 := by
  rw [mem_head] at hz
  obtain ⟨-, h⟩ := hz
  rw [bO_twos]
  simp only [cross]
  have hj : (0 : ℤ) ≤ j := Int.natCast_nonneg j
  obtain ⟨a, b⟩ := z
  simp only at h ⊢
  rcases h with h | h | h | h | h | h <;> constructor <;> nlinarith

/-- `T̂` of `3^j`, `j ≥ 1`: the ladder `ladderAltF (2 j + 2)` moved by `(1, 1)`. -/
theorem head_shape_threes (j : ℕ) (hj : 1 ≤ j) :
    altOddT (threes j) = shift (PaperAltBase.ladderAltF (2 * (j : ℤ) + 2)) (1, 1) := by
  unfold altOddT
  rw [AltRotStep.altOddTile_of_base _ (AltRotStep.isBase_replicate_three j)]
  change (AltRotStep.B (threes j)).1 = _
  rw [AltRotStep.B_three _ hj]

/-- **The strip of the base alternate odd tile of `3^j`**, `j ≥ 1`: `1 - 2 j ≤ s ≤ 8 j² + 26 j + 13`. -/
theorem head_s_threes (j : ℕ) (hj : 1 ≤ j) (z : Site) (hz : z ∈ altOddT (threes j)) :
    1 - 2 * (j : ℤ) ≤ cross z (bO (threes j)) ∧ cross z (bO (threes j)) ≤ 8 * (j : ℤ) ^ 2 + 26 * j + 13 := by
  rw [head_shape_threes j hj, mem_shift] at hz
  simp only [PaperAltBase.ladderAltF, PaperAltBase.boxF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Prod.ext_iff, Prod.fst_sub, Prod.snd_sub] at hz
  rw [bO_threes]
  simp only [cross]
  have hj' : (1 : ℤ) ≤ j := by exact_mod_cast hj
  obtain ⟨a, b⟩ := z
  simp only at hz ⊢
  obtain ⟨-, h, hn⟩ := hz
  rcases h with (h | h) | h | h <;> constructor <;> nlinarith

/-- **The sharp lower end of the strip of `T(p)`** when `d ≤ 3 n`: `0 ≤ [z, v_{p,2}]`. -/
theorem std_s0 (U : Word) (h3 : (SiteInduction.curO U).den ≤ 3 * (SiteInduction.curO U).num) (z : Site)
    (hz : z ∈ oddTile U) : 0 ≤ cross z (texV2 (SiteInduction.curO U)) := by
  obtain ⟨hn, hnd⟩ := SiteHullOdd.curO_pos_lt U
  rw [CorrectedCellsBands.odd_band] at hz
  simp only [Band, CorrectedCellsBands.allowances, CorrectedCellsBands.probe, mulI, Nat.cast_zero, zero_mul,
    add_zero] at hz
  obtain ⟨-, -, h3', -⟩ := hz
  generalize CorrectedCellsBands.oddSite z = o at h3'
  cases o <;> simp only [Bool.not_false, Bool.not_true, if_true, if_false, Bool.false_eq_true] at h3' <;>
    (try split_ifs at h3') <;> simp only [cross, texV2, Prod.fst_add, Prod.snd_add] at h3' ⊢ <;>
    nlinarith

/-! ### The separations at the base ancestors -/

open FLatticePaper.Tiles.LDisjointArith
open FLatticePaper.Tiles.ConnectedAltL (eStemPos eHeadPos)
open FLatticePaper.Tiles.TileHalfTurnL (eBridgePos)
open FLatticePaper.Tiles.LCorrecProps (cellData domOdo)

theorem w1Odd_twos (j : ℕ) : W1Odd (twos j) = false := by simp [W1Odd, BaseTileProps.phase_two]

theorem w1Odd_threes (j : ℕ) : W1Odd (threes j) = false := by
  simp [W1Odd, phase, List.count_replicate]

theorem parts_twos (j : ℕ) : (parentsAt (twos j)).odd.num = j ∧ (parentsAt (twos j)).odd.den = j + 1 ∧
    (parentsAt (twos j)).even.num = 1 ∧ (parentsAt (twos j)).even.den = 1 := by
  simp [BaseTileProps.parents_two]

theorem parts_threes (j : ℕ) : (parentsAt (threes (j + 1))).odd.num = 0 ∧ (parentsAt (threes (j + 1))).odd.den = 1 ∧
    (parentsAt (threes (j + 1))).even.num = 1 ∧ (parentsAt (threes (j + 1))).even.den = 2 * j + 3 := by
  simp [BaseTileProps.parents_three]; ring

/-- The side `b` of the odd parent of `w` is that of the current odd fraction of `u`. -/
theorem side_eq {w u : Word} {s : Digit} (F : Frame w u s) (U : Word) (hU : SiteInduction.curO U = (parentsAt w).odd) :
    texV2 (SiteInduction.curO U) = bO u := by
  rw [hU, F.curO]
  ext <;> simp only [texV2, SiteInduction.curO, Parents.current, Parents.combine, one_mul, nO, dO]

set_option hygiene false in
/-- The frame data of a base ancestor `twos j` in the context. -/
macro "twos_data" : tactic => `(tactic| (
  obtain ⟨e1, e2, e3, e4⟩ := parts_twos j
  have hW := w1Odd_twos j
  have hpw := F.parents_w
  obtain ⟨ho, hod⟩ := F.w1Odd
  have hs2 := F.s2))

set_option hygiene false in
macro "threes_data" : tactic => `(tactic| (
  obtain ⟨e1, e2, e3, e4⟩ := parts_threes j
  have hW := w1Odd_threes (j + 1)
  have hpw := F.parents_w
  obtain ⟨ho, hod⟩ := F.w1Odd
  have hs2 := F.s2))

/-! #### Heads -/

def TwosHeadGoal (alt : Bool) (w : Word) (j : ℕ) (plus : Bool) (i : ℕ) : Prop :=
  cross (texV1Odd (parentsAt w).odd) (bO (twos j)) + (parentsAt w).odd.den + (parentsAt w).odd.num <
      0 + cross (offL alt w plus + eHeadPos w.dropLast plus i - offP alt w plus) (bO (twos j)) ∨
    4 * (j : ℤ) ^ 2 + 18 * j + 14 + cross (offL alt w plus + eHeadPos w.dropLast plus i - offP alt w plus) (bO (twos j)) < 0

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem twos_head_one (alt : Bool) (j : ℕ) {w : Word} (F : Frame w (twos j) Digit.one) (plus : Bool) (i : ℕ) :
    TwosHeadGoal alt w j plus i := by
  twos_data; unfold TwosHeadGoal; close_cases

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem twos_head_two (alt : Bool) (j : ℕ) {w : Word} (F : Frame w (twos j) Digit.two) (plus : Bool) (i : ℕ) :
    TwosHeadGoal alt w j plus i := by
  twos_data; unfold TwosHeadGoal; close_cases

/-- **The heads at `2^j s`.** -/
theorem twos_head (alt : Bool) (j : ℕ) {w : Word} {s : Digit} (F : Frame w (twos j) s) (plus : Bool) (i : ℕ)
    (U : Word) (hU : SiteInduction.curO U = (parentsAt w).odd) (x : Site)
    (h1 : x - (offL alt w plus + eHeadPos w.dropLast plus i) ∈ altOddT (twos j)) (h2 : x - offP alt w plus ∈ oddTile U) :
    False := by
  have hb := side_eq F U hU
  obtain ⟨e1, e2, e3, e4⟩ := parts_twos j
  have h3n : (SiteInduction.curO U).den ≤ 3 * (SiteInduction.curO U).num := by
    rw [hU, F.curO]; simp only [SiteInduction.curO, Parents.current, Parents.combine, e1, e2, e3, e4]; omega
  refine sep_s (bO (twos j)) _ _ _ _ (head_s_twos j)
    (fun z hz => ⟨by have h := std_s0 U h3n z hz; rwa [hb] at h, by have h := (std_s U z hz).2; rwa [hb] at h⟩)
    x _ _ h1 h2 ?_
  rw [hU]
  rcases F.letter with rfl | rfl
  · exact twos_head_one alt j F plus i
  · exact twos_head_two alt j F plus i

def ThreesHeadGoal (alt : Bool) (w : Word) (j : ℕ) (plus : Bool) (i : ℕ) : Prop :=
  cross (texV1Odd (parentsAt w).odd) (bO (threes (j + 1))) + (parentsAt w).odd.den + (parentsAt w).odd.num <
      1 - 2 * ((j + 1 : ℕ) : ℤ) +
        cross (offL alt w plus + eHeadPos w.dropLast plus i - offP alt w plus) (bO (threes (j + 1))) ∨
    8 * ((j + 1 : ℕ) : ℤ) ^ 2 + 26 * ((j + 1 : ℕ) : ℤ) + 13 +
        cross (offL alt w plus + eHeadPos w.dropLast plus i - offP alt w plus) (bO (threes (j + 1))) <
      -(parentsAt w).odd.den

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem threes_head_one (alt : Bool) (j : ℕ) {w : Word} (F : Frame w (threes (j + 1)) Digit.one) (plus : Bool) (i : ℕ) :
    ThreesHeadGoal alt w j plus i := by
  threes_data; unfold ThreesHeadGoal; close_cases

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem threes_head_two (alt : Bool) (j : ℕ) {w : Word} (F : Frame w (threes (j + 1)) Digit.two) (plus : Bool) (i : ℕ) :
    ThreesHeadGoal alt w j plus i := by
  threes_data; unfold ThreesHeadGoal; close_cases

/-- **The heads at `3^(j+1) s`.** -/
theorem threes_head (alt : Bool) (j : ℕ) {w : Word} {s : Digit} (F : Frame w (threes (j + 1)) s) (plus : Bool) (i : ℕ)
    (U : Word) (hU : SiteInduction.curO U = (parentsAt w).odd) (x : Site)
    (h1 : x - (offL alt w plus + eHeadPos w.dropLast plus i) ∈ altOddT (threes (j + 1)))
    (h2 : x - offP alt w plus ∈ oddTile U) : False := by
  have hb := side_eq F U hU
  refine sep_s (bO (threes (j + 1))) _ _ _ _ (head_s_threes (j + 1) (by omega))
    (fun z hz => by have h := std_s U z hz; rw [hb] at h; exact h) x _ _ h1 h2 ?_
  rw [hU]
  rcases F.letter with rfl | rfl
  · exact threes_head_one alt j F plus i
  · exact threes_head_two alt j F plus i

/-! #### Stems and bridges (the goals of `LDisjointArith` at the base ancestors) -/

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem twos_stem_one (alt : Bool) (j : ℕ) {w : Word} (F : Frame w (twos j) Digit.one) (plus : Bool) (m : ℕ) :
    StemGoal alt w plus m := by
  twos_data; unfold StemGoal; close_cases

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem twos_stem_two (alt : Bool) (j : ℕ) {w : Word} (F : Frame w (twos j) Digit.two) (plus : Bool) (m : ℕ) :
    StemGoal alt w plus m := by
  twos_data; unfold StemGoal; close_cases

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem threes_stem_one (alt : Bool) (j : ℕ) {w : Word} (F : Frame w (threes (j + 1)) Digit.one) (plus : Bool) (m : ℕ) :
    StemGoal alt w plus m := by
  threes_data; unfold StemGoal; close_cases

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem threes_stem_two (alt : Bool) (j : ℕ) {w : Word} (F : Frame w (threes (j + 1)) Digit.two) (plus : Bool) (m : ℕ) :
    StemGoal alt w plus m := by
  threes_data; unfold StemGoal; close_cases

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem twos_bridge_one (alt : Bool) (j : ℕ) {w : Word} (F : Frame w (twos j) Digit.one) (plus : Bool) :
    BridgeGoal alt w (twos j) Digit.one plus := by
  twos_data; unfold BridgeGoal; close_cases

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem threes_bridge_one (alt : Bool) (j : ℕ) {w : Word} (F : Frame w (threes (j + 1)) Digit.one) (plus : Bool) :
    BridgeGoal alt w (threes (j + 1)) Digit.one plus := by
  threes_data; unfold BridgeGoal; close_cases

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem threes_bridge_two (alt : Bool) (j : ℕ) {w : Word} (F : Frame w (threes (j + 1)) Digit.two) (plus : Bool) :
    BridgeGoal alt w (threes (j + 1)) Digit.two plus := by
  threes_data; unfold BridgeGoal; close_cases

/-! #### The small pieces at the double prefix `2^(j+1)` -/

/-- `λ` on `T_{1/1}` and on `T^d_{1/1}`: `|[(2 j + 4, 2 j + 2), z]| ≤ 4 j + 6`. -/
theorem small_lam (j : ℕ) (T : Finset Site) (hT : T = oneTile ∨ T = enlOdo.dom) : ∀ z ∈ T,
    -(4 * (j : ℤ) + 6) ≤ cross ((2 * (j : ℤ) + 4, 2 * (j : ℤ) + 2) : Site) z ∧
      cross ((2 * (j : ℤ) + 4, 2 * (j : ℤ) + 2) : Site) z ≤ 4 * (j : ℤ) + 6 := by
  have hj : (0 : ℤ) ≤ j := Int.natCast_nonneg j
  intro z hz
  rcases hT with rfl | rfl
  · simp only [oneTile, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp only [cross] <;> constructor <;> linarith
  · simp only [enlOdo, tileShape, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
      or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [cross] <;> constructor <;> linarith

def SmallGoal (alt : Bool) (w : Word) (j : ℕ) (plus : Bool) (c : Site) : Prop :=
  1 * cross (texV1Odd (parentsAt w).odd) (texV2 (parentsAt w).odd) <
      -(4 * (j : ℤ) + 6) + 1 * cross (texV1Odd (parentsAt w).odd)
        (offL alt w plus + (eBridgePos w.dropLast plus + c) - offP alt w plus) ∨
    4 * (j : ℤ) + 6 + 1 * cross (texV1Odd (parentsAt w).odd)
        (offL alt w plus + (eBridgePos w.dropLast plus + c) - offP alt w plus) <
      1 * -(2 * (parentsAt w).odd.den + 2 * (parentsAt w).odd.num)

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem small_goal (alt : Bool) (j : ℕ) {w : Word} (F : Frame w (twos j) Digit.two) (plus : Bool) (c : Site)
    (hc : c = 0 ∨ c = ((1 : ℤ), (1 : ℤ))) : SmallGoal alt w j plus c := by
  twos_data; unfold SmallGoal
  rcases hc with rfl | rfl <;> close_cases

/-- **A small explicit piece at the double prefix `2^(j+1)`**: the bridge `T_{1/1}` at the bridge offset, the enlarged
tile `T^d_{1/1}` one step further. -/
theorem double_small (alt : Bool) (j : ℕ) {w : Word} (F : Frame w (twos j) Digit.two) (plus : Bool) (U : Word)
    (hU : SiteInduction.curO U = (parentsAt w).odd) (x c : Site) (T : Finset Site) (hT : T = oneTile ∨ T = enlOdo.dom)
    (hc : c = 0 ∨ c = ((1 : ℤ), (1 : ℤ))) (h1 : x - (offL alt w plus + (eBridgePos w.dropLast plus + c)) ∈ T)
    (h2 : x - offP alt w plus ∈ oddTile U) : False := by
  obtain ⟨e1, e2, e3, e4⟩ := parts_twos j
  have hA : texV1Odd (SiteInduction.curO U) = ((2 * (j : ℤ) + 4, 2 * (j : ℤ) + 2) : Site) := by
    rw [hU, F.curO]
    ext <;> simp only [texV1Odd, SiteInduction.curO, Parents.current, Parents.combine, e1, e2, e3, e4] <;> ring
  refine sep_lam (texV1Odd (SiteInduction.curO U)) 1 (-(4 * (j : ℤ) + 6)) (4 * (j : ℤ) + 6)
    (-(2 * (SiteInduction.curO U).den + 2 * (SiteInduction.curO U).num))
    (cross (texV1Odd (SiteInduction.curO U)) (texV2 (SiteInduction.curO U))) one_pos
    (fun z hz => by rw [hA]; simpa only [one_mul] using small_lam j T hT z hz) (std_lam U) x _ _ h1 h2 ?_
  rw [hU]
  exact small_goal alt j F plus c hc

/-! #### The dispatch -/

/-- The registers of `u s` at a base word `u`. -/
theorem regs_twos_one (j : ℕ) : SurgicalWeak.regsAt (twos j ++ [Digit.one]) = (some (twos j), some (twos j)) := by
  rw [WeakStepPaper.regsAt_snoc]; rfl

theorem regs_twos_two (j : ℕ) : SurgicalWeak.regsAt (twos j ++ [Digit.two]) = (some (twos j), none) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [WeakStepPaper.regsAt_snoc, show twos (j + 1) = twos j ++ [Digit.two] from List.replicate_succ', ih]; rfl

/-- The pieces of the even L-correction at a base ancestor `2^j`. -/
theorem core_twos (alt : Bool) (j : ℕ) {w : Word} {s : Digit} (F : Frame w (twos j) s) (plus : Bool) (U : Word)
    (hU : SiteInduction.curO U = (parentsAt w).odd) (x : Site) (r : Piece)
    (hr : r ∈ evenLPieces cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u))
      (fun u => domOdo (altOddT u)) (fun u => domOdo (LCorrecProps.altEvenT u)) w.dropLast plus alt)
    (hxr : x - (offL alt w plus + r.off) ∈ r.odo.dom) (h2 : x - offP alt w plus ∈ oddTile U) : False := by
  rcases F.letter with rfl | rfl
  · have hreg : (!(stripTrailing Digit.three w.dropLast).isEmpty &&
        (stripTrailing Digit.three w.dropLast).all (fun d => decide (d = Digit.two))) = false := by
      rw [F.pre]; simp
    rw [TileHalfTurnL.eLP_eq _ _ _ _ _ _ plus alt hreg, F.pre, regs_twos_one] at hr
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hr
    rcases hr with (⟨m, -, rfl⟩ | rfl) | ⟨i, -, rfl⟩
    · simp only [stdPiece, SurgicalWeak.regOdo, domOdo] at hxr
      exact stem_sep_of alt F plus m U hU x (twos_stem_one alt j F plus m) hxr h2
    · simp only [stdPiece, SurgicalWeak.regOdo, domOdo] at hxr
      exact bridge_sep_of alt plus U (twos j) hU rfl (twos_bridge_one alt j F plus) x hxr h2
    · simp only [stdPiece, SurgicalWeak.regOdo, domOdo] at hxr
      exact twos_head alt j F plus i U hU x hxr h2
  · have hd : (!(stripTrailing Digit.three w.dropLast).isEmpty &&
        (stripTrailing Digit.three w.dropLast).all (fun d => decide (d = Digit.two))) = true := by
      rw [F.pre]; simp
    have hod := F.w1Odd.2
    simp only [reduceCtorEq, if_false, w1Odd_twos] at hod
    have hr2 : SurgicalWeak.regsAt (stripTrailing Digit.three w.dropLast) = (some (twos j), none) := by
      rw [F.pre, regs_twos_two]
    simp only [evenLPieces, hd, hod, hr2, Bool.true_and, Bool.not_false, List.mem_append, List.mem_map,
      List.mem_range, List.mem_singleton, if_true] at hr
    rcases hr with ((⟨m, -, rfl⟩ | hb) | rfl) | ⟨i, -, rfl⟩
    · simp only [stdPiece, SurgicalWeak.regOdo, domOdo] at hxr
      exact stem_sep_of alt F plus m U hU x (twos_stem_two alt j F plus m) (by simpa only [eStemPos, hod] using hxr) h2
    · cases plus
      · simp at hb
      · simp only [Bool.not_true, Bool.false_eq_true, if_false, List.mem_singleton] at hb
        subst hb
        simp only [stdPiece, SurgicalWeak.regOdo, cellData, domOdo] at hxr
        exact double_small alt j F true U hU x 0 oneTile (Or.inl rfl) (Or.inl rfl)
          (by simpa only [add_zero, eBridgePos, hod] using hxr) h2
    · simp only [stdPiece] at hxr
      exact double_small alt j F plus U hU x (1, 1) enlOdo.dom (Or.inr rfl) (Or.inr rfl)
        (by simpa only [eBridgePos, hod] using hxr) h2
    · simp only [SurgicalWeak.regOdo, domOdo] at hxr
      exact twos_head alt j F plus i U hU x (by simpa only [eHeadPos, hod] using hxr) h2

/-- The pieces of the even L-correction at a base ancestor `3^(j+1)`. -/
theorem core_threes (alt : Bool) (j : ℕ) {w : Word} {s : Digit} (F : Frame w (threes (j + 1)) s) (plus : Bool)
    (U : Word) (hU : SiteInduction.curO U = (parentsAt w).odd) (x : Site) (r : Piece)
    (hr : r ∈ evenLPieces cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u))
      (fun u => domOdo (altOddT u)) (fun u => domOdo (LCorrecProps.altEvenT u)) w.dropLast plus alt)
    (hxr : x - (offL alt w plus + r.off) ∈ r.odo.dom) (h2 : x - offP alt w plus ∈ oddTile U) : False := by
  have hnb : ¬ IsBase (stripTrailing Digit.three w.dropLast) := by
    rw [F.pre]
    rintro (h | h | h)
    · simp at h
    · rcases F.letter with rfl | rfl <;>
        exact absurd (h _ (List.mem_append_right _ (List.mem_singleton_self _))) (by decide)
    · exact absurd (h Digit.three (List.mem_append_left _ (List.mem_replicate.2 ⟨by omega, rfl⟩))) (by decide)
  have hreg := LTriangle.not_all _ hnb Digit.two (Or.inr rfl)
  have hr1 : (SurgicalWeak.regsAt (stripTrailing Digit.three w.dropLast)).1 = some (threes (j + 1)) := by
    rw [F.pre, WeakStepPaper.regsAt_snoc]; rcases F.letter with rfl | rfl <;> rfl
  obtain ⟨V, hV⟩ := (JointRot.regs_some _ hnb).2
  have hcurV : SiteInduction.curE V = ((parentsAt (threes (j + 1))).step s).even := by
    have h := (WeakStepAssembly.regsAt_parents _).2 V hV
    rw [F.parents_pre] at h
    exact h.symm
  rw [TileHalfTurnL.eLP_eq _ _ _ _ _ _ plus alt hreg] at hr
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hr
  rcases hr with (⟨m, -, rfl⟩ | rfl) | ⟨i, -, rfl⟩
  · simp only [stdPiece, hr1, SurgicalWeak.regOdo, domOdo] at hxr
    refine stem_sep_of alt F plus m U hU x ?_ hxr h2
    rcases F.letter with rfl | rfl
    · exact threes_stem_one alt j F plus m
    · exact threes_stem_two alt j F plus m
  · simp only [stdPiece, hV, SurgicalWeak.regOdo, domOdo] at hxr
    refine bridge_sep_of alt plus U V hU hcurV ?_ x hxr h2
    rcases F.letter with rfl | rfl
    · exact threes_bridge_one alt j F plus
    · exact threes_bridge_two alt j F plus
  · simp only [stdPiece, hr1, SurgicalWeak.regOdo, domOdo] at hxr
    exact threes_head alt j F plus i U hU x hxr h2

/-- **The base ancestors**: a piece of the even L-correction at a base ancestor misses the opposite copy. -/
theorem core_base {w u : Word} {s : Digit} (F : Frame w u s) (hub : IsBase u) (alt plus : Bool) (U : Word)
    (hU : SiteInduction.curO U = (parentsAt w).odd) (x : Site) (r : Piece)
    (hr : r ∈ evenLPieces cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u))
      (fun u => domOdo (altOddT u)) (fun u => domOdo (LCorrecProps.altEvenT u)) w.dropLast plus alt)
    (hxr : x - (offL alt w plus + r.off) ∈ r.odo.dom) (h2 : x - offP alt w plus ∈ oddTile U) : False := by
  rcases SiteBase.isBase_cases hub with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rcases j with _ | j
    · exact core_twos alt 0 F plus U hU x r hr hxr h2
    · exact core_threes alt j F plus U hU x r hr hxr h2
  · exact core_twos alt j F plus U hU x r hr hxr h2

end FLatticePaper.Tiles.LDisjointBase
