import FLatticePaper.Tiles.LDisjointBase
import FLatticePaper.Tiles.CorrectedChildColumns
import FLatticePaper.Tiles.CorrectedPlacementFrames

/-! # The feet and the first heads of the two even L-corrections at a base head register

At `v = w₀ s 3^k` with `w₀ ∈ {(), 2^j, 3^j}` a base word, in the corrected decompositions after a `3` (`tOP` for
`long = false`, `aEP` for `long = true`): the feet (stems, bridge, enlarged tile) of the two L-corrections do not meet
(`s1`), and the feet of one do not meet the first head of the other (`s2`, `s3`). Every pair is separated by
`λ = [v_{p,1}, z]`, `p = n/d` the current odd fraction of `w₀`, from the exact `λ`-ranges of the explicit base tiles; each
margin is a polynomial in `j` and `k` with nonnegative coefficients. At the double prefix `2^(j+1)` the short correction
without trailing `3`s is excluded from `s2`, `s3` (there a stem meets the first head of the other correction at one
point), and at `v = 1` (short) the bridge and the first head are compared on the explicit tiles. -/

namespace FLatticePaper.Tiles.LPairBase

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard JointFamily
open FLatticePaper.Tiles.CorrectedCellsBands (cross Band)
open FLatticePaper.Tiles.LCorrecProps (altOddT cellData domOdo)
open FLatticePaper.Tiles.LBaseHeads (twos mem_head mem_bridge_zero)
open FLatticePaper.Tiles.LDisjointBase (threes head_shape_threes)

/-! ### Exact `λ`-ranges of the explicit base tiles -/

theorem lam_odd_twos (j : ℕ) (z : Site) (hz : z ∈ oddTile (twos j)) :
    -(4 * (j : ℤ) + 4) ≤ cross ((2 * (j : ℤ) + 4, 2 * (j : ℤ) + 2) : Site) z ∧
      cross ((2 * (j : ℤ) + 4, 2 * (j : ℤ) + 2) : Site) z ≤ 4 * (j : ℤ) ^ 2 + 16 * j + 12 := by
  rw [SiteBase.oddTile_rep_two, nstairN, mem_shift, mem_nstairF (d := 2 * (j : ℤ) + 3) (by omega)] at hz
  have hj : (0 : ℤ) ≤ j := Int.natCast_nonneg j
  obtain ⟨a, b⟩ := z
  simp only [cross, Prod.fst_sub, Prod.snd_sub, sub_zero, sub_neg_eq_add] at hz ⊢
  rcases hz with h | h | h <;> constructor <;> nlinarith

theorem lam_even_twos (j : ℕ) (z : Site) (hz : z ∈ evenTile (twos (j + 1))) :
    -(4 * ((j + 1 : ℕ) : ℤ) + 4) ≤ cross ((2 * ((j + 1 : ℕ) : ℤ) + 4, 2 * ((j + 1 : ℕ) : ℤ) + 2) : Site) z ∧
      cross ((2 * ((j + 1 : ℕ) : ℤ) + 4, 2 * ((j + 1 : ℕ) : ℤ) + 2) : Site) z ≤
        8 * ((j + 1 : ℕ) : ℤ) ^ 2 + 28 * ((j + 1 : ℕ) : ℤ) + 16 := by
  rw [SiteBase.evenTile_rep_two (j + 1) (by omega), nladderN, mem_shift,
    mem_nladderF (d := 2 * ((j + 1 : ℕ) : ℤ) + 2) (by push_cast; omega)] at hz
  have hj : (0 : ℤ) ≤ j := Int.natCast_nonneg j
  obtain ⟨a, b⟩ := z
  push_cast at hz ⊢
  simp only [cross, Prod.fst_sub, Prod.snd_sub, sub_zero, sub_neg_eq_add] at hz ⊢
  obtain ⟨h, -⟩ := hz
  rcases h with h | h | h | h <;> constructor <;> nlinarith

theorem lam_even_nil (z : Site) (hz : z ∈ evenTile (twos 0)) :
    -6 ≤ cross (((4 : ℤ), (2 : ℤ)) : Site) z ∧ cross (((4 : ℤ), (2 : ℤ)) : Site) z ≤ 18 := by
  rw [mem_bridge_zero] at hz
  obtain ⟨a, b⟩ := z
  simp only [cross] at hz ⊢
  omega

theorem lam_alt_twos (j : ℕ) (z : Site) (hz : z ∈ altOddT (twos j)) :
    -(4 * (j : ℤ) + 8) ≤ cross ((2 * (j : ℤ) + 4, 2 * (j : ℤ) + 2) : Site) z ∧
      cross ((2 * (j : ℤ) + 4, 2 * (j : ℤ) + 2) : Site) z ≤ 8 * (j : ℤ) ^ 2 + 28 * j + 22 := by
  rw [mem_head] at hz
  obtain ⟨-, h⟩ := hz
  have hj : (0 : ℤ) ≤ j := Int.natCast_nonneg j
  obtain ⟨a, b⟩ := z
  simp only [cross] at h ⊢
  rcases h with h | h | h | h | h | h <;> constructor <;> nlinarith

set_option maxHeartbeats 400000 in
theorem lam_odd_threes (j : ℕ) (z : Site) (hz : z ∈ oddTile (threes (j + 1))) :
    -(4 * ((j + 1 : ℕ) : ℤ) + 4) ≤ cross ((4 * ((j + 1 : ℕ) : ℤ) + 4, (2 : ℤ)) : Site) z ∧
      cross ((4 * ((j + 1 : ℕ) : ℤ) + 4, (2 : ℤ)) : Site) z ≤
        8 * ((j + 1 : ℕ) : ℤ) ^ 2 + 24 * ((j + 1 : ℕ) : ℤ) + 12 := by
  rw [SiteBase.oddTile_rep_three (j + 1) (by omega),
    mem_ladderF (d := 2 * ((j + 1 : ℕ) : ℤ) + 2) (by push_cast; omega)] at hz
  have hj : (0 : ℤ) ≤ j := Int.natCast_nonneg j
  obtain ⟨a, b⟩ := z
  push_cast at hz ⊢
  simp only [cross] at hz ⊢
  obtain ⟨h, hn⟩ := hz
  have f1 : 1 ≤ b ∨ b ≤ -1 ∨ a ≤ 2 * (j : ℤ) + 3 := by omega
  have f2 : b ≤ 2 * (j : ℤ) + 5 ∨ 2 * (j : ℤ) + 7 ≤ b ∨ 3 ≤ a := by omega
  constructor
  · rcases h with h | h | h | h <;> rcases f1 with f1 | f1 | f1 <;> nlinarith
  · rcases h with h | h | h | h <;> rcases f2 with f2 | f2 | f2 <;> nlinarith

theorem lam_even_threes_one (j : ℕ) (z : Site) (hz : z ∈ evenTile (threes (j + 1))) :
    -(4 * ((j + 1 : ℕ) : ℤ) + 6) ≤ cross ((4 * ((j + 1 : ℕ) : ℤ) + 4, (2 : ℤ)) : Site) z ∧
      cross ((4 * ((j + 1 : ℕ) : ℤ) + 4, (2 : ℤ)) : Site) z ≤
        8 * ((j + 1 : ℕ) : ℤ) ^ 2 + 28 * ((j + 1 : ℕ) : ℤ) + 18 := by
  rw [SiteBase.evenTile_rep_three (j + 1), mem_stairF (d := 2 * ((j + 1 : ℕ) : ℤ) + 3) (by push_cast; omega)] at hz
  have hj : (0 : ℤ) ≤ j := Int.natCast_nonneg j
  obtain ⟨a, b⟩ := z
  push_cast at hz ⊢
  simp only [cross] at hz ⊢
  rcases hz with h | h | h <;> constructor <;> nlinarith

theorem lam_even_threes_two (j : ℕ) (z : Site) (hz : z ∈ evenTile (threes j)) :
    -(4 * ((j + 1 : ℕ) : ℤ) + 2) ≤ cross ((4 * ((j + 1 : ℕ) : ℤ) + 4, (2 : ℤ)) : Site) z ∧
      cross ((4 * ((j + 1 : ℕ) : ℤ) + 4, (2 : ℤ)) : Site) z ≤
        8 * ((j + 1 : ℕ) : ℤ) ^ 2 + 20 * ((j + 1 : ℕ) : ℤ) + 6 := by
  rw [SiteBase.evenTile_rep_three j, mem_stairF (d := 2 * (j : ℤ) + 3) (by omega)] at hz
  have hj : (0 : ℤ) ≤ j := Int.natCast_nonneg j
  obtain ⟨a, b⟩ := z
  push_cast at hz ⊢
  simp only [cross] at hz ⊢
  rcases hz with h | h | h <;> constructor <;> nlinarith

set_option maxHeartbeats 400000 in
theorem lam_alt_threes (j : ℕ) (z : Site) (hz : z ∈ altOddT (threes (j + 1))) :
    -(4 * ((j + 1 : ℕ) : ℤ) + 4) ≤ cross ((4 * ((j + 1 : ℕ) : ℤ) + 4, (2 : ℤ)) : Site) z ∧
      cross ((4 * ((j + 1 : ℕ) : ℤ) + 4, (2 : ℤ)) : Site) z ≤
        8 * ((j + 1 : ℕ) : ℤ) ^ 2 + 28 * ((j + 1 : ℕ) : ℤ) + 18 := by
  rw [head_shape_threes (j + 1) (by omega), mem_shift] at hz
  simp only [PaperAltBase.ladderAltF, PaperAltBase.boxF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Prod.ext_iff, Prod.fst_sub, Prod.snd_sub] at hz
  have hj : (0 : ℤ) ≤ j := Int.natCast_nonneg j
  obtain ⟨a, b⟩ := z
  push_cast at hz ⊢
  simp only [cross] at hz ⊢
  obtain ⟨-, h, hn⟩ := hz
  have f1 : 2 ≤ b ∨ b ≤ -1 ∨ a ≤ 2 * (j : ℤ) + 4 := by omega
  have f2 : 1 ≤ a ∨ b ≤ 2 * (j : ℤ) + 5 ∨ 2 * (j : ℤ) + 8 ≤ b := by omega
  constructor
  · rcases h with (h | h) | h | h <;> rcases f1 with f1 | f1 | f1 <;> nlinarith
  · rcases h with (h | h) | h | h <;> rcases f2 with f2 | f2 | f2 <;> nlinarith

theorem lam_one (j : ℕ) (z : Site) (hz : z ∈ oneTile) :
    -(2 * (j : ℤ) + 2) ≤ cross ((2 * (j : ℤ) + 4, 2 * (j : ℤ) + 2) : Site) z ∧
      cross ((2 * (j : ℤ) + 4, 2 * (j : ℤ) + 2) : Site) z ≤ 2 * (j : ℤ) + 4 := by
  have hj : (0 : ℤ) ≤ j := Int.natCast_nonneg j
  simp only [oneTile, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> simp only [cross] <;> constructor <;> linarith

theorem lam_enl (j : ℕ) (z : Site) (hz : z ∈ enlOdo.dom) :
    -(4 * (j : ℤ) + 6) ≤ cross ((2 * (j : ℤ) + 4, 2 * (j : ℤ) + 2) : Site) z ∧
      cross ((2 * (j : ℤ) + 4, 2 * (j : ℤ) + 2) : Site) z ≤ 4 * (j : ℤ) + 6 :=
  LDisjointBase.small_lam j _ (Or.inr rfl) z hz

/-! ### Separation by `λ` -/

/-- The separation condition of two pieces at offsets `oX`, `oY` with `λ`-ranges `[lX, hX]`, `[lY, hY]`. -/
def PairGoal (A oX oY : Site) (lX hX lY hY : ℤ) : Prop :=
  hY < lX + cross A (oX - oY) ∨ hX + cross A (oX - oY) < lY

theorem pair_sep {TX TY : Finset Site} (A oX oY z : Site) (lX hX lY hY : ℤ)
    (bX : ∀ y ∈ TX, lX ≤ cross A y ∧ cross A y ≤ hX) (bY : ∀ y ∈ TY, lY ≤ cross A y ∧ cross A y ≤ hY)
    (h1 : z - oX ∈ TX) (h2 : z - oY ∈ TY) (hg : PairGoal A oX oY lX hX lY hY) : False := by
  obtain ⟨a1, a2⟩ := bX _ h1
  obtain ⟨b1, b2⟩ := bY _ h2
  have e : cross A (z - oX) = cross A (z - oY) - cross A (oX - oY) := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
  rw [e] at a1 a2
  rcases hg with h | h <;> linarith

/-! ### The pieces of the feet -/

open FLatticePaper.Tiles.CorrectedHeadColumn (evenOff)
open FLatticePaper.Tiles.CorrectedChildColumns (evenFoot)
open FLatticePaper.Tiles.ConnectedAltL (eStemPos eHeadPos)
open FLatticePaper.Tiles.TileHalfTurnL (eBridgePos)
open FLatticePaper.Tiles.LDisjointArith (Frame)
open FLatticePaper.Tiles.LDisjointBase (parts_twos parts_threes w1Odd_twos w1Odd_threes regs_twos_two)

/-- The odometer of the stems of the even L-correction of `v`. -/
abbrev stemO (v : Word) : PartialOdometer :=
  SurgicalWeak.regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u))
    (SurgicalWeak.regsAt (stripTrailing Digit.three v)).1 true

/-- The odometer of the bridge of the even L-correction of `v`. -/
abbrev bridgeO (v : Word) : PartialOdometer :=
  SurgicalWeak.regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u))
    (SurgicalWeak.regsAt (stripTrailing Digit.three v)).2 false

/-- Whether the prefix of `v` is a nonempty word in `2` alone. -/
abbrev double (v : Word) : Bool :=
  !(stripTrailing Digit.three v).isEmpty && (stripTrailing Digit.three v).all (fun d => decide (d = Digit.two))

set_option linter.unusedSimpArgs false in
/-- The feet at a prefix that is not a word in `2` alone: the stems and the bridge. -/
theorem foot_reg (v : Word) (plus long : Bool) (z : Site) (hreg : double v = false)
    (h : z - evenOff v plus long ∈ evenFoot v plus) :
    (∃ m : ℕ, z - (evenOff v plus long + eStemPos v plus m) ∈ (stemO v).dom) ∨
      z - (evenOff v plus long + eBridgePos v plus) ∈ (bridgeO v).dom := by
  unfold evenFoot at h
  rw [JointGlue.mem_pieceUnion] at h
  obtain ⟨r, hr, hx⟩ := h
  rw [JointRot.mem_placed, sub_sub] at hx
  rw [List.mem_append, List.mem_map] at hr
  rcases hr with ⟨m, -, rfl⟩ | hr
  · exact Or.inl ⟨m, hx⟩
  · unfold JointRot.eMid at hr
    simp only [double] at hreg
    simp only [hreg, Bool.false_and, Bool.false_eq_true, if_false, List.append_nil, List.mem_singleton] at hr
    subst hr
    exact Or.inr hx

set_option linter.unusedSimpArgs false in
/-- The feet at a prefix `2^(j+1)`: the stems, the bridge `T_{1/1}` (sign `+` only) and the enlarged tile. -/
theorem foot_double (v : Word) (plus long : Bool) (z : Site) (hd : double v = true) (hW : W1Odd v = false)
    (h : z - evenOff v plus long ∈ evenFoot v plus) :
    (∃ m : ℕ, z - (evenOff v plus long + eStemPos v plus m) ∈ (stemO v).dom) ∨
      (plus = true ∧ z - (evenOff v plus long + eBridgePos v plus) ∈ (bridgeO v).dom) ∨
      z - (evenOff v plus long + (eBridgePos v plus + ((1 : ℤ), (1 : ℤ)))) ∈ enlOdo.dom := by
  unfold evenFoot at h
  rw [JointGlue.mem_pieceUnion] at h
  obtain ⟨r, hr, hx⟩ := h
  rw [JointRot.mem_placed, sub_sub] at hx
  rw [List.mem_append, List.mem_map] at hr
  rcases hr with ⟨m, -, rfl⟩ | hr
  · exact Or.inl ⟨m, hx⟩
  · unfold JointRot.eMid at hr
    simp only [double] at hd
    cases plus <;>
      simp only [hd, hW, Bool.true_and, Bool.and_true, Bool.and_false, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, eq_self_iff_true, if_true, if_false, List.mem_append, List.mem_singleton,
        List.not_mem_nil, false_or] at hr
    · subst hr; exact Or.inr (Or.inr hx)
    · rcases hr with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, hx⟩)
      · exact Or.inr (Or.inr hx)

/-! ### The tiles of the pieces at a base word -/

theorem regs_one (u : Word) : SurgicalWeak.regsAt (u ++ [Digit.one]) = (some u, some u) := by
  rw [WeakStepPaper.regsAt_snoc]; rfl

theorem regs_threes_two (j : ℕ) :
    SurgicalWeak.regsAt (threes (j + 1) ++ [Digit.two]) = (some (threes (j + 1)), some (threes j)) := by
  rw [WeakStepPaper.regsAt_snoc, show threes (j + 1) = threes j ++ [Digit.three] from List.replicate_succ',
    WeakStepPaper.regsAt_snoc]
  rfl

theorem stem_dom {v u : Word} {s : Digit} (pre : stripTrailing Digit.three v = u ++ [s])
    (hs : s = Digit.one ∨ s = Digit.two) : (stemO v).dom = oddTile u := by
  unfold stemO
  rw [pre, WeakStepPaper.regsAt_snoc]
  rcases hs with rfl | rfl <;> rfl

theorem bridge_dom_one {v u : Word} (pre : stripTrailing Digit.three v = u ++ [Digit.one]) :
    (bridgeO v).dom = evenTile u := by
  unfold bridgeO; rw [pre, regs_one]; rfl

theorem bridge_dom_threes {v : Word} {j : ℕ} (pre : stripTrailing Digit.three v = threes (j + 1) ++ [Digit.two]) :
    (bridgeO v).dom = evenTile (threes j) := by
  unfold bridgeO; rw [pre, regs_threes_two]; rfl

theorem bridge_dom_twos {v : Word} {j : ℕ} (pre : stripTrailing Digit.three v = twos j ++ [Digit.two]) :
    (bridgeO v).dom = oneTile := by
  unfold bridgeO; rw [pre, regs_twos_two]; rfl

/-- The frame of `v 3` from the prefix `u s` of `v`. -/
theorem frame_of {v u : Word} {s : Digit} (pre : stripTrailing Digit.three v = u ++ [s])
    (hs : s = Digit.one ∨ s = Digit.two) : Frame (v ++ [Digit.three]) u s :=
  ⟨by simp, by rw [List.dropLast_concat]; exact pre, hs⟩

/-- The placement of the L entries as the offsets of `LDisjointArith`. -/
theorem evenOff_eq (v : Word) (plus long : Bool) :
    evenOff v plus long = LDisjointArith.offL long (v ++ [Digit.three]) plus := by
  cases long <;> cases plus <;> rfl

/-! ### The margins -/

/-- The separation of a piece at `oX` of the L entry of sign `plus` from a piece at `oY` of the other L entry. -/
def Goal (alt : Bool) (v : Word) (plus : Bool) (oX oY : Site) (rX rY : ℤ × ℤ) : Prop :=
  PairGoal (texV1Odd (parentsAt (v ++ [Digit.three])).odd) (evenOff v plus alt + oX) (evenOff v (!plus) alt + oY)
    rX.1 rX.2 rY.1 rY.2

/-- The `λ`-ranges of the explicit base tiles (`t = j` for `2^j`, `t = j + 1` for `3^(j+1)`). -/
def rStem2 (t : ℤ) : ℤ × ℤ := (-(4 * t + 4), 4 * t ^ 2 + 16 * t + 12)
def rEven2 (t : ℤ) : ℤ × ℤ := (-(4 * t + 4), 8 * t ^ 2 + 28 * t + 16)
def rAlt2 (t : ℤ) : ℤ × ℤ := (-(4 * t + 8), 8 * t ^ 2 + 28 * t + 22)
def rOne (t : ℤ) : ℤ × ℤ := (-(2 * t + 2), 2 * t + 4)
def rEnl (t : ℤ) : ℤ × ℤ := (-(4 * t + 6), 4 * t + 6)
def rStem3 (t : ℤ) : ℤ × ℤ := (-(4 * t + 4), 8 * t ^ 2 + 24 * t + 12)
def rEven3 (t : ℤ) : ℤ × ℤ := (-(4 * t + 6), 8 * t ^ 2 + 28 * t + 18)
def rEven3' (t : ℤ) : ℤ × ℤ := (-(4 * t + 2), 8 * t ^ 2 + 20 * t + 6)
def rAlt3 (t : ℤ) : ℤ × ℤ := (-(4 * t + 4), 8 * t ^ 2 + 28 * t + 18)
def rNil : ℤ × ℤ := (-6, 18)

set_option hygiene false in
/-- The facts of the frame `F` of `v 3` read at `v`. -/
macro "vfacts" : tactic => `(tactic| (
  have hpw := F.parents_w
  have hwd := F.parents_wd
  have hpre := F.parents_pre
  obtain ⟨ho, hod⟩ := F.w1Odd
  have hs2 := F.s2
  simp only [List.dropLast_concat] at hpw hwd hpre hod hs2))

set_option hygiene false in
/-- Unfold the offsets into the parents of `u` (`e1`-`e4`) and the phase `hW` of `u`. -/
macro "gsimp" : tactic => `(tactic| (
  simp only [hW, if_true, if_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, reduceCtorEq, decide_true,
    decide_false] at ho hod hs2 <;>
  simp only [Goal, PairGoal, rStem2, rEven2, rAlt2, rOne, rEnl, rStem3, rEven3, rEven3', rAlt3, rNil, evenOff,
    eStemPos, eHeadPos, eBridgePos, evenLInitOff, ho, hod, hs2, if_true, if_false, Bool.false_eq_true, Bool.not_true,
    Bool.not_false, p0Off, q0Off, SurgicalDict.offsetP0, SurgicalDict.offsetQ0, altOff, SurgicalAlt.coeffOff,
    SurgicalAlt.altQ0Coeff, SurgicalDict.altShifts, evenKCoeff, vP1, vP2, vQ1, vQ2, hwd, hpre, hpw, Parents.step,
    Parents.current, Parents.combine, texV1Odd, texV1Even, texV2, cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
    Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, Prod.snd_neg, Prod.fst_zero, Prod.snd_zero, smul_eq_mul,
    e1, e2, e3, e4]))

/-- One of the two strict inequalities, by the margin. -/
macro "gside" : tactic => `(tactic| first | (left; margin) | (right; margin))

set_option hygiene false in
macro "t1data" : tactic => `(tactic| (
  have F := frame_of pre (Or.inl rfl)
  obtain ⟨e1, e2, e3, e4⟩ := parts_twos (j + 1)
  have hW := w1Odd_twos (j + 1)
  vfacts))

set_option hygiene false in
macro "t0data" : tactic => `(tactic| (
  have F := frame_of pre (Or.inl rfl)
  obtain ⟨e1, e2, e3, e4⟩ := parts_twos 0
  have hW := w1Odd_twos 0
  vfacts))

set_option hygiene false in
macro "ddata" : tactic => `(tactic| (
  have F := frame_of pre (Or.inr rfl)
  obtain ⟨e1, e2, e3, e4⟩ := parts_twos j
  have hW := w1Odd_twos j
  vfacts))

set_option hygiene false in
macro "r1data" : tactic => `(tactic| (
  have F := frame_of pre (Or.inl rfl)
  obtain ⟨e1, e2, e3, e4⟩ := parts_threes j
  have hW := w1Odd_threes (j + 1)
  vfacts))

set_option hygiene false in
macro "r2data" : tactic => `(tactic| (
  have F := frame_of pre (Or.inr rfl)
  obtain ⟨e1, e2, e3, e4⟩ := parts_threes j
  have hW := w1Odd_threes (j + 1)
  vfacts))

/-- The trailing count from `1 ≤ k`. -/
theorem count_succ {v : Word} (hk : 1 ≤ trailingCount Digit.three v) :
    ∃ k' : ℕ, trailingCount Digit.three v = k' + 1 := ⟨_, (Nat.sub_add_cancel hk).symm⟩

/-! #### `twos (j + 1) ++ [Digit.one]` -/

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem t1_stem_stem (j : ℕ) (v : Word) (pre : stripTrailing Digit.three v = twos (j + 1) ++ [Digit.one])
    (alt plus : Bool) (m m' : ℕ) :
    Goal alt v plus (eStemPos v plus m) (eStemPos v (!plus) m')
      (rStem2 ((j + 1 : ℕ) : ℤ)) (rStem2 ((j + 1 : ℕ) : ℤ)) := by
  t1data
  cases alt <;> cases plus <;> gsimp <;> gside

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem t1_stem_bridge (j : ℕ) (v : Word) (pre : stripTrailing Digit.three v = twos (j + 1) ++ [Digit.one])
    (alt plus : Bool) (m : ℕ) :
    Goal alt v plus (eStemPos v plus m) (eBridgePos v (!plus))
      (rStem2 ((j + 1 : ℕ) : ℤ)) (rEven2 ((j + 1 : ℕ) : ℤ)) := by
  t1data
  cases alt <;> cases plus <;> gsimp <;> gside

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem t1_bridge_bridge (j : ℕ) (v : Word) (pre : stripTrailing Digit.three v = twos (j + 1) ++ [Digit.one])
    (alt plus : Bool) :
    Goal alt v plus (eBridgePos v plus) (eBridgePos v (!plus))
      (rEven2 ((j + 1 : ℕ) : ℤ)) (rEven2 ((j + 1 : ℕ) : ℤ)) := by
  t1data
  cases alt <;> cases plus <;> gsimp <;> gside

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem t1_stem_head (j : ℕ) (v : Word) (pre : stripTrailing Digit.three v = twos (j + 1) ++ [Digit.one])
    (alt plus : Bool) (m : ℕ) :
    Goal alt v plus (eStemPos v plus m) (eHeadPos v (!plus) 0)
      (rStem2 ((j + 1 : ℕ) : ℤ)) (rAlt2 ((j + 1 : ℕ) : ℤ)) := by
  t1data
  cases alt <;> cases plus <;> gsimp <;> gside

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem t1_bridge_head (j : ℕ) (v : Word) (pre : stripTrailing Digit.three v = twos (j + 1) ++ [Digit.one])
    (alt plus : Bool) :
    Goal alt v plus (eBridgePos v plus) (eHeadPos v (!plus) 0)
      (rEven2 ((j + 1 : ℕ) : ℤ)) (rAlt2 ((j + 1 : ℕ) : ℤ)) := by
  t1data
  cases alt <;> cases plus <;> gsimp <;> gside

/-! #### `twos 0 ++ [Digit.one]` -/

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem t0_stem_stem (v : Word) (pre : stripTrailing Digit.three v = twos 0 ++ [Digit.one])
    (alt plus : Bool) (m m' : ℕ) :
    Goal alt v plus (eStemPos v plus m) (eStemPos v (!plus) m')
      (rStem2 0) (rStem2 0) := by
  t0data
  cases alt <;> cases plus <;> gsimp <;> gside

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem t0_stem_bridge (v : Word) (pre : stripTrailing Digit.three v = twos 0 ++ [Digit.one])
    (alt plus : Bool) (m : ℕ) :
    Goal alt v plus (eStemPos v plus m) (eBridgePos v (!plus))
      (rStem2 0) rNil := by
  t0data
  cases alt <;> cases plus <;> gsimp <;> gside

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem t0_bridge_bridge (v : Word) (pre : stripTrailing Digit.three v = twos 0 ++ [Digit.one])
    (alt plus : Bool) :
    Goal alt v plus (eBridgePos v plus) (eBridgePos v (!plus))
      rNil rNil := by
  t0data
  cases alt <;> cases plus <;> gsimp <;> gside

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem t0_stem_head (v : Word) (pre : stripTrailing Digit.three v = twos 0 ++ [Digit.one])
    (alt plus : Bool) (m : ℕ) :
    Goal alt v plus (eStemPos v plus m) (eHeadPos v (!plus) 0)
      (rStem2 0) (rAlt2 0) := by
  t0data
  cases alt <;> cases plus <;> gsimp <;> gside

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem t0_bridge_head (v : Word) (pre : stripTrailing Digit.three v = twos 0 ++ [Digit.one])
    (alt plus : Bool) (hk : alt = true ∨ 1 ≤ trailingCount Digit.three v) :
    Goal alt v plus (eBridgePos v plus) (eHeadPos v (!plus) 0)
      rNil (rAlt2 0) := by
  t0data
  rcases hk with rfl | hk
  · cases plus <;> gsimp <;> gside
  · obtain ⟨k', hk'⟩ := count_succ hk
    cases alt <;> cases plus <;> gsimp <;> (try simp only [hk']) <;> gside

/-! #### `threes (j + 1) ++ [Digit.one]` -/

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem r1_stem_stem (j : ℕ) (v : Word) (pre : stripTrailing Digit.three v = threes (j + 1) ++ [Digit.one])
    (alt plus : Bool) (m m' : ℕ) :
    Goal alt v plus (eStemPos v plus m) (eStemPos v (!plus) m')
      (rStem3 ((j + 1 : ℕ) : ℤ)) (rStem3 ((j + 1 : ℕ) : ℤ)) := by
  r1data
  cases alt <;> cases plus <;> gsimp <;> gside

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem r1_stem_bridge (j : ℕ) (v : Word) (pre : stripTrailing Digit.three v = threes (j + 1) ++ [Digit.one])
    (alt plus : Bool) (m : ℕ) :
    Goal alt v plus (eStemPos v plus m) (eBridgePos v (!plus))
      (rStem3 ((j + 1 : ℕ) : ℤ)) (rEven3 ((j + 1 : ℕ) : ℤ)) := by
  r1data
  cases alt <;> cases plus <;> gsimp <;> gside

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem r1_bridge_bridge (j : ℕ) (v : Word) (pre : stripTrailing Digit.three v = threes (j + 1) ++ [Digit.one])
    (alt plus : Bool) :
    Goal alt v plus (eBridgePos v plus) (eBridgePos v (!plus))
      (rEven3 ((j + 1 : ℕ) : ℤ)) (rEven3 ((j + 1 : ℕ) : ℤ)) := by
  r1data
  cases alt <;> cases plus <;> gsimp <;> gside

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem r1_stem_head (j : ℕ) (v : Word) (pre : stripTrailing Digit.three v = threes (j + 1) ++ [Digit.one])
    (alt plus : Bool) (m : ℕ) :
    Goal alt v plus (eStemPos v plus m) (eHeadPos v (!plus) 0)
      (rStem3 ((j + 1 : ℕ) : ℤ)) (rAlt3 ((j + 1 : ℕ) : ℤ)) := by
  r1data
  cases alt <;> cases plus <;> gsimp <;> gside

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem r1_bridge_head (j : ℕ) (v : Word) (pre : stripTrailing Digit.three v = threes (j + 1) ++ [Digit.one])
    (alt plus : Bool) :
    Goal alt v plus (eBridgePos v plus) (eHeadPos v (!plus) 0)
      (rEven3 ((j + 1 : ℕ) : ℤ)) (rAlt3 ((j + 1 : ℕ) : ℤ)) := by
  r1data
  cases alt <;> cases plus <;> gsimp <;> gside

/-! #### `threes (j + 1) ++ [Digit.two]` -/

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem r2_stem_stem (j : ℕ) (v : Word) (pre : stripTrailing Digit.three v = threes (j + 1) ++ [Digit.two])
    (alt plus : Bool) (m m' : ℕ) :
    Goal alt v plus (eStemPos v plus m) (eStemPos v (!plus) m')
      (rStem3 ((j + 1 : ℕ) : ℤ)) (rStem3 ((j + 1 : ℕ) : ℤ)) := by
  r2data
  cases alt <;> cases plus <;> gsimp <;> gside

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem r2_stem_bridge (j : ℕ) (v : Word) (pre : stripTrailing Digit.three v = threes (j + 1) ++ [Digit.two])
    (alt plus : Bool) (m : ℕ) :
    Goal alt v plus (eStemPos v plus m) (eBridgePos v (!plus))
      (rStem3 ((j + 1 : ℕ) : ℤ)) (rEven3' ((j + 1 : ℕ) : ℤ)) := by
  r2data
  cases alt <;> cases plus <;> gsimp <;> gside

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem r2_bridge_bridge (j : ℕ) (v : Word) (pre : stripTrailing Digit.three v = threes (j + 1) ++ [Digit.two])
    (alt plus : Bool) :
    Goal alt v plus (eBridgePos v plus) (eBridgePos v (!plus))
      (rEven3' ((j + 1 : ℕ) : ℤ)) (rEven3' ((j + 1 : ℕ) : ℤ)) := by
  r2data
  cases alt <;> cases plus <;> gsimp <;> gside

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem r2_stem_head (j : ℕ) (v : Word) (pre : stripTrailing Digit.three v = threes (j + 1) ++ [Digit.two])
    (alt plus : Bool) (m : ℕ) :
    Goal alt v plus (eStemPos v plus m) (eHeadPos v (!plus) 0)
      (rStem3 ((j + 1 : ℕ) : ℤ)) (rAlt3 ((j + 1 : ℕ) : ℤ)) := by
  r2data
  cases alt <;> cases plus <;> gsimp <;> gside

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem r2_bridge_head (j : ℕ) (v : Word) (pre : stripTrailing Digit.three v = threes (j + 1) ++ [Digit.two])
    (alt plus : Bool) :
    Goal alt v plus (eBridgePos v plus) (eHeadPos v (!plus) 0)
      (rEven3' ((j + 1 : ℕ) : ℤ)) (rAlt3 ((j + 1 : ℕ) : ℤ)) := by
  r2data
  cases alt <;> cases plus <;> gsimp <;> gside

/-! #### `twos j ++ [Digit.two]` -/

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem d_stem_stem (j : ℕ) (v : Word) (pre : stripTrailing Digit.three v = twos j ++ [Digit.two])
    (alt plus : Bool) (m m' : ℕ) :
    Goal alt v plus (eStemPos v plus m) (eStemPos v (!plus) m')
      (rStem2 (j : ℤ)) (rStem2 (j : ℤ)) := by
  ddata
  cases alt <;> cases plus <;> gsimp <;> gside

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem d_stem_enl (j : ℕ) (v : Word) (pre : stripTrailing Digit.three v = twos j ++ [Digit.two])
    (alt plus : Bool) (m : ℕ) :
    Goal alt v plus (eStemPos v plus m) (eBridgePos v (!plus) + ((1 : ℤ), (1 : ℤ)))
      (rStem2 (j : ℤ)) (rEnl (j : ℤ)) := by
  ddata
  cases alt <;> cases plus <;> gsimp <;> gside

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem d_enl_enl (j : ℕ) (v : Word) (pre : stripTrailing Digit.three v = twos j ++ [Digit.two])
    (alt plus : Bool) :
    Goal alt v plus (eBridgePos v plus + ((1 : ℤ), (1 : ℤ))) (eBridgePos v (!plus) + ((1 : ℤ), (1 : ℤ)))
      (rEnl (j : ℤ)) (rEnl (j : ℤ)) := by
  ddata
  cases alt <;> cases plus <;> gsimp <;> gside

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem d_one_stem (j : ℕ) (v : Word) (pre : stripTrailing Digit.three v = twos j ++ [Digit.two])
    (alt : Bool) (m' : ℕ) :
    Goal alt v true (eBridgePos v true) (eStemPos v (!true) m')
      (rOne (j : ℤ)) (rStem2 (j : ℤ)) := by
  ddata
  cases alt <;> gsimp <;> gside

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem d_one_enl (j : ℕ) (v : Word) (pre : stripTrailing Digit.three v = twos j ++ [Digit.two])
    (alt : Bool) :
    Goal alt v true (eBridgePos v true) (eBridgePos v (!true) + ((1 : ℤ), (1 : ℤ)))
      (rOne (j : ℤ)) (rEnl (j : ℤ)) := by
  ddata
  cases alt <;> gsimp <;> gside

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem d_stem_head (j : ℕ) (v : Word) (pre : stripTrailing Digit.three v = twos j ++ [Digit.two])
    (alt plus : Bool) (m : ℕ) (hk : alt = true ∨ 1 ≤ trailingCount Digit.three v) :
    Goal alt v plus (eStemPos v plus m) (eHeadPos v (!plus) 0)
      (rStem2 (j : ℤ)) (rAlt2 (j : ℤ)) := by
  ddata
  rcases hk with rfl | hk
  · cases plus <;> gsimp <;> gside
  · obtain ⟨k', hk'⟩ := count_succ hk
    cases alt <;> cases plus <;> gsimp <;> (try simp only [hk']) <;> gside

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem d_enl_head (j : ℕ) (v : Word) (pre : stripTrailing Digit.three v = twos j ++ [Digit.two])
    (alt plus : Bool) :
    Goal alt v plus (eBridgePos v plus + ((1 : ℤ), (1 : ℤ))) (eHeadPos v (!plus) 0)
      (rEnl (j : ℤ)) (rAlt2 (j : ℤ)) := by
  ddata
  cases alt <;> cases plus <;> gsimp <;> gside

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem d_one_head (j : ℕ) (v : Word) (pre : stripTrailing Digit.three v = twos j ++ [Digit.two])
    (alt : Bool) :
    Goal alt v true (eBridgePos v true) (eHeadPos v (!true) 0)
      (rOne (j : ℤ)) (rAlt2 (j : ℤ)) := by
  ddata
  cases alt <;> gsimp <;> gside


/-! #### The short correction at `v = 1` -/

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
/-- At `v = 1` (short) the bridge of each sign and the first head of the other are separated by the second coordinate. -/
theorem v1_goal (plus : Bool) :
    PairGoal ((1 : ℤ), (0 : ℤ)) (evenOff [Digit.one] plus false + eBridgePos [Digit.one] plus)
      (evenOff [Digit.one] (!plus) false + eHeadPos [Digit.one] (!plus) 0) 0 4 0 5 := by
  have pre : stripTrailing Digit.three [Digit.one] = twos 0 ++ [Digit.one] := rfl
  have hk : trailingCount Digit.three [Digit.one] = 0 := rfl
  t0data
  cases plus <;> gsimp <;> (try simp only [hk]) <;> first | (left; norm_num; done) | (right; norm_num)

theorem lam2_even_nil (y : Site) (hy : y ∈ evenTile (twos 0)) :
    0 ≤ cross (((1 : ℤ), (0 : ℤ)) : Site) y ∧ cross (((1 : ℤ), (0 : ℤ)) : Site) y ≤ 4 := by
  rw [mem_bridge_zero] at hy
  obtain ⟨a, b⟩ := y
  simp only [cross] at hy ⊢
  omega

set_option linter.unusedSimpArgs false in
theorem lam2_alt_nil (y : Site) (hy : y ∈ altOddT (twos 0)) :
    0 ≤ cross (((1 : ℤ), (0 : ℤ)) : Site) y ∧ cross (((1 : ℤ), (0 : ℤ)) : Site) y ≤ 5 := by
  rw [mem_head] at hy
  obtain ⟨-, h⟩ := hy
  obtain ⟨a, b⟩ := y
  simp only [AltRotBase.nearP, cross, Nat.cast_zero, mul_zero, zero_add] at h ⊢
  omega

/-! ### The separations from the margins -/

/-- The feet of the two signs do not meet, at a prefix that is not a word in `2` alone. -/
theorem s1_reg (v : Word) (long : Bool) (hreg : double v = false) (A : Site) (rS rB : ℤ × ℤ)
    (hA : texV1Odd (parentsAt (v ++ [Digit.three])).odd = A)
    (bS : ∀ y ∈ (stemO v).dom, rS.1 ≤ cross A y ∧ cross A y ≤ rS.2)
    (bB : ∀ y ∈ (bridgeO v).dom, rB.1 ≤ cross A y ∧ cross A y ≤ rB.2)
    (gSS : ∀ plus m m', Goal long v plus (eStemPos v plus m) (eStemPos v (!plus) m') rS rS)
    (gSB : ∀ plus m, Goal long v plus (eStemPos v plus m) (eBridgePos v (!plus)) rS rB)
    (gBB : ∀ plus, Goal long v plus (eBridgePos v plus) (eBridgePos v (!plus)) rB rB)
    (z : Site) (h1 : z - evenOff v true long ∈ evenFoot v true) (h2 : z - evenOff v false long ∈ evenFoot v false) :
    False := by
  simp only [Goal, hA] at gSS gSB gBB
  rcases foot_reg v true long z hreg h1 with ⟨m, hm⟩ | hb <;>
    rcases foot_reg v false long z hreg h2 with ⟨m', hm'⟩ | hb'
  · exact pair_sep A _ _ z _ _ _ _ bS bS hm hm' (gSS true m m')
  · exact pair_sep A _ _ z _ _ _ _ bS bB hm hb' (gSB true m)
  · exact pair_sep A _ _ z _ _ _ _ bS bB hm' hb (gSB false m')
  · exact pair_sep A _ _ z _ _ _ _ bB bB hb hb' (gBB true)

/-- The feet of one sign miss the first head of the other, at a prefix that is not a word in `2` alone. -/
theorem s2_reg (v : Word) (long plus : Bool) (hreg : double v = false) (A : Site) (rS rB rH : ℤ × ℤ) (TH : Finset Site)
    (hA : texV1Odd (parentsAt (v ++ [Digit.three])).odd = A)
    (bS : ∀ y ∈ (stemO v).dom, rS.1 ≤ cross A y ∧ cross A y ≤ rS.2)
    (bB : ∀ y ∈ (bridgeO v).dom, rB.1 ≤ cross A y ∧ cross A y ≤ rB.2)
    (bH : ∀ y ∈ TH, rH.1 ≤ cross A y ∧ cross A y ≤ rH.2)
    (gSH : ∀ m, Goal long v plus (eStemPos v plus m) (eHeadPos v (!plus) 0) rS rH)
    (gBH : Goal long v plus (eBridgePos v plus) (eHeadPos v (!plus) 0) rB rH)
    (z : Site) (h1 : z - evenOff v plus long ∈ evenFoot v plus)
    (h2 : z - (eHeadPos v (!plus) 0 + evenOff v (!plus) long) ∈ TH) : False := by
  simp only [Goal, hA] at gSH gBH
  rw [add_comm] at h2
  rcases foot_reg v plus long z hreg h1 with ⟨m, hm⟩ | hb
  · exact pair_sep A _ _ z _ _ _ _ bS bH hm h2 (gSH m)
  · exact pair_sep A _ _ z _ _ _ _ bB bH hb h2 gBH

/-- The feet of the two signs do not meet, at a prefix `2^(j+1)`. -/
theorem s1_dbl (v : Word) (long : Bool) (hd : double v = true) (hW : W1Odd v = false) (A : Site) (rS rO rE : ℤ × ℤ)
    (hA : texV1Odd (parentsAt (v ++ [Digit.three])).odd = A)
    (bS : ∀ y ∈ (stemO v).dom, rS.1 ≤ cross A y ∧ cross A y ≤ rS.2)
    (bO : ∀ y ∈ (bridgeO v).dom, rO.1 ≤ cross A y ∧ cross A y ≤ rO.2)
    (bE : ∀ y ∈ enlOdo.dom, rE.1 ≤ cross A y ∧ cross A y ≤ rE.2)
    (gSS : ∀ plus m m', Goal long v plus (eStemPos v plus m) (eStemPos v (!plus) m') rS rS)
    (gSE : ∀ plus m, Goal long v plus (eStemPos v plus m) (eBridgePos v (!plus) + ((1 : ℤ), (1 : ℤ))) rS rE)
    (gEE : ∀ plus, Goal long v plus (eBridgePos v plus + ((1 : ℤ), (1 : ℤ)))
      (eBridgePos v (!plus) + ((1 : ℤ), (1 : ℤ))) rE rE)
    (gOS : ∀ m', Goal long v true (eBridgePos v true) (eStemPos v (!true) m') rO rS)
    (gOE : Goal long v true (eBridgePos v true) (eBridgePos v (!true) + ((1 : ℤ), (1 : ℤ))) rO rE)
    (z : Site) (h1 : z - evenOff v true long ∈ evenFoot v true) (h2 : z - evenOff v false long ∈ evenFoot v false) :
    False := by
  simp only [Goal, hA] at gSS gSE gEE gOS gOE
  rcases foot_double v true long z hd hW h1 with ⟨m, hm⟩ | ⟨-, hb⟩ | he <;>
    rcases foot_double v false long z hd hW h2 with ⟨m', hm'⟩ | ⟨⟨⟩, -⟩ | he'
  · exact pair_sep A _ _ z _ _ _ _ bS bS hm hm' (gSS true m m')
  · exact pair_sep A _ _ z _ _ _ _ bS bE hm he' (gSE true m)
  · exact pair_sep A _ _ z _ _ _ _ bO bS hb hm' (gOS m')
  · exact pair_sep A _ _ z _ _ _ _ bO bE hb he' gOE
  · exact pair_sep A _ _ z _ _ _ _ bS bE hm' he (gSE false m')
  · exact pair_sep A _ _ z _ _ _ _ bE bE he he' (gEE true)

/-- The feet of one sign miss the first head of the other, at a prefix `2^(j+1)`. -/
theorem s2_dbl (v : Word) (long plus : Bool) (hd : double v = true) (hW : W1Odd v = false) (A : Site)
    (rS rO rE rH : ℤ × ℤ) (TH : Finset Site) (hA : texV1Odd (parentsAt (v ++ [Digit.three])).odd = A)
    (bS : ∀ y ∈ (stemO v).dom, rS.1 ≤ cross A y ∧ cross A y ≤ rS.2)
    (bO : ∀ y ∈ (bridgeO v).dom, rO.1 ≤ cross A y ∧ cross A y ≤ rO.2)
    (bE : ∀ y ∈ enlOdo.dom, rE.1 ≤ cross A y ∧ cross A y ≤ rE.2)
    (bH : ∀ y ∈ TH, rH.1 ≤ cross A y ∧ cross A y ≤ rH.2)
    (gSH : ∀ m, Goal long v plus (eStemPos v plus m) (eHeadPos v (!plus) 0) rS rH)
    (gOH : plus = true → Goal long v plus (eBridgePos v plus) (eHeadPos v (!plus) 0) rO rH)
    (gEH : Goal long v plus (eBridgePos v plus + ((1 : ℤ), (1 : ℤ))) (eHeadPos v (!plus) 0) rE rH)
    (z : Site) (h1 : z - evenOff v plus long ∈ evenFoot v plus)
    (h2 : z - (eHeadPos v (!plus) 0 + evenOff v (!plus) long) ∈ TH) : False := by
  simp only [Goal, hA] at gSH gOH gEH
  rw [add_comm] at h2
  rcases foot_double v plus long z hd hW h1 with ⟨m, hm⟩ | ⟨hp, hb⟩ | he
  · exact pair_sep A _ _ z _ _ _ _ bS bH hm h2 (gSH m)
  · exact pair_sep A _ _ z _ _ _ _ bO bH hb h2 (gOH hp)
  · exact pair_sep A _ _ z _ _ _ _ bE bH he h2 gEH

/-! ### The families -/

/-- `v_{p,1}` at `2^j s`, `p = (j + 1)/(j + 2)`. -/
theorem hA_twos (j : ℕ) {v : Word} {s : Digit} (pre : stripTrailing Digit.three v = twos j ++ [s])
    (hs : s = Digit.one ∨ s = Digit.two) :
    texV1Odd (parentsAt (v ++ [Digit.three])).odd = (2 * (j : ℤ) + 4, 2 * (j : ℤ) + 2) := by
  rw [(frame_of pre hs).curO]
  obtain ⟨e1, e2, e3, e4⟩ := parts_twos j
  ext <;> simp only [texV1Odd, SiteInduction.curO, Parents.current, Parents.combine, e1, e2, e3, e4] <;> ring

/-- `v_{p,1}` at `3^(j+1) s`, `p = 1/(2 j + 4)`. -/
theorem hA_threes (j : ℕ) {v : Word} {s : Digit} (pre : stripTrailing Digit.three v = threes (j + 1) ++ [s])
    (hs : s = Digit.one ∨ s = Digit.two) :
    texV1Odd (parentsAt (v ++ [Digit.three])).odd = (4 * ((j + 1 : ℕ) : ℤ) + 4, (2 : ℤ)) := by
  rw [(frame_of pre hs).curO]
  obtain ⟨e1, e2, e3, e4⟩ := parts_threes j
  ext
  · simp only [texV1Odd, SiteInduction.curO, Parents.current, Parents.combine, e1, e2, e3, e4]; push_cast; ring
  · norm_num [texV1Odd, SiteInduction.curO, Parents.current, Parents.combine, e1, e2, e3, e4]

/-- `S1` for the feet of the two signs. -/
def S1P (v : Word) (long : Bool) : Prop :=
  ∀ z, z - evenOff v true long ∈ evenFoot v true → z - evenOff v false long ∈ evenFoot v false → False

/-- `S2` (`plus = true`) and `S3` (`plus = false`) for the feet of one sign and the first head of the other. -/
def S2P (v w₀ : Word) (long plus : Bool) : Prop :=
  ∀ z, z - evenOff v plus long ∈ evenFoot v plus → z - (eHeadPos v (!plus) 0 + evenOff v (!plus) long) ∈ altOddT w₀ → False

set_option linter.unusedSimpArgs false in
theorem fam_t1 (j : ℕ) (v : Word) (long : Bool) (pre : stripTrailing Digit.three v = twos (j + 1) ++ [Digit.one]) :
    S1P v long ∧ ∀ plus, S2P v (twos (j + 1)) long plus := by
  have hreg : double v = false := by unfold double; rw [pre]; simp
  have hA := hA_twos (j + 1) pre (Or.inl rfl)
  have bS := fun y (hy : y ∈ (stemO v).dom) => lam_odd_twos (j + 1) y (by rwa [stem_dom pre (Or.inl rfl)] at hy)
  have bB := fun y (hy : y ∈ (bridgeO v).dom) => lam_even_twos j y (by rwa [bridge_dom_one pre] at hy)
  exact ⟨s1_reg v long hreg _ (rStem2 ((j + 1 : ℕ) : ℤ)) (rEven2 ((j + 1 : ℕ) : ℤ)) hA bS bB
      (t1_stem_stem j v pre long) (t1_stem_bridge j v pre long) (t1_bridge_bridge j v pre long),
    fun plus => s2_reg v long plus hreg _ (rStem2 ((j + 1 : ℕ) : ℤ)) (rEven2 ((j + 1 : ℕ) : ℤ))
      (rAlt2 ((j + 1 : ℕ) : ℤ)) _ hA bS bB (lam_alt_twos (j + 1)) (t1_stem_head j v pre long plus)
      (t1_bridge_head j v pre long plus)⟩

set_option linter.unusedSimpArgs false in
theorem fam_r1 (j : ℕ) (v : Word) (long : Bool) (pre : stripTrailing Digit.three v = threes (j + 1) ++ [Digit.one]) :
    S1P v long ∧ ∀ plus, S2P v (threes (j + 1)) long plus := by
  have hreg : double v = false := by unfold double; rw [pre]; simp [List.replicate_succ]
  have hA := hA_threes j pre (Or.inl rfl)
  have bS := fun y (hy : y ∈ (stemO v).dom) => lam_odd_threes j y (by rwa [stem_dom pre (Or.inl rfl)] at hy)
  have bB := fun y (hy : y ∈ (bridgeO v).dom) => lam_even_threes_one j y (by rwa [bridge_dom_one pre] at hy)
  exact ⟨s1_reg v long hreg _ (rStem3 ((j + 1 : ℕ) : ℤ)) (rEven3 ((j + 1 : ℕ) : ℤ)) hA bS bB
      (r1_stem_stem j v pre long) (r1_stem_bridge j v pre long) (r1_bridge_bridge j v pre long),
    fun plus => s2_reg v long plus hreg _ (rStem3 ((j + 1 : ℕ) : ℤ)) (rEven3 ((j + 1 : ℕ) : ℤ))
      (rAlt3 ((j + 1 : ℕ) : ℤ)) _ hA bS bB (lam_alt_threes j) (r1_stem_head j v pre long plus)
      (r1_bridge_head j v pre long plus)⟩

set_option linter.unusedSimpArgs false in
theorem fam_r2 (j : ℕ) (v : Word) (long : Bool) (pre : stripTrailing Digit.three v = threes (j + 1) ++ [Digit.two]) :
    S1P v long ∧ ∀ plus, S2P v (threes (j + 1)) long plus := by
  have hreg : double v = false := by unfold double; rw [pre]; simp [List.replicate_succ]
  have hA := hA_threes j pre (Or.inr rfl)
  have bS := fun y (hy : y ∈ (stemO v).dom) => lam_odd_threes j y (by rwa [stem_dom pre (Or.inr rfl)] at hy)
  have bB := fun y (hy : y ∈ (bridgeO v).dom) => lam_even_threes_two j y (by rwa [bridge_dom_threes pre] at hy)
  exact ⟨s1_reg v long hreg _ (rStem3 ((j + 1 : ℕ) : ℤ)) (rEven3' ((j + 1 : ℕ) : ℤ)) hA bS bB
      (r2_stem_stem j v pre long) (r2_stem_bridge j v pre long) (r2_bridge_bridge j v pre long),
    fun plus => s2_reg v long plus hreg _ (rStem3 ((j + 1 : ℕ) : ℤ)) (rEven3' ((j + 1 : ℕ) : ℤ))
      (rAlt3 ((j + 1 : ℕ) : ℤ)) _ hA bS bB (lam_alt_threes j) (r2_stem_head j v pre long plus)
      (r2_bridge_head j v pre long plus)⟩

set_option linter.unusedSimpArgs false in
theorem fam_t0 (v : Word) (long : Bool) (pre : stripTrailing Digit.three v = twos 0 ++ [Digit.one]) :
    S1P v long ∧ ∀ plus, S2P v (twos 0) long plus := by
  have hreg : double v = false := by unfold double; rw [pre]; simp
  have hA : texV1Odd (parentsAt (v ++ [Digit.three])).odd = ((4 : ℤ), (2 : ℤ)) := by
    simpa using hA_twos 0 pre (Or.inl rfl)
  have bS : ∀ y ∈ (stemO v).dom, (rStem2 0).1 ≤ cross ((4 : ℤ), (2 : ℤ)) y ∧ cross ((4 : ℤ), (2 : ℤ)) y ≤ (rStem2 0).2 :=
    fun y hy => by simpa [rStem2] using lam_odd_twos 0 y (by rwa [stem_dom pre (Or.inl rfl)] at hy)
  have bB : ∀ y ∈ (bridgeO v).dom, rNil.1 ≤ cross ((4 : ℤ), (2 : ℤ)) y ∧ cross ((4 : ℤ), (2 : ℤ)) y ≤ rNil.2 :=
    fun y hy => lam_even_nil y (by rwa [bridge_dom_one pre] at hy)
  have bH : ∀ y ∈ altOddT (twos 0), (rAlt2 0).1 ≤ cross ((4 : ℤ), (2 : ℤ)) y ∧ cross ((4 : ℤ), (2 : ℤ)) y ≤ (rAlt2 0).2 :=
    fun y hy => by simpa [rAlt2] using lam_alt_twos 0 y hy
  refine ⟨s1_reg v long hreg _ (rStem2 0) rNil hA bS bB (t0_stem_stem v pre long) (t0_stem_bridge v pre long)
      (t0_bridge_bridge v pre long), fun plus => ?_⟩
  by_cases hk : long = true ∨ 1 ≤ trailingCount Digit.three v
  · exact s2_reg v long plus hreg _ (rStem2 0) rNil (rAlt2 0) _ hA bS bB bH (t0_stem_head v pre long plus)
      (t0_bridge_head v pre long plus hk)
  · obtain ⟨hl, hk0⟩ := not_or.1 hk
    simp only [Bool.not_eq_true] at hl
    have hv : v = [Digit.one] := by
      have h := JointRot.strip_append_replicate Digit.three v
      rw [pre, show trailingCount Digit.three v = 0 by omega] at h
      exact h.symm
    subst hl hv
    intro z h1 h2
    have gSH := t0_stem_head [Digit.one] pre false plus
    simp only [Goal, hA] at gSH
    rw [add_comm] at h2
    rcases foot_reg [Digit.one] plus false z hreg h1 with ⟨m, hm⟩ | hb
    · exact pair_sep _ _ _ z _ _ _ _ bS bH hm h2 (gSH m)
    · exact pair_sep _ _ _ z _ _ _ _ (fun y (hy : y ∈ (bridgeO [Digit.one]).dom) => lam2_even_nil y (by rwa [bridge_dom_one pre] at hy)) lam2_alt_nil hb h2
        (v1_goal plus)

set_option linter.unusedSimpArgs false in
theorem fam_d (j : ℕ) (v : Word) (long : Bool) (pre : stripTrailing Digit.three v = twos j ++ [Digit.two]) :
    S1P v long ∧ ((long = true ∨ 1 ≤ trailingCount Digit.three v) → ∀ plus, S2P v (twos j) long plus) := by
  have hd : double v = true := by unfold double; rw [pre]; simp
  have hW : W1Odd v = false := by
    have h := (frame_of pre (Or.inr rfl)).w1Odd.2
    simpa [List.dropLast_concat, w1Odd_twos] using h
  have hA := hA_twos j pre (Or.inr rfl)
  have bS := fun y (hy : y ∈ (stemO v).dom) => lam_odd_twos j y (by rwa [stem_dom pre (Or.inr rfl)] at hy)
  have bO := fun y (hy : y ∈ (bridgeO v).dom) => lam_one j y (by rwa [bridge_dom_twos pre] at hy)
  have bE := lam_enl j
  refine ⟨s1_dbl v long hd hW _ (rStem2 (j : ℤ)) (rOne (j : ℤ)) (rEnl (j : ℤ)) hA bS bO bE
      (d_stem_stem j v pre long) (d_stem_enl j v pre long) (d_enl_enl j v pre long) (d_one_stem j v pre long)
      (d_one_enl j v pre long), fun hk plus => ?_⟩
  exact s2_dbl v long plus hd hW _ (rStem2 (j : ℤ)) (rOne (j : ℤ)) (rEnl (j : ℤ)) (rAlt2 (j : ℤ)) _ hA bS bO bE
    (lam_alt_twos j) (fun m => d_stem_head j v pre long plus m hk) (fun hp => by subst hp; exact d_one_head j v pre long)
    (d_enl_head j v pre long plus)

/-- All base prefixes `w₀ s`. -/
theorem fam (v w₀ : Word) (one long : Bool)
    (pre' : CorrectedEvenPlacement.stemPrefix v = w₀ ++ [CorrectedPlacementFrames.exit one]) (bw : IsBase w₀) :
    S1P v long ∧ ((¬IsBase (CorrectedEvenPlacement.stemPrefix v) ∨ long = true ∨ 1 ≤ trailingCount Digit.three v) →
      ∀ plus, S2P v w₀ long plus) := by
  have two_base : ∀ j : ℕ, IsBase (twos j ++ [Digit.two]) := fun j => by
    refine Or.inr (Or.inr fun d hd => ?_)
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hd
    rcases hd with ⟨-, h⟩ | h <;> exact h
  rcases SiteBase.isBase_cases bw with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rcases k with _ | k
    · cases one
      · have pre : stripTrailing Digit.three v = twos 0 ++ [Digit.two] := pre'
        obtain ⟨h1, h2⟩ := fam_d 0 v long pre
        refine ⟨h1, fun h => h2 ?_⟩
        rcases h with h | h
        · exact absurd (show IsBase (stripTrailing Digit.three v) by rw [pre]; exact two_base 0) h
        · exact h
      · have pre : stripTrailing Digit.three v = twos 0 ++ [Digit.one] := pre'
        exact ⟨(fam_t0 v long pre).1, fun _ => (fam_t0 v long pre).2⟩
    · cases one
      · exact ⟨(fam_r2 k v long pre').1, fun _ => (fam_r2 k v long pre').2⟩
      · exact ⟨(fam_r1 k v long pre').1, fun _ => (fam_r1 k v long pre').2⟩
  · cases one
    · obtain ⟨h1, h2⟩ := fam_d k v long pre'
      refine ⟨h1, fun h => h2 ?_⟩
      rcases h with h | h
      · exact absurd (by rw [pre']; exact two_base k) h
      · exact h
    · rcases k with _ | k
      · exact ⟨(fam_t0 v long pre').1, fun _ => (fam_t0 v long pre').2⟩
      · exact ⟨(fam_t1 k v long pre').1, fun _ => (fam_t1 k v long pre').2⟩

/-! ### The statements -/

/-- **`S1`**: at a base head register the feet of the two even L-corrections of `v` do not meet. -/
theorem s1 (v w₀ : Word) (one long : Bool)
    (pre' : CorrectedEvenPlacement.stemPrefix v = w₀ ++ [CorrectedPlacementFrames.exit one]) (bw : IsBase w₀) :
    ∀ z, z - evenOff v true long ∈ evenFoot v true → z - evenOff v false long ∈ evenFoot v false → False :=
  (fam v w₀ one long pre' bw).1

/-- **`S2`**: the feet of the positive correction miss the first negative head, the prefix not being a word in `2`
alone. -/
theorem s2 (v w₀ : Word) (one long : Bool)
    (pre' : CorrectedEvenPlacement.stemPrefix v = w₀ ++ [CorrectedPlacementFrames.exit one]) (bw : IsBase w₀)
    (nd : ¬IsBase (CorrectedEvenPlacement.stemPrefix v)) :
    ∀ z, z - evenOff v true long ∈ evenFoot v true → z - (eHeadPos v false 0 + evenOff v false long) ∈ altOddT w₀ →
      False :=
  (fam v w₀ one long pre' bw).2 (Or.inl nd) true

/-- **`S3`**: the feet of the negative correction miss the first positive head. -/
theorem s3 (v w₀ : Word) (one long : Bool)
    (pre' : CorrectedEvenPlacement.stemPrefix v = w₀ ++ [CorrectedPlacementFrames.exit one]) (bw : IsBase w₀)
    (nd : ¬IsBase (CorrectedEvenPlacement.stemPrefix v)) :
    ∀ z, z - evenOff v false long ∈ evenFoot v false → z - (eHeadPos v true 0 + evenOff v true long) ∈ altOddT w₀ →
      False :=
  (fam v w₀ one long pre' bw).2 (Or.inl nd) false

/-- **`S2`** for the long correction or with a trailing `3`, at every base prefix (the double prefix `2^(j+1)`
included). -/
theorem s2_double (v w₀ : Word) (one long : Bool)
    (pre' : CorrectedEvenPlacement.stemPrefix v = w₀ ++ [CorrectedPlacementFrames.exit one]) (bw : IsBase w₀)
    (hk : long = true ∨ 1 ≤ trailingCount Digit.three v) :
    ∀ z, z - evenOff v true long ∈ evenFoot v true → z - (eHeadPos v false 0 + evenOff v false long) ∈ altOddT w₀ →
      False :=
  (fam v w₀ one long pre' bw).2 (Or.inr hk) true

/-- **`S3`** for the long correction or with a trailing `3`, at every base prefix. -/
theorem s3_double (v w₀ : Word) (one long : Bool)
    (pre' : CorrectedEvenPlacement.stemPrefix v = w₀ ++ [CorrectedPlacementFrames.exit one]) (bw : IsBase w₀)
    (hk : long = true ∨ 1 ≤ trailingCount Digit.three v) :
    ∀ z, z - evenOff v false long ∈ evenFoot v false → z - (eHeadPos v true 0 + evenOff v true long) ∈ altOddT w₀ →
      False :=
  (fam v w₀ one long pre' bw).2 (Or.inr hk) false

end FLatticePaper.Tiles.LPairBase
