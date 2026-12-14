import FLatticePaper.Tiles.AltStrips
import FLatticePaper.Tiles.LPiecesGeneric

/-! # The arithmetic of the separation of the L-corrections from the opposite copies (after a `3`)

At `w = u s 3^(k+1)` (`s = 1, 2`, `u` not a base word) the L-corrections of the corrected decompositions `tOP` and `aEP` are the
even L-corrections of `w.dropLast = u s 3^k`: stems `T(p)`, a bridge `T(q')` and heads `T̂(p)`, with `p, q'` the parents of
`u s` and `p = n/d` the current odd fraction of `u`. Each of them is separated from the copy of `T(p)` opposite to the
L-correction by one of the two coordinates of the band of `T(p)`: the heads by `s = [z, v_{p,2}]`, which is the same for all
heads since they move along `v_{p,2}`; the stems by `λ = [v_{p,1}, z]`, the same for all stems since they move along
`v_{p,1}`; the bridge by `λ`, through the band of `T(q')`. In the parents `n₁/d₁`, `n₂/d₂` of `u` each margin is a polynomial in
`n₁ - 1, d₁ - n₁ - 1, n₂ - 1, d₂ - n₂ - 1, k` with nonnegative coefficients and a positive constant term. -/

namespace FLatticePaper.Tiles.LDisjointArith

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard JointFamily
open FLatticePaper.Tiles.CorrectedCellsBands (cross Band)
open FLatticePaper.Tiles.LCorrecProps (altOddT)
open FLatticePaper.Tiles.AltStrips
open FLatticePaper.Tiles.ConnectedAltL (eStemPos eHeadPos)
open FLatticePaper.Tiles.TileHalfTurnL (eBridgePos)

/-! ### The offsets of the L entries and of the opposite copies -/

/-- The L entry of sign `plus` of the odd standard decomposition after a `3`. -/
def offLtOP (w : Word) (plus : Bool) : Site :=
  if plus then p0Off w .q1DPlus + (if W1Odd w then 0 else vQ1 w)
  else p0Off w .q1DMinus + (if W1Odd w then vQ1 w else 0)

/-- The copy of `T(p₁)` opposite to it. -/
def offPtOP (w : Word) (plus : Bool) : Site := if plus then p0Off w .p1Minus else p0Off w .p1Plus

/-- The L entry of sign `plus` of the even alternate decomposition after a `3`. -/
def offLaEP (w : Word) (plus : Bool) : Site :=
  if plus then altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Plus)
  else altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Minus) + (SurgicalDict.altShifts (W1Odd w) (vP2 w) (vQ1 w)).2

/-- The copy of `T(p₁)` opposite to it. -/
def offPaEP (w : Word) (plus : Bool) : Site :=
  if plus then altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .p1Minus) else altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .p1Plus)

/-- The L entry and the opposite copy of either decomposition (`alt = false`: `tOP`, `alt = true`: `aEP`). -/
def offL (alt : Bool) (w : Word) (plus : Bool) : Site := if alt then offLaEP w plus else offLtOP w plus
def offP (alt : Bool) (w : Word) (plus : Bool) : Site := if alt then offPaEP w plus else offPtOP w plus

/-! ### The parents along `w = u s 3^(k+1)` -/

/-- `w` ends in a `3` and its prefix before the trailing `3`s of `w.dropLast` is `u s`, `s = 1, 2`. -/
structure Frame (w u : Word) (s : Digit) : Prop where
  last : w.getLast? = some Digit.three
  pre : stripTrailing Digit.three w.dropLast = u ++ [s]
  letter : s = Digit.one ∨ s = Digit.two

theorem Frame.w_eq {w u : Word} {s : Digit} (F : Frame w u s) : w = w.dropLast ++ [Digit.three] :=
  (List.dropLast_append_getLast? _ F.last).symm

theorem Frame.strip_w {w u : Word} {s : Digit} (F : Frame w u s) : stripTrailing Digit.three w = u ++ [s] := by
  rw [F.w_eq, JointRot.stripTrailing_snoc, if_pos rfl, F.pre]

theorem Frame.count_w {w u : Word} {s : Digit} (F : Frame w u s) :
    trailingCount Digit.three w = trailingCount Digit.three w.dropLast + 1 := by
  rw [F.w_eq, JointRot.trailingCount_snoc, if_pos rfl, List.dropLast_concat]

/-- The parents of `w`: `p` and `q' + 2 (k + 1) p`, with `p, q'` the parents of `u s`. -/
theorem Frame.parents_w {w u : Word} {s : Digit} (F : Frame w u s) :
    parentsAt w = ⟨((parentsAt u).step s).odd,
      ⟨((parentsAt u).step s).even.num + 2 * ((trailingCount Digit.three w.dropLast : ℤ) + 1) * ((parentsAt u).step s).odd.num,
        ((parentsAt u).step s).even.den + 2 * ((trailingCount Digit.three w.dropLast : ℤ) + 1) * ((parentsAt u).step s).odd.den⟩⟩ := by
  rw [TileHalfTurnL.parents_strip_three w, F.strip_w, F.count_w, parentsAt_append_singleton]
  push_cast; ring_nf

/-- The parents of `w.dropLast`: `p` and `q' + 2 k p`. -/
theorem Frame.parents_wd {w u : Word} {s : Digit} (F : Frame w u s) :
    parentsAt w.dropLast = ⟨((parentsAt u).step s).odd,
      ⟨((parentsAt u).step s).even.num + 2 * (trailingCount Digit.three w.dropLast : ℤ) * ((parentsAt u).step s).odd.num,
        ((parentsAt u).step s).even.den + 2 * (trailingCount Digit.three w.dropLast : ℤ) * ((parentsAt u).step s).odd.den⟩⟩ := by
  rw [TileHalfTurnL.parents_strip_three w.dropLast, F.pre, parentsAt_append_singleton]

theorem Frame.parents_pre {w u : Word} {s : Digit} (F : Frame w u s) :
    parentsAt (stripTrailing Digit.three w.dropLast) = (parentsAt u).step s := by
  rw [F.pre, parentsAt_append_singleton]

/-- The phase of `w` and of `w.dropLast`: that of `u s`. -/
theorem Frame.w1Odd {w u : Word} {s : Digit} (F : Frame w u s) :
    W1Odd w = (if s = Digit.one then !W1Odd u else W1Odd u) ∧
      W1Odd w.dropLast = (if s = Digit.one then !W1Odd u else W1Odd u) := by
  have key : W1Odd (u ++ [s]) = (if s = Digit.one then !W1Odd u else W1Odd u) := by
    rcases F.letter with rfl | rfl
    · simp only [W1Odd, if_true]; exact AltRotStep.phase_snoc_one u
    · simp only [W1Odd, reduceCtorEq, if_false]; exact AltRotStep.phase_snoc_two u
  refine ⟨?_, ?_⟩
  · rw [TileHalfTurnL.w1Odd_strip_three, F.strip_w, key]
  · rw [TileHalfTurnL.w1Odd_strip_three, F.pre, key]

theorem Frame.s2 {w u : Word} {s : Digit} (F : Frame w u s) :
    decide ((stripTrailing Digit.three w.dropLast).getLast? = some Digit.two) = decide (s = Digit.two) := by
  rw [F.pre]; simp

/-- The determinant of the parents of `u` from its phase. -/
theorem det_u (u : Word) : (parentsAt u).odd.det (parentsAt u).even = if W1Odd u then 1 else -1 := by
  rw [SiteScope.det_parentsAt]
  have h2 : phase u < 2 := Nat.mod_lt _ (by norm_num)
  unfold W1Odd
  rcases (show phase u = 0 ∨ phase u = 1 by omega) with h | h <;> rw [h] <;> simp

/-! ### The margins -/

/-- Positivity of a polynomial with nonnegative coefficients, after writing `n₁ = 1 + A`,
`d₁ = n₁ + 1 + B`, ...; the hypotheses are not needed and are cleared first. -/
macro "margin" : tactic =>
  `(tactic| (rw [← sub_pos]; (try push_cast); ring_nf <;> (clear * -; positivity)))

/-- The case split of the sign and the decomposition, then the margins. The offsets of the pieces
and of the opposite copies are unfolded into the parents of `u` (given by `e1`-`e4`), with the
frame `F`, the phases `ho`, `hod` (after `hW`), the flag `hs2` and the parents `hpw` of `w`. -/
macro "close_cases" F:term:max hW:ident ho:ident hod:ident hs2:ident hpw:ident
    e1:ident e2:ident e3:ident e4:ident plus:ident alt:ident : tactic =>
  `(tactic| (cases $plus:ident <;> cases $alt:ident <;>
    simp only [$hW:ident, if_true, if_false, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      reduceCtorEq, decide_true, decide_false] at $ho:ident $hod:ident $hs2:ident <;>
    simp only [offL, offP, offLtOP, offPtOP, offLaEP, offPaEP, eHeadPos, eStemPos, eBridgePos,
      evenLInitOff, $ho:ident, $hod:ident, $hs2:ident, if_true, if_false, Bool.false_eq_true, p0Off,
      q0Off, SurgicalDict.offsetP0, SurgicalDict.offsetQ0, altOff, SurgicalAlt.coeffOff,
      SurgicalAlt.altQ0Coeff, SurgicalDict.altShifts, evenKCoeff, vP1, vP2, vQ1, vQ2, bO, nO, dO,
      Frame.parents_wd $F, Frame.parents_pre $F, $hpw:ident, Parents.step, Parents.current,
      Parents.combine, texV1Odd, texV1Even, texV2, cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, Prod.snd_neg, Prod.fst_zero,
      Prod.snd_zero, smul_eq_mul, $e1:ident, $e2:ident, $e3:ident, $e4:ident] <;>
    first | (left; margin) | (right; margin)))

/-- The parents of a non-base word in the shifted variables `n₁ = A + 1`, `d₁ = n₁ + B + 1`, `n₂ = C + 1`, `d₂ = n₂ + E + 1`. -/
theorem shifted (u : Word) (hu : ¬ IsBase u) : ∃ A B C E : ℕ,
    (parentsAt u).odd.num = A + 1 ∧ (parentsAt u).odd.den = A + B + 2 ∧
      (parentsAt u).even.num = C + 1 ∧ (parentsAt u).even.den = C + E + 2 := by
  obtain ⟨h1, h2⟩ := H3Data.odd_parent_interior u (H3Data.nonbase_one_two hu)
  obtain ⟨h3, h4⟩ := H3Data.even_parent_interior u (H3Data.nonbase_one_three hu)
  refine ⟨((parentsAt u).odd.num - 1).toNat, ((parentsAt u).odd.den - (parentsAt u).odd.num - 1).toNat,
    ((parentsAt u).even.num - 1).toNat, ((parentsAt u).even.den - (parentsAt u).even.num - 1).toNat, ?_, ?_, ?_, ?_⟩ <;>
    omega

/-- The current odd fraction of `u` is the odd parent of `w`. -/
theorem Frame.curO {w u : Word} {s : Digit} (F : Frame w u s) :
    (parentsAt w).odd = SiteInduction.curO u := by
  rw [F.parents_w]
  rcases F.letter with rfl | rfl <;> rfl

/-! ### The heads -/

/-- The separation condition of the heads (the hypothesis of `sep_s` with the strips `alt_s`, `std_s`). -/
def HeadGoal (alt : Bool) (w u : Word) (plus : Bool) (i : ℕ) : Prop :=
  cross (texV1Odd (parentsAt w).odd) (bO u) + (parentsAt w).odd.den + (parentsAt w).odd.num <
      -dO u + min 0 (cross (gapAlt u) (bO u)) +
        cross (offL alt w plus + eHeadPos w.dropLast plus i - offP alt w plus) (bO u) ∨
    cross (aAlt u) (bO u) + dO u + nO u + max 0 (cross (gapAlt u) (bO u)) +
        cross (offL alt w plus + eHeadPos w.dropLast plus i - offP alt w plus) (bO u) < -(parentsAt w).odd.den

/-- The heads: the sign of the gap between the two polygons fixes `min` and `max`, then the
margins. -/
local macro "head_body" F:ident u:ident hu:ident plus:ident alt:ident : tactic => `(tactic| (
  obtain ⟨A, B, C, E, e1, e2, e3, e4⟩ := shifted $u $hu
  have hdet := det_u $u
  have hpw := Frame.parents_w $F
  obtain ⟨ho, hod⟩ := Frame.w1Odd $F
  have hs2 := Frame.s2 $F
  unfold HeadGoal
  cases hW : W1Odd $u
  · simp only [hW, if_false, Bool.false_eq_true] at hdet
    have hG : 0 ≤ cross (gapAlt $u) (bO $u) := by
      simp only [gapAlt, hdet, vP2, vQ1, texV2, texV1Even, bO, nO, dO, cross, Prod.fst_add,
        Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, e1, e2, e3, e4]
      (try push_cast); ring_nf <;> (clear * -; positivity)
    rw [min_eq_left hG, max_eq_right hG]
    simp only [gapAlt, aAlt, hdet]
    close_cases $F hW ho hod hs2 hpw e1 e2 e3 e4 $plus $alt
  · simp only [hW, if_true] at hdet
    have hG : cross (gapAlt $u) (bO $u) ≤ 0 := by
      suffices 0 ≤ -cross (gapAlt $u) (bO $u) by linarith
      simp only [gapAlt, hdet, vP2, vQ1, texV2, texV1Even, bO, nO, dO, cross, Prod.fst_add,
        Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, e1, e2, e3, e4]
      (try push_cast); ring_nf <;> (clear * -; positivity)
    rw [min_eq_right hG, max_eq_left hG]
    simp only [gapAlt, aAlt, hdet]
    close_cases $F hW ho hod hs2 hpw e1 e2 e3 e4 $plus $alt))

theorem head_goal_one (alt : Bool) {w u : Word} (F : Frame w u Digit.one) (hu : ¬ IsBase u)
    (plus : Bool) (i : ℕ) : HeadGoal alt w u plus i := by
  head_body F u hu plus alt

theorem head_goal_two (alt : Bool) {w u : Word} (F : Frame w u Digit.two) (hu : ¬ IsBase u)
    (plus : Bool) (i : ℕ) : HeadGoal alt w u plus i := by
  head_body F u hu plus alt

/-- **The heads are separated from the opposite copy** by `s = [z, v_{p,2}]`. -/
theorem head_sep (alt : Bool) {w u : Word} {s : Digit} (F : Frame w u s) (hu : ¬ IsBase u) (plus : Bool) (i : ℕ)
    (U : Word) (hU : SiteInduction.curO U = (parentsAt w).odd) (x : Site)
    (h1 : x - (offL alt w plus + eHeadPos w.dropLast plus i) ∈ altOddT u) (h2 : x - offP alt w plus ∈ oddTile U) : False := by
  have hb : texV2 (SiteInduction.curO U) = bO u := by
    rw [hU, F.curO]
    ext <;> simp only [texV2, SiteInduction.curO, Parents.current, Parents.combine, one_mul, nO, dO]
  refine sep_s (bO u) _ _ _ _ (alt_s u hu) (fun z hz => by have h := std_s U z hz; rw [hb] at h; exact h) x _ _ h1 h2 ?_
  rw [hU]
  rcases F.letter with rfl | rfl
  · exact head_goal_one alt F hu plus i
  · exact head_goal_two alt F hu plus i

/-! ### The stems -/

/-- The separation condition of the stems (the hypothesis of `sep_lam` with `m = 1` and the strips `std_lam`). -/
def StemGoal (alt : Bool) (w : Word) (plus : Bool) (j : ℕ) : Prop :=
  1 * cross (texV1Odd (parentsAt w).odd) (texV2 (parentsAt w).odd) <
      -(2 * (parentsAt w).odd.den + 2 * (parentsAt w).odd.num) +
        1 * cross (texV1Odd (parentsAt w).odd) (offL alt w plus + eStemPos w.dropLast plus j - offP alt w plus) ∨
    cross (texV1Odd (parentsAt w).odd) (texV2 (parentsAt w).odd) +
        1 * cross (texV1Odd (parentsAt w).odd) (offL alt w plus + eStemPos w.dropLast plus j - offP alt w plus) <
      1 * -(2 * (parentsAt w).odd.den + 2 * (parentsAt w).odd.num)

/-- The stems and the bridge: the parents in the shifted variables, then the margins. -/
local macro "shifted_body" F:ident u:ident hu:ident plus:ident alt:ident : tactic => `(tactic| (
  obtain ⟨A, B, C, E, e1, e2, e3, e4⟩ := shifted $u $hu
  have hpw := Frame.parents_w $F
  obtain ⟨ho, hod⟩ := Frame.w1Odd $F
  have hs2 := Frame.s2 $F
  cases hW : W1Odd $u <;> close_cases $F hW ho hod hs2 hpw e1 e2 e3 e4 $plus $alt))

theorem stem_goal_one (alt : Bool) {w u : Word} (F : Frame w u Digit.one) (hu : ¬ IsBase u)
    (plus : Bool) (j : ℕ) : StemGoal alt w plus j := by
  unfold StemGoal; shifted_body F u hu plus alt

theorem stem_goal_two (alt : Bool) {w u : Word} (F : Frame w u Digit.two) (hu : ¬ IsBase u)
    (plus : Bool) (j : ℕ) : StemGoal alt w plus j := by
  unfold StemGoal; shifted_body F u hu plus alt

/-- **The stems are separated from the opposite copy** by `λ = [v_{p,1}, z]`. -/
theorem stem_sep_of (alt : Bool) {w u : Word} {s : Digit} (F : Frame w u s) (plus : Bool) (j : ℕ)
    (U : Word) (hU : SiteInduction.curO U = (parentsAt w).odd) (x : Site) (hg : StemGoal alt w plus j)
    (h1 : x - (offL alt w plus + eStemPos w.dropLast plus j) ∈ oddTile u) (h2 : x - offP alt w plus ∈ oddTile U) : False := by
  have hcur : SiteInduction.curO u = SiteInduction.curO U := by rw [hU, F.curO]
  refine sep_lam (texV1Odd (SiteInduction.curO U)) 1
    (-(2 * (SiteInduction.curO U).den + 2 * (SiteInduction.curO U).num))
    (cross (texV1Odd (SiteInduction.curO U)) (texV2 (SiteInduction.curO U))) _ _ one_pos
    (fun z hz => by have h := std_lam u z hz; rw [hcur] at h; simpa only [one_mul] using h) (std_lam U) x _ _ h1 h2 ?_
  rw [hU]
  exact hg

theorem stem_sep (alt : Bool) {w u : Word} {s : Digit} (F : Frame w u s) (hu : ¬ IsBase u) (plus : Bool) (j : ℕ)
    (U : Word) (hU : SiteInduction.curO U = (parentsAt w).odd) (x : Site)
    (h1 : x - (offL alt w plus + eStemPos w.dropLast plus j) ∈ oddTile u) (h2 : x - offP alt w plus ∈ oddTile U) : False := by
  refine stem_sep_of alt F plus j U hU x ?_ h1 h2
  rcases F.letter with rfl | rfl
  · exact stem_goal_one alt F hu plus j
  · exact stem_goal_two alt F hu plus j

/-! ### The bridge -/

/-- The separation condition of the bridge (the hypothesis of `sep_lam` with `m = 1`, the box strip `even_box_lam` of the
bridge and `std_lam`). -/
def BridgeGoal (alt : Bool) (w u : Word) (s : Digit) (plus : Bool) : Prop :=
  1 * cross (texV1Odd (parentsAt w).odd) (texV2 (parentsAt w).odd) <
      ((parentsAt w).odd.den + (parentsAt w).odd.num) *
          (-(((parentsAt u).step s).even.den - ((parentsAt u).step s).even.num + 2)) +
        ((parentsAt w).odd.den - (parentsAt w).odd.num) * (-1) +
        1 * cross (texV1Odd (parentsAt w).odd) (offL alt w plus + eBridgePos w.dropLast plus - offP alt w plus) ∨
    ((parentsAt w).odd.den + (parentsAt w).odd.num) * (2 * ((parentsAt u).step s).even.den) +
        ((parentsAt w).odd.den - (parentsAt w).odd.num) *
          (((parentsAt u).step s).even.den + 3 * ((parentsAt u).step s).even.num + 1) +
        1 * cross (texV1Odd (parentsAt w).odd) (offL alt w plus + eBridgePos w.dropLast plus - offP alt w plus) <
      1 * -(2 * (parentsAt w).odd.den + 2 * (parentsAt w).odd.num)

theorem bridge_goal_one (alt : Bool) {w u : Word} (F : Frame w u Digit.one) (hu : ¬ IsBase u)
    (plus : Bool) : BridgeGoal alt w u Digit.one plus := by
  unfold BridgeGoal; shifted_body F u hu plus alt

theorem bridge_goal_two (alt : Bool) {w u : Word} (F : Frame w u Digit.two) (hu : ¬ IsBase u)
    (plus : Bool) : BridgeGoal alt w u Digit.two plus := by
  unfold BridgeGoal; shifted_body F u hu plus alt

/-- **The bridge is separated from the opposite copy** by `λ = [v_{p,1}, z]`, through the box of `T(q')`. -/
theorem bridge_sep_of (alt : Bool) {w u : Word} {s : Digit} (plus : Bool)
    (U V : Word) (hU : SiteInduction.curO U = (parentsAt w).odd) (hV : SiteInduction.curE V = ((parentsAt u).step s).even)
    (hg : BridgeGoal alt w u s plus) (x : Site) (h1 : x - (offL alt w plus + eBridgePos w.dropLast plus) ∈ evenTile V)
    (h2 : x - offP alt w plus ∈ oddTile U) : False := by
  have hp := SiteHullOdd.curO_pos_lt U
  refine sep_lam (texV1Odd (SiteInduction.curO U)) 1
    (((SiteInduction.curO U).den + (SiteInduction.curO U).num) *
        (-((SiteInduction.curE V).den - (SiteInduction.curE V).num + 2)) +
      ((SiteInduction.curO U).den - (SiteInduction.curO U).num) * (-1))
    (((SiteInduction.curO U).den + (SiteInduction.curO U).num) * (2 * (SiteInduction.curE V).den) +
      ((SiteInduction.curO U).den - (SiteInduction.curO U).num) *
        ((SiteInduction.curE V).den + 3 * (SiteInduction.curE V).num + 1))
    (-(2 * (SiteInduction.curO U).den + 2 * (SiteInduction.curO U).num))
    (cross (texV1Odd (SiteInduction.curO U)) (texV2 (SiteInduction.curO U))) one_pos
    (fun z hz => by
      have h := even_box_lam V (SiteInduction.curO U) hp.1.le hp.2.le z hz
      simpa only [one_mul] using h) (std_lam U) x _ _ h1 h2 ?_
  rw [hU, hV]
  exact hg

theorem bridge_sep (alt : Bool) {w u : Word} {s : Digit} (F : Frame w u s) (hu : ¬ IsBase u) (plus : Bool)
    (U V : Word) (hU : SiteInduction.curO U = (parentsAt w).odd) (hV : SiteInduction.curE V = ((parentsAt u).step s).even)
    (x : Site) (h1 : x - (offL alt w plus + eBridgePos w.dropLast plus) ∈ evenTile V)
    (h2 : x - offP alt w plus ∈ oddTile U) : False := by
  refine bridge_sep_of alt plus U V hU hV ?_ x h1 h2
  rcases F.letter with rfl | rfl
  · exact bridge_goal_one alt F hu plus
  · exact bridge_goal_two alt F hu plus

end FLatticePaper.Tiles.LDisjointArith
