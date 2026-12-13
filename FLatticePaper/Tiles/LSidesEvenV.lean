import FLatticePaper.Tiles.LSidesOddH
import FLatticePaper.Tiles.AltStdLeft
import FLatticePaper.Tiles.LSidesCorner

/-! # The vertical side of the elongated even L-correction

For `w = pre 3^k` (`pre` not a base word and not ending in `3`) the left string of the even child of `w` is the left string of
one copy of the even register `u2` of `pre` (the bridge) and of `2(k+1)` copies of its odd register `u1`
(`GlueStringDecomp`, unrolled through the trailing `3`s: the copies `P^{-,1}`, `P^{-,2}` and `Q^+` when `W_1` is even, `P^{+,1}`,
`P^{+,2}` and `Q^-` when odd). The heads of the elongated even L-correction of the sign `+` (`W_1` even) or `-` (`W_1` odd) are
copies of the odd alternate tile of `u1` whose left strings, at `altOffsetS u1`, are exactly those of the copies of `u1`; on them
the odd alternate and the odd standard odometers of `u1` agree up to the affine term of `AltStdLeft.alt_std_left`, which is the
difference of the affine factors of the head and of the copy. -/

namespace FLatticePaper.Tiles.LSidesEvenV

open FLatticePaper.Farey
open FLatticePaper.Construction (texV1Odd texV1Even texV2)
open FLatticePaper.Tiles
open FLatticePaper.Tiles.Standard (IsBase)
open FLatticePaper.Tiles.SiteStrings
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.JointGlue (PiecesAgree gluedOdo pieceVal)
open FLatticePaper.Tiles.JointInduction (GoodBelow regsAt_lt)
open FLatticePaper.Tiles.WeakStepPaper (paperS)
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo)
open FLatticePaper.Tiles.StandardClause (fracOdd fracEven)
open FLatticePaper.Tiles.LSidesOddV (PlacedEqA placedEqA_trans placedEqA_of_respects side_mem_dom)
open FLatticePaper.Tiles.LSidesOddH (StrEq strEq_of_placed strEq_trans)
open FLatticePaper.Tiles.LSidesEvenK (wk wk_trailing)

/-! ### The last tile of a left string -/

/-- The end of a reversed vertical string ending in `p` lies on the string. -/
theorem vRev_last_mem (u : BinaryWord) (hu : u ≠ []) (hl : u.getLast? = some Letter.p) (x : GInt)
    (hx : x ∈ tileShape ZTile.zero) : x + lastPosOf (vRevStringAt u 0) ∈ placedSites (vRevStringAt u 0) := by
  have hne : vRevStringAt u 0 ≠ [] := GlueStringDecomp.vRevStringAt_ne u 0 hu
  have hpos : 0 < u.length := List.length_pos_of_ne_nil hu
  have hlen : (vRevStringAt u 0).length = u.length := by
    unfold vRevStringAt
    simp only [List.length_zip, List.length_map, List.length_scanl, List.length_tail]
    omega
  have hget : (vRevStringAt u 0).getLast hne = (vRevStringAt u 0).getD (u.length - 1) (ZTile.zero, (0 : GInt)) := by
    rw [List.getLast_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; omega)]
    simp only [hlen, Option.getD_some]
  have hpair := vRevStringAt_getD_pair u 0 (u.length - 1) (by omega)
  have hu1 : u.getD (u.length - 1) Letter.p = Letter.p := by
    rw [List.getD_eq_getElem?_getD, ← List.getLast?_eq_getElem?, hl]; rfl
  rw [hu1] at hpair
  have hmem : (vRevStringAt u 0).getLast hne ∈ vRevStringAt u 0 := List.getLast_mem hne
  have hl2 : lastPosOf (vRevStringAt u 0) = ((vRevStringAt u 0).getLast hne).2 := by
    simp [lastPosOf, List.getLast?_eq_some_getLast hne]
  have h1 : ((vRevStringAt u 0).getLast hne).1 = ZTile.zero := by rw [hget, hpair]; rfl
  rw [hl2]
  simp only [placedSites, List.mem_flatMap, List.mem_map]
  refine ⟨_, hmem, x, ?_, rfl⟩
  rw [h1]; exact hx

/-- The start and the end of the left string of the odd tile of `u`: `(1, 0)` and `v_{p,2} + (1, 0)`. -/
theorem left_ends_odd (u : Word) :
    ((1 : ℤ), (0 : ℤ)) ∈ placedSites (vRevStringAt (vWordOf u false).reverse 0) ∧
      texV2 (fracOdd u) + ((1 : ℤ), (0 : ℤ)) ∈ placedSites (vRevStringAt (vWordOf u false).reverse 0) := by
  refine ⟨AltStdLeft.left_first u _ (by decide), ?_⟩
  have hl : (vWordOf u false).reverse.getLast? = some Letter.p := by
    rw [List.getLast?_reverse]; exact GlueStringDecomp.vp_head u
  have h := vRev_last_mem _ (by simpa using GlueStringDecomp.vWord_odd_ne u) hl ((0 : ℤ), (2 : ℤ)) (by decide)
  rw [GlueStringDecomp.lp_left_odd u 0, zero_add] at h
  convert h using 1
  ext <;> simp

/-- The start and the end of the left string of the even tile of `u`: `(1, 0)` and `v_{q,2} + (1, 0)`. -/
theorem left_ends_even (u : Word) :
    ((1 : ℤ), (0 : ℤ)) ∈ placedSites (vRevStringAt (vWordOf u true).reverse 0) ∧
      texV2 (fracEven u) + ((1 : ℤ), (0 : ℤ)) ∈ placedSites (vRevStringAt (vWordOf u true).reverse 0) := by
  have hr : (vWordOf u true).reverse.head? = some Letter.q := by
    rw [List.head?_reverse]; exact GlueStringDecomp.vq_last u
  have hne : vRevStringAt (vWordOf u true).reverse 0 ≠ [] :=
    GlueStringDecomp.vRevStringAt_ne _ 0 (by simpa using GlueStringDecomp.vWord_even_ne u)
  refine ⟨?_, ?_⟩
  · have := LSidesCorner.head_mem _ hne _ _ (vRevStringAt_headD_q _ 0 hr) ((1 : ℤ), (0 : ℤ)) (by decide)
    simpa using this
  · have hl : (vWordOf u true).reverse.getLast? = some Letter.p := by
      rw [List.getLast?_reverse]; exact GlueStringDecomp.vq_head u
    have h := vRev_last_mem _ (by simpa using GlueStringDecomp.vWord_even_ne u) hl ((0 : ℤ), (2 : ℤ)) (by decide)
    rw [GlueStringDecomp.lp_left_even u 0, zero_add] at h
    convert h using 1
    ext <;> simp

/-! ### The positions on the left string of the even child of `pre 3^k` -/

/-- `v_{p,1}`, `v_{p,2}`, `v_{q,1}`, `v_{q,2}` of the parents of the prefix. -/
abbrev eA (pre : Word) : Site := texV1Odd (parentsAt pre).odd
abbrev eB (pre : Word) : Site := texV2 (parentsAt pre).odd
abbrev eU (pre : Word) : Site := texV1Even (parentsAt pre).even
abbrev eV (pre : Word) : Site := texV2 (parentsAt pre).even

/-- The copy `m` of the odd register on the left string of the even child of `pre 3^k` (`0 ≤ m ≤ 2k+1`), and its affine
factor. -/
def ePos (pre : Word) (m : ℕ) : Site := (if W1Odd pre then 0 else eV pre) + (m : ℤ) • eB pre
def eAffB (pre : Word) (m : ℕ) : Site := (if W1Odd pre then 0 else aQ2 pre) + (m : ℤ) • aP2 pre

/-- The copy of the even register on the left string of the even child of `pre 3^k`, and its affine factor. -/
def eBr (pre : Word) (k : ℕ) : Site := if W1Odd pre then ((2 * k + 2 : ℕ) : ℤ) • eB pre else 0
def eBrA (pre : Word) (k : ℕ) : Site := if W1Odd pre then ((2 * k + 2 : ℕ) : ℤ) • aP2 pre else 0

set_option hygiene false in
/-- Unfolds a position of the even child of `pre 3^k` into the parents of `pre` and `k`. -/
macro "epos_alg" : tactic => `(tactic| (
  obtain ⟨ht, hs⟩ := wk_trailing pre h0 k
  have hW := JointRot.W1Odd_append_replicate pre k Digit.three (by decide)
  have hp := JointRot.parents_append_threes pre k
  simp only [q0Off, q0Aff, SurgicalDict.offsetQ0, vP1, vP2, vQ1, vQ2, aP2, aQ2, eA, eB, eU, eV, hW, hp]
  try (cases hb : W1Odd pre <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ext <;>
    simp [texV1Odd, texV1Even, texV2, offsetA, pairAffine] <;> ring)))

theorem lv_q1Plus (pre : Word) (h0 : trailingCount Digit.three pre = 0) (k : ℕ) :
    q0Off (wk pre k) .q1Plus = if W1Odd pre then eA pre else 0 := by epos_alg
theorem lv_q1Minus (pre : Word) (h0 : trailingCount Digit.three pre = 0) (k : ℕ) :
    q0Off (wk pre k) .q1Minus = if W1Odd pre then (2 : ℤ) • eB pre else eA pre + (2 : ℤ) • eB pre := by epos_alg
theorem lv_p1DPlus (pre : Word) (h0 : trailingCount Digit.three pre = 0) (k : ℕ) :
    q0Off (wk pre k) .p1DPlus = if W1Odd pre then 0 else eU pre + (k : ℤ) • eA pre := by epos_alg
theorem lv_p1DMinus (pre : Word) (h0 : trailingCount Digit.three pre = 0) (k : ℕ) :
    q0Off (wk pre k) .p1DMinus =
      (if W1Odd pre then eU pre + (k : ℤ) • eA pre else 0) + eV pre + ((2 * k : ℕ) : ℤ) • eB pre := by epos_alg
theorem lv_vP2 (pre : Word) (h0 : trailingCount Digit.three pre = 0) (k : ℕ) : vP2 (wk pre k) = eB pre := by epos_alg
theorem lv_aP2 (pre : Word) (h0 : trailingCount Digit.three pre = 0) (k : ℕ) : aP2 (wk pre k) = aP2 pre := by epos_alg
theorem lv_aDPlus (pre : Word) (h0 : trailingCount Digit.three pre = 0) (k : ℕ) : q0Aff (wk pre k) .p1DPlus = 0 := by
  epos_alg
theorem lv_aDMinus (pre : Word) (h0 : trailingCount Digit.three pre = 0) (k : ℕ) :
    q0Aff (wk pre k) .p1DMinus = aQ2 pre + ((2 * k : ℕ) : ℤ) • aP2 pre := by epos_alg
theorem lv_aQPlus (pre : Word) (h0 : trailingCount Digit.three pre = 0) (k : ℕ) : q0Aff (wk pre k) .q1Plus = 0 := by
  epos_alg
theorem lv_aQMinus (pre : Word) (h0 : trailingCount Digit.three pre = 0) (k : ℕ) :
    q0Aff (wk pre k) .q1Minus = (2 : ℤ) • aP2 pre := by epos_alg

/-! ### The left string of the even child, by copies -/

/-- **The left string of the even child splits into the left strings of three copies**: `Q^+`, `P^{-,1}`, `P^{-,2}` (`W_1`
even), `P^{+,1}`, `P^{+,2}`, `Q^-` (`W_1` odd). -/
theorem lsplit (w u1 u2 : Word) (hreg : regsAt w = (some u1, some u2)) :
    (W1Odd w = false → ∀ z ∈ placedSites (vRevStringAt (vWordOf w true).reverse 0), z - q0Off w .q1Plus ∈ placedSites (vRevStringAt (vWordOf u2 true).reverse 0) ∨
      z - q0Off w .p1DMinus ∈ placedSites (vRevStringAt (vWordOf u1 false).reverse 0) ∨
      z - (q0Off w .p1DMinus + vP2 w) ∈ placedSites (vRevStringAt (vWordOf u1 false).reverse 0)) ∧
    (W1Odd w = true → ∀ z ∈ placedSites (vRevStringAt (vWordOf w true).reverse 0), z - q0Off w .p1DPlus ∈ placedSites (vRevStringAt (vWordOf u1 false).reverse 0) ∨
      z - (q0Off w .p1DPlus + vP2 w) ∈ placedSites (vRevStringAt (vWordOf u1 false).reverse 0) ∨
      z - q0Off w .q1Minus ∈ placedSites (vRevStringAt (vWordOf u2 true).reverse 0)) := by
  have hp : (parentsAt w).odd = fracOdd u1 := (WeakStepAssembly.regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (WeakStepAssembly.regsAt_parents w).2 u2 (by rw [hreg])
  have sh : ∀ (X : BinaryWord) (c : GInt) (y : GInt), y ∈ placedSites (vRevStringAt X c) →
      y - c ∈ placedSites (vRevStringAt X 0) := by
    intro X c y hy
    rw [show c = (0 : GInt) + c by rw [zero_add], vRevStringAt_add, AltItem3.mem_placedSites_map] at hy
    exact hy
  refine ⟨fun hW z hz => ?_, fun hW z hz => ?_⟩
  · have hph : phase w ≠ 1 := by intro h; simp [W1Odd, h] at hW
    obtain ⟨-, h2, -, -⟩ := GlueStringDecomp.even_ef w u1 u2 hreg hph
    rw [h2, placedSites_append, placedSites_append, List.mem_append, List.mem_append] at hz
    have e1 : q0Off w .q1Plus = 0 := by simp [q0Off, SurgicalDict.offsetQ0, hW]
    have e2 : q0Off w .p1DMinus = texV2 (fracEven u2) := by simp [q0Off, SurgicalDict.offsetQ0, hW, vQ2, hq]
    have e3 : vP2 w = texV2 (fracOdd u1) := by simp [vP2, hp]
    rw [e1, e2, e3, sub_zero]
    rcases hz with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (sh _ _ _ h))
    · exact Or.inr (Or.inr (sh _ _ _ h))
  · have hph : phase w = 1 := by simpa [W1Odd] using hW
    obtain ⟨-, h2, -, -⟩ := GlueStringDecomp.even_of w u1 u2 hreg hph
    rw [h2, placedSites_append, placedSites_append, List.mem_append, List.mem_append] at hz
    have e1 : q0Off w .p1DPlus = 0 := by simp [q0Off, SurgicalDict.offsetQ0, hW]
    have e2 : q0Off w .q1Minus = texV2 (fracOdd u1) + texV2 (fracOdd u1) := by
      simp [q0Off, SurgicalDict.offsetQ0, hW, vP2, hp]
    have e3 : vP2 w = texV2 (fracOdd u1) := by simp [vP2, hp]
    rw [e1, e2, e3, zero_add, sub_zero]
    rcases hz with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (sh _ _ _ h))
    · exact Or.inr (Or.inr (sh _ _ _ h))

/-! ### The entries of the even decomposition on the left string -/

theorem tEP_e (S : SurgicalWeak.WeakData) (pO pE : Word → PartialOdometer) (lO : Word → Bool → Bool → PartialOdometer)
    (v : Word) :
    (tileEvenPieces S pO pE lO v)[0]? = some (stdPiece (regOdo S pO pE (regsAt v).1 true) (q0Off v .p1DPlus) (q0Aff v .p1DPlus)) ∧
    (tileEvenPieces S pO pE lO v)[1]? = some (stdPiece (if decide (v.getLast? = some Digit.two) then lO v.dropLast false false
      else regOdo S pO pE (regsAt v).1 true) (q0Off v .p1DPlus + vP2 v) (q0Aff v .p1DPlus + aP2 v)) ∧
    (tileEvenPieces S pO pE lO v)[2]? = some (stdPiece (if decide (v.getLast? = some Digit.two) then lO v.dropLast true false
      else regOdo S pO pE (regsAt v).1 true) (q0Off v .p1DMinus) (q0Aff v .p1DMinus)) ∧
    (tileEvenPieces S pO pE lO v)[3]? =
      some (stdPiece (regOdo S pO pE (regsAt v).1 true) (q0Off v .p1DMinus + vP2 v) (q0Aff v .p1DMinus + aP2 v)) ∧
    (tileEvenPieces S pO pE lO v)[4]? = some (stdPiece (regOdo S pO pE (regsAt v).2 false) (q0Off v .q1Plus) (q0Aff v .q1Plus)) ∧
    (tileEvenPieces S pO pE lO v)[5]? =
      some (stdPiece (regOdo S pO pE (regsAt v).2 false) (q0Off v .q1Minus) (q0Aff v .q1Minus)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [tileEvenPieces]

/-- A copy of the odd register on the left string of the even child of `v` (an entry `e`, possibly the short odd L-correction of
`v` without its last letter after a `2`, of sign `b` with `(W_1 == b) = false`): on the left string of the odd register `u1` it is
the odd tile odometer of `u1` up to a constant. -/
theorem entryP_strEq (D : JointData) (hlS : D.lSides = paperLSides) (f : Word → JSlice) (v u1 x : Word)
    (hreg : regsAt v = (some u1, some x)) (hv : ¬ IsBase v) (hgood : GoodBelow D f v.length) (o : PartialOdometer)
    (hR : RespectsPieces o (tileEvenPieces D.S (fun u => (below f v u).tOdd) (fun u => (below f v u).tEven)
      (fun u => (below f v u).lOdd) v)) (e : ℕ) (b c : Bool) (s a : Site)
    (he : (tileEvenPieces D.S (fun u => (below f v u).tOdd) (fun u => (below f v u).tEven)
      (fun u => (below f v u).lOdd) v)[e]? = some (stdPiece (if c then (below f v v.dropLast).lOdd b false
        else regOdo D.S (fun u => (below f v u).tOdd) (fun u => (below f v u).tEven) (regsAt v).1 true) s a))
    (hc : c = true → v.getLast? = some Digit.two ∧ (W1Odd v == b) = false) :
    StrEq o (f u1).tOdd (vRevStringAt (vWordOf u1 false).reverse 0) s a := by
  have hl1 : u1.length < v.length := regsAt_lt v u1 (Or.inl (by rw [hreg]))
  have hb1 : below f v u1 = f u1 := by simp only [below, if_pos hl1]
  obtain ⟨hS1, -⟩ := hgood u1 hl1
  have hR1 := (WeakStepAssembly.slice_respects D f u1 hS1).1
  cases c
  · simp only [Bool.false_eq_true, if_false, hreg, regOdo, hb1] at he
    exact strEq_of_placed (placedEqA_of_respects hR he) (fun y hy => side_mem_dom hR1 .vMinus hy)
  · obtain ⟨h2, hWb⟩ := hc rfl
    simp only [if_true] at he
    have hvd : v = v.dropLast ++ [Digit.two] := SameParentAlt.eq_snoc_of_getLast v Digit.two h2
    have hu1 : u1 = v.dropLast := by
      have := ConnectedAltL.regs_pre_fst v.dropLast Digit.two (by decide)
      rw [← hvd, hreg] at this
      exact Option.some.inj this
    subst hu1
    have hdef := JointRot.oddLDefined_dropLast hv h2
    have hLP := ((hgood v.dropLast hl1).1.2.2.2).1 b false hdef
    rw [hlS] at hLP
    have hWd : W1Odd v.dropLast = W1Odd v := by
      conv_rhs => rw [hvd]
      simp [W1Odd, JointRot.phase_snoc_two]
    obtain ⟨-, cL, hcL⟩ := hLP.2
    obtain ⟨bL, hbL⟩ := placedEqA_of_respects hR he
    rw [hb1] at hbL
    refine ⟨cL + bL, fun y hy => ?_⟩
    have hy' : y ∈ placedSites (sideString (hWordOf v.dropLast false) (vWordOf v.dropLast false) 0 .vMinus) := hy
    obtain ⟨hyL, -, hyv⟩ := hcL .vMinus (by simp [paperLSides, hWd, hWb]) y hy'
    obtain ⟨m1, e1⟩ := hbL y hyL
    refine ⟨m1, ?_⟩
    rw [e1, hyv]
    ring

/-! ### The nested copies on the left string -/

theorem posVE (pre : Word) (h0 : trailingCount Digit.three pre = 0) (hb : W1Odd pre = false) (k : ℕ) :
    q0Off (wk pre k) .q1Plus = 0 ∧ q0Aff (wk pre k) .q1Plus = 0 ∧
      q0Off (wk pre k) .p1DMinus = ePos pre (2 * k) ∧ q0Aff (wk pre k) .p1DMinus = eAffB pre (2 * k) ∧
      q0Off (wk pre k) .p1DMinus + vP2 (wk pre k) = ePos pre (2 * k + 1) ∧
      q0Aff (wk pre k) .p1DMinus + aP2 (wk pre k) = eAffB pre (2 * k + 1) ∧ eBr pre k = 0 ∧ eBrA pre k = 0 := by
  refine ⟨?_, lv_aQPlus pre h0 k, ?_, ?_, ?_, ?_, by simp [eBr, hb], by simp [eBrA, hb]⟩
  · rw [lv_q1Plus pre h0]; simp [hb]
  · rw [lv_p1DMinus pre h0]; simp [ePos, hb]
  · rw [lv_aDMinus pre h0]; simp [eAffB, hb]
  · rw [lv_p1DMinus pre h0, lv_vP2 pre h0]
    simp only [ePos, hb, Bool.false_eq_true, if_false]
    ext <;> (simp; try ring)
  · rw [lv_aDMinus pre h0, lv_aP2 pre h0]
    simp only [eAffB, hb, Bool.false_eq_true, if_false]
    ext <;> (simp; try ring)

theorem posVO (pre : Word) (h0 : trailingCount Digit.three pre = 0) (hb : W1Odd pre = true) (k : ℕ) :
    q0Off (wk pre k) .p1DPlus = ePos pre 0 ∧ q0Aff (wk pre k) .p1DPlus = eAffB pre 0 ∧
      q0Off (wk pre k) .p1DPlus + vP2 (wk pre k) = ePos pre 1 ∧
      q0Aff (wk pre k) .p1DPlus + aP2 (wk pre k) = eAffB pre 1 ∧
      q0Off (wk pre k) .q1Minus = (2 : ℤ) • eB pre ∧ q0Aff (wk pre k) .q1Minus = (2 : ℤ) • aP2 pre ∧
      eBr pre k = ((2 * k + 2 : ℕ) : ℤ) • eB pre ∧ eBrA pre k = ((2 * k + 2 : ℕ) : ℤ) • aP2 pre := by
  rw [lv_p1DPlus pre h0, lv_aDPlus pre h0, lv_q1Minus pre h0, lv_aQMinus pre h0, lv_vP2 pre h0, lv_aP2 pre h0]
  simp [ePos, eAffB, eBr, eBrA, hb]

theorem ePos_add2 (pre : Word) (m : ℕ) : ePos pre (m + 2) = ePos pre m + (2 : ℤ) • eB pre := by
  simp only [ePos]; push_cast; rw [add_smul]; abel

theorem eAffB_add2 (pre : Word) (m : ℕ) : eAffB pre (m + 2) = (2 : ℤ) • aP2 pre + eAffB pre m := by
  simp only [eAffB]; push_cast; rw [add_smul]; abel

/-- **The nested copies on the left string of the even child of `pre 3^k`**: an odometer respecting the even decomposition of
`pre 3^k` contains, on the left string of the odd register `u1` of `pre`, its odd tile odometer at each `ePos pre m`
(`m ≤ 2k+1`) with the affine factor `eAffB pre m`, and the even register `u2` at `eBr pre k`; these copies cover the left string of
the child. -/
theorem nestedVE (D : JointData) (hlS : D.lSides = paperLSides) (f : Word → JSlice) (pre : Word) (hpre : ¬ IsBase pre)
    (h0 : trailingCount Digit.three pre = 0) (u1 u2 : Word) (hreg : regsAt pre = (some u1, some u2)) :
    ∀ (k : ℕ) (o : PartialOdometer), GoodBelow D f (wk pre k).length →
      RespectsPieces o (tileEvenPieces D.S (fun u => (below f (wk pre k) u).tOdd) (fun u => (below f (wk pre k) u).tEven)
        (fun u => (below f (wk pre k) u).lOdd) (wk pre k)) →
      (∀ m ≤ 2 * k + 1, StrEq o (f u1).tOdd (vRevStringAt (vWordOf u1 false).reverse 0) (ePos pre m) (eAffB pre m)) ∧
      PlacedEqA o (f u2).tEven (eBr pre k) (eBrA pre k) ∧
      ∀ z ∈ placedSites (vRevStringAt (vWordOf (wk pre k) true).reverse 0),
        (∃ m ≤ 2 * k + 1, z - ePos pre m ∈ placedSites (vRevStringAt (vWordOf u1 false).reverse 0)) ∨
          z - eBr pre k ∈ placedSites (vRevStringAt (vWordOf u2 true).reverse 0) := by
  have hl1 : u1.length < pre.length := regsAt_lt pre u1 (Or.inl (by rw [hreg]))
  have hl2 : u2.length < pre.length := regsAt_lt pre u2 (Or.inr (by rw [hreg]))
  intro k
  induction k with
  | zero =>
    intro o hgood hR
    have hr0 : regsAt (wk pre 0) = (some u1, some u2) := by simpa [wk] using hreg
    have hnb : ¬ IsBase (wk pre 0) := by simpa [wk] using hpre
    have hW0 : W1Odd (wk pre 0) = W1Odd pre := by simp [wk]
    have hl1' : u1.length < (wk pre 0).length := by simpa [wk] using hl1
    have hl2' : u2.length < (wk pre 0).length := by simpa [wk] using hl2
    have hb1 : below f (wk pre 0) u1 = f u1 := by simp only [below, if_pos hl1']
    have hb2 : below f (wk pre 0) u2 = f u2 := by simp only [below, if_pos hl2']
    obtain ⟨hS1, -⟩ := hgood u1 hl1'
    have hR1 := (WeakStepAssembly.slice_respects D f u1 hS1).1
    have hin : ∀ y ∈ placedSites (vRevStringAt (vWordOf u1 false).reverse 0), y ∈ (f u1).tOdd.dom :=
      fun y hy => side_mem_dom hR1 .vMinus hy
    obtain ⟨e0, e1, e2, e3, e4, e5⟩ := tEP_e D.S (fun u => (below f (wk pre 0) u).tOdd)
      (fun u => (below f (wk pre 0) u).tEven) (fun u => (below f (wk pre 0) u).lOdd) (wk pre 0)
    have hsp := lsplit (wk pre 0) u1 u2 hr0
    cases hb : W1Odd pre
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := posVE pre h0 hb 0
      have q2 := entryP_strEq D hlS f (wk pre 0) u1 u2 hr0 hnb hgood o hR 2 true _ _ _ e2
        (fun hc => ⟨by simpa using hc, by simp [hW0, hb]⟩)
      rw [a3, a4] at q2
      rw [hr0, a5, a6] at e3
      simp only [regOdo, hb1] at e3
      have q3 := strEq_of_placed (placedEqA_of_respects hR e3) hin
      rw [hr0, a1, a2] at e4
      simp only [regOdo, hb2] at e4
      have hsp' := hsp.1 (by rw [hW0, hb])
      rw [a5] at hsp'
      rw [a3, a1] at hsp'
      refine ⟨fun m hm => ?_, by rw [a7, a8]; exact placedEqA_of_respects hR e4, fun z hz => ?_⟩
      · rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
        · exact q2
        · exact q3
      · rcases hsp' z hz with h | h | h
        · right; rw [a7]; exact h
        · exact Or.inl ⟨0, by omega, h⟩
        · exact Or.inl ⟨1, by omega, h⟩
    · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := posVO pre h0 hb 0
      have q1 := entryP_strEq D hlS f (wk pre 0) u1 u2 hr0 hnb hgood o hR 1 false _ _ _ e1
        (fun hc => ⟨by simpa using hc, by simp [hW0, hb]⟩)
      rw [b3, b4] at q1
      rw [hr0, b1, b2] at e0
      simp only [regOdo, hb1] at e0
      have q0 := strEq_of_placed (placedEqA_of_respects hR e0) hin
      rw [hr0, b5, b6] at e5
      simp only [regOdo, hb2] at e5
      have hsp' := hsp.2 (by rw [hW0, hb])
      rw [b3] at hsp'
      rw [b1, b5] at hsp'
      have hbr : eBr pre 0 = (2 : ℤ) • eB pre ∧ eBrA pre 0 = (2 : ℤ) • aP2 pre := by
        rw [b7, b8]; norm_num
      refine ⟨fun m hm => ?_, by rw [hbr.1, hbr.2]; exact placedEqA_of_respects hR e5, fun z hz => ?_⟩
      · rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
        · exact q0
        · exact q1
      · rcases hsp' z hz with h | h | h
        · exact Or.inl ⟨0, by omega, h⟩
        · exact Or.inl ⟨1, by omega, h⟩
        · right; rw [hbr.1]; exact h
  | succ k ih =>
    intro o hgood hR
    obtain ⟨hnb, hr1, hW1, -, -⟩ := LSidesEvenK.wk_facts pre hpre (k + 1)
    obtain ⟨hnb', hrk, -, -, -⟩ := LSidesEvenK.wk_facts pre hpre k
    have hws := LSidesEvenK.wk_succ pre k
    have hlt : (wk pre k).length < (wk pre (k + 1)).length := by rw [hws]; simp
    have hrs : regsAt (wk pre (k + 1)) = (some u1, some (wk pre k)) := by
      rw [hws, LSidesEvenK.regsAt_snoc_three, hrk, hreg]
    have hl1' : u1.length < (wk pre (k + 1)).length := lt_of_lt_of_le hl1 (by simp [wk])
    have hb1 : below f (wk pre (k + 1)) u1 = f u1 := by simp only [below, if_pos hl1']
    have hbk : below f (wk pre (k + 1)) (wk pre k) = f (wk pre k) := by simp only [below, if_pos hlt]
    obtain ⟨hS1, -⟩ := hgood u1 hl1'
    have hR1 := (WeakStepAssembly.slice_respects D f u1 hS1).1
    have hin : ∀ y ∈ placedSites (vRevStringAt (vWordOf u1 false).reverse 0), y ∈ (f u1).tOdd.dom :=
      fun y hy => side_mem_dom hR1 .vMinus hy
    have hnc : decide ((wk pre (k + 1)).getLast? = some Digit.two) = true → False := by
      intro h; rw [hws] at h; simp at h
    obtain ⟨e0, e1, e2, e3, e4, e5⟩ := tEP_e D.S (fun u => (below f (wk pre (k + 1)) u).tOdd)
      (fun u => (below f (wk pre (k + 1)) u).tEven) (fun u => (below f (wk pre (k + 1)) u).lOdd) (wk pre (k + 1))
    have hgood' : GoodBelow D f (wk pre k).length := fun u hu => hgood u (lt_trans hu hlt)
    have hRk : RespectsPieces (f (wk pre k)).tEven (tileEvenPieces D.S (fun u => (below f (wk pre k) u).tOdd)
        (fun u => (below f (wk pre k) u).tEven) (fun u => (below f (wk pre k) u).lOdd) (wk pre k)) :=
      (((hgood (wk pre k) hlt).1.2.2.1).2.1 hnb').2.1
    obtain ⟨hn, hbr, hcov⟩ := ih (f (wk pre k)).tEven hgood' hRk
    have hsp := lsplit (wk pre (k + 1)) u1 (wk pre k) hrs
    cases hb : W1Odd pre
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := posVE pre h0 hb (k + 1)
      have a7' := (posVE pre h0 hb k).2.2.2.2.2.2.1
      have a8' := (posVE pre h0 hb k).2.2.2.2.2.2.2
      have q2 := entryP_strEq D hlS f (wk pre (k + 1)) u1 (wk pre k) hrs hnb hgood o hR 2 true _ _ _ e2
        (fun hc => absurd hc (fun h => hnc h))
      rw [a3, a4] at q2
      rw [hrs, a5, a6] at e3
      simp only [regOdo, hb1] at e3
      have q3 := strEq_of_placed (placedEqA_of_respects hR e3) hin
      rw [hrs, a1, a2] at e4
      simp only [regOdo, hbk] at e4
      have hQ := placedEqA_of_respects hR e4
      have hsp' := hsp.1 (by rw [hW1, hb])
      rw [a5] at hsp'
      rw [a3, a1] at hsp'
      simp only [sub_zero] at hsp'
      rw [a7'] at hbr hcov
      rw [a8'] at hbr
      simp only [sub_zero] at hcov
      refine ⟨fun m hm => ?_, by rw [a7, a8]; simpa using placedEqA_trans hQ hbr, fun z hz => ?_⟩
      · by_cases hmk : m ≤ 2 * k + 1
        · simpa using strEq_trans hQ (hn m hmk)
        · rcases (show m = 2 * (k + 1) ∨ m = 2 * (k + 1) + 1 by omega) with rfl | rfl
          · exact q2
          · exact q3
      · rcases hsp' z hz with h | h | h
        · rcases hcov _ h with ⟨m, hm, hm'⟩ | hbz
          · exact Or.inl ⟨m, by omega, hm'⟩
          · right; rw [a7, sub_zero]; exact hbz
        · exact Or.inl ⟨2 * (k + 1), by omega, h⟩
        · exact Or.inl ⟨2 * (k + 1) + 1, by omega, h⟩
    · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := posVO pre h0 hb (k + 1)
      have b7' := (posVO pre h0 hb k).2.2.2.2.2.2.1
      have b8' := (posVO pre h0 hb k).2.2.2.2.2.2.2
      have q1 := entryP_strEq D hlS f (wk pre (k + 1)) u1 (wk pre k) hrs hnb hgood o hR 1 false _ _ _ e1
        (fun hc => absurd hc (fun h => hnc h))
      rw [b3, b4] at q1
      rw [hrs, b1, b2] at e0
      simp only [regOdo, hb1] at e0
      have q0 := strEq_of_placed (placedEqA_of_respects hR e0) hin
      rw [hrs, b5, b6] at e5
      simp only [regOdo, hbk] at e5
      have hQ := placedEqA_of_respects hR e5
      have hsp' := hsp.2 (by rw [hW1, hb])
      rw [b3] at hsp'
      rw [b1, b5] at hsp'
      refine ⟨fun m hm => ?_, ?_, fun z hz => ?_⟩
      · rcases m with _ | _ | m
        · exact q0
        · exact q1
        · rw [show m + 1 + 1 = m + 2 from rfl, ePos_add2, eAffB_add2]
          exact strEq_trans hQ (hn m (by omega))
      · rw [b7, b8]
        have := placedEqA_trans hQ hbr
        rw [b7', b8'] at this
        convert this using 1 <;> ext <;> (simp; try ring)
      · rcases hsp' z hz with h | h | h
        · exact Or.inl ⟨0, by omega, h⟩
        · exact Or.inl ⟨1, by omega, h⟩
        · rcases hcov _ h with ⟨m, hm, hm'⟩ | hbz
          · left
            refine ⟨m + 2, by omega, ?_⟩
            rw [ePos_add2]; convert hm' using 1; ext <;> (simp; try ring)
          · right
            rw [b7]; rw [b7'] at hbz
            convert hbz using 1
            ext <;> (simp; try ring)

/-! ### The heads and the bridge of the even L-correction on the left string -/

set_option hygiene false in
/-- Unfolds a position of the even L-correction of `u` (prefix `v d`, `d ≠ 3`) into the parents of `v`. -/
macro "eh_alg" : tactic => `(tactic| (
  rw [TileHalfTurnL.parents_strip_three u]
  rw [TileHalfTurnL.w1Odd_strip_three u] at *
  rw [hpre] at hb ⊢
  cases d with
  | three => exact absurd rfl hd
  | one =>
    simp only [W1Odd, JointRot.phase_snoc_one, CeilWords.parentsAt_snoc_one, List.getLast?_append,
      List.getLast?_singleton, Option.some_or, Option.some.injEq, reduceCtorEq, decide_false] at hb ⊢
    rcases Bool.eq_false_or_eq_true (phase v == 1) with hW | hW <;>
    simp only [hW, evenKCoeff, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false, beq_self_eq_true,
      Bool.true_eq_false] at hb ⊢ <;> ext <;>
    simp [SurgicalAlt.coeffOff, SurgicalAlt.coeffAffine, texV1Odd, texV1Even, texV2, offsetA, Parents.current,
      Parents.combine, W1Odd, hW] <;> ring
  | two =>
    simp only [W1Odd, JointRot.phase_snoc_two, CeilWords.parentsAt_snoc_two, List.getLast?_append,
      List.getLast?_singleton, Option.some_or, Option.some.injEq, decide_true] at hb ⊢
    rcases Bool.eq_false_or_eq_true (phase v == 1) with hW | hW <;>
    simp only [hW, evenKCoeff, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false, beq_self_eq_true,
      Bool.true_eq_false] at hb ⊢ <;> ext <;>
    simp [SurgicalAlt.coeffOff, SurgicalAlt.coeffAffine, texV1Odd, texV1Even, texV2, offsetA, Parents.current,
      Parents.combine, W1Odd, hW] <;> ring))

theorem headPosE (u v : Word) (d : Digit) (hd : d ≠ Digit.three) (hpre : stripTrailing Digit.three u = v ++ [d])
    (hb : W1Odd (stripTrailing Digit.three u) = false) (i : ℕ) :
    ConnectedAltL.eHeadPos u true i + SurgicalAlt.altOffsetS v = ePos (stripTrailing Digit.three u) i := by
  simp only [ConnectedAltL.eHeadPos, evenLInitOff, q0Off, SurgicalDict.offsetQ0, altOff, vP1, vP2, vQ1, vQ2, ePos, eB,
    eV, SurgicalAlt.altOffsetS, if_true]
  eh_alg

theorem headPosO (u v : Word) (d : Digit) (hd : d ≠ Digit.three) (hpre : stripTrailing Digit.three u = v ++ [d])
    (hb : W1Odd (stripTrailing Digit.three u) = true) (i : ℕ) :
    ConnectedAltL.eHeadPos u false i + SurgicalAlt.altOffsetS v + (i : ℤ) • eB (stripTrailing Digit.three u) =
      ePos (stripTrailing Digit.three u) (2 * trailingCount Digit.three u + 1) := by
  simp only [ConnectedAltL.eHeadPos, evenLInitOff, q0Off, SurgicalDict.offsetQ0, altOff, vP1, vP2, vQ1, vQ2, ePos, eB,
    eV, SurgicalAlt.altOffsetS, if_false, Bool.false_eq_true]
  eh_alg

theorem headAffE (u v : Word) (d : Digit) (hd : d ≠ Digit.three) (hpre : stripTrailing Digit.three u = v ++ [d])
    (hb : W1Odd (stripTrailing Digit.three u) = false) (i : ℕ) :
    TileHalfTurnL.eAffAt u true (TileHalfTurnL.eHeadC u true i) + (if W1Odd v then aP2 v else 0) =
      eAffB (stripTrailing Digit.three u) i := by
  simp only [TileHalfTurnL.eAffAt, TileHalfTurnL.eHeadC, evenLInitAff, q0Aff, pairAffine, aP2, aQ2, altAff, eAffB,
    if_true]
  eh_alg

theorem headAffO (u v : Word) (d : Digit) (hd : d ≠ Digit.three) (hpre : stripTrailing Digit.three u = v ++ [d])
    (hb : W1Odd (stripTrailing Digit.three u) = true) (i : ℕ) :
    TileHalfTurnL.eAffAt u false (TileHalfTurnL.eHeadC u false i) + (if W1Odd v then aP2 v else 0) +
        (i : ℤ) • aP2 (stripTrailing Digit.three u) =
      eAffB (stripTrailing Digit.three u) (2 * trailingCount Digit.three u + 1) := by
  simp only [TileHalfTurnL.eAffAt, TileHalfTurnL.eHeadC, evenLInitAff, q0Aff, pairAffine, aP2, aQ2, altAff, eAffB,
    if_false, Bool.false_eq_true]
  eh_alg

theorem bridgeE (u v : Word) (d : Digit) (hd : d ≠ Digit.three) (hpre : stripTrailing Digit.three u = v ++ [d])
    (hb : W1Odd (stripTrailing Digit.three u) = false) :
    TileHalfTurnL.eBridgePos u true = eBr (stripTrailing Digit.three u) (trailingCount Digit.three u) ∧
      TileHalfTurnL.eAffAt u true (TileHalfTurnL.eBridgeC u true) =
        eBrA (stripTrailing Digit.three u) (trailingCount Digit.three u) := by
  constructor
  · simp only [TileHalfTurnL.eBridgePos, evenLInitOff, q0Off, SurgicalDict.offsetQ0, altOff, vP1, vP2, vQ1, vQ2, eBr,
      eB, if_true]
    eh_alg
  · simp only [TileHalfTurnL.eAffAt, TileHalfTurnL.eBridgeC, evenLInitAff, q0Aff, pairAffine, aP2, altAff, eBrA,
      if_true]
    eh_alg

theorem bridgeO (u v : Word) (d : Digit) (hd : d ≠ Digit.three) (hpre : stripTrailing Digit.three u = v ++ [d])
    (hb : W1Odd (stripTrailing Digit.three u) = true) :
    TileHalfTurnL.eBridgePos u false = eBr (stripTrailing Digit.three u) (trailingCount Digit.three u) ∧
      TileHalfTurnL.eAffAt u false (TileHalfTurnL.eBridgeC u false) =
        eBrA (stripTrailing Digit.three u) (trailingCount Digit.three u) := by
  constructor
  · simp only [TileHalfTurnL.eBridgePos, evenLInitOff, q0Off, SurgicalDict.offsetQ0, altOff, vP1, vP2, vQ1, vQ2, eBr,
      eB, if_false, Bool.false_eq_true]
    eh_alg
  · simp only [TileHalfTurnL.eAffAt, TileHalfTurnL.eBridgeC, evenLInitAff, q0Aff, pairAffine, aP2, altAff, eBrA,
      if_false, Bool.false_eq_true]
    eh_alg

/-! ### One constant on the left string -/

theorem pre_split3 (pre : Word) (hpre : ¬ IsBase pre) (h0 : trailingCount Digit.three pre = 0) :
    ∃ v d, d ≠ Digit.three ∧ pre = v ++ [d] := by
  have hne : pre ≠ [] := fun h => hpre (Or.inl h)
  refine ⟨pre.dropLast, pre.getLast hne, fun hd => ?_, (List.dropLast_append_getLast hne).symm⟩
  have e := List.dropLast_append_getLast hne
  rw [hd] at e
  rw [← e, JointRot.trailingCount_snoc, if_pos rfl] at h0
  omega

/-- The head of the even L-correction of sign `!W_1` on the copy `m` of the left string. -/
def eIdx (pre : Word) (k m : ℕ) : ℕ := if W1Odd pre then 2 * k + 1 - m else m

theorem ehead_at (pre v : Word) (d : Digit) (hd : d ≠ Digit.three) (hvd : pre = v ++ [d])
    (h0 : trailingCount Digit.three pre = 0) (k m : ℕ) (hm : m ≤ 2 * k + 1) :
    ConnectedAltL.eHeadPos (wk pre k) (!W1Odd pre) (eIdx pre k m) + SurgicalAlt.altOffsetS v = ePos pre m ∧
      TileHalfTurnL.eAffAt (wk pre k) (!W1Odd pre) (TileHalfTurnL.eHeadC (wk pre k) (!W1Odd pre) (eIdx pre k m)) +
        (if W1Odd v then aP2 v else 0) = eAffB pre m ∧ eIdx pre k m < 2 * (k + 1) := by
  obtain ⟨ht, hs⟩ := wk_trailing pre h0 k
  have hpre' : stripTrailing Digit.three (wk pre k) = v ++ [d] := by rw [hs, hvd]
  cases hb : W1Odd pre
  · have e1 := headPosE (wk pre k) v d hd hpre' (by rw [hs, hb]) m
    have e2 := headAffE (wk pre k) v d hd hpre' (by rw [hs, hb]) m
    rw [hs] at e1 e2
    simp only [eIdx, hb, Bool.not_false, Bool.false_eq_true, if_false]
    exact ⟨e1, e2, by omega⟩
  · have e1 := headPosO (wk pre k) v d hd hpre' (by rw [hs, hb]) (2 * k + 1 - m)
    have e2 := headAffO (wk pre k) v d hd hpre' (by rw [hs, hb]) (2 * k + 1 - m)
    rw [hs, ht] at e1 e2
    simp only [eIdx, hb, Bool.not_true, if_true]
    refine ⟨?_, ?_, by omega⟩
    · have ep : ePos pre (2 * k + 1) = ePos pre m + ((2 * k + 1 - m : ℕ) : ℤ) • eB pre := by
        simp only [ePos]; rw [Nat.cast_sub hm]; ext <;> (simp; try ring)
      rw [ep] at e1
      exact add_right_cancel e1
    · have ea : eAffB pre (2 * k + 1) = eAffB pre m + ((2 * k + 1 - m : ℕ) : ℤ) • aP2 pre := by
        simp only [eAffB]; rw [Nat.cast_sub hm]; ext <;> (simp; try ring)
      rw [ea] at e2
      exact add_right_cancel e2

/-- **The left side of the elongated even L-correction of sign `!W_1` after trailing `3`s** (`lemma:l_correc_properties` (2),
vertical part): for `w = pre 3^k` with `pre` not a base word and not ending in `3`, given the agreement of the alternate and
standard odd odometers of the odd register `u1` of `pre` on its left string (`AltStdLeft.alt_std_left`), the glued elongated
L-corrected odometer of sign `!W_1` and the tile odometer of the even child differ by one constant on the left string of the
child. -/
theorem evenL_left_k (D : JointData) (hlS : D.lSides = paperLSides) (f : Word → JSlice) (pre : Word)
    (hpre : ¬ IsBase pre) (h0 : trailingCount Digit.three pre = 0) (u1 u2 : Word) (hreg : regsAt pre = (some u1, some u2))
    (hAS : ∃ d : ℤ, ∀ y ∈ placedSites (vRevStringAt (vWordOf u1 false).reverse 0),
      y + SurgicalAlt.altOffsetS u1 ∈ (f u1).aOdd.dom ∧ y ∈ (f u1).tOdd.dom ∧
      (f u1).aOdd.val (y + SurgicalAlt.altOffsetS u1) = (f u1).tOdd.val y + (if W1Odd u1 then dotS (aP2 u1) y else 0) + d)
    (k : ℕ) (hgood : GoodBelow D f (wk pre k).length) (wo we wao wae tod tev aod aev : PartialOdometer)
    (hT : TilePart D (below f (wk pre k)) (wk pre k) wo we wao wae tod tev aod aev) (κ : ℕ → ℤ)
    (hag : PiecesAgree (LStepAssembly.evenPs D f (wk pre k) (!W1Odd pre) true) κ) :
    ∃ c : ℤ, ∀ x ∈ placedSites (sideString (hWordOf (wk pre k) true) (vWordOf (wk pre k) true) 0 .vMinus),
      x ∈ (gluedOdo (LStepAssembly.evenPs D f (wk pre k) (!W1Odd pre) true) κ).dom ∧ x ∈ tev.dom ∧
        (gluedOdo (LStepAssembly.evenPs D f (wk pre k) (!W1Odd pre) true) κ).val x = tev.val x + c := by
  obtain ⟨v, d, hd, hvd⟩ := pre_split3 pre hpre h0
  have hu1 : u1 = v := by
    have := ConnectedAltL.regs_pre_fst v d hd
    rw [← hvd, hreg] at this
    exact Option.some.inj this
  rw [← hu1] at hvd
  obtain ⟨hnb, -, -, -, -⟩ := LSidesEvenK.wk_facts pre hpre k
  obtain ⟨hn, hbr, hcov⟩ := nestedVE D hlS f pre hpre h0 u1 u2 hreg k tev hgood (hT.2.1 hnb).2.1
  have hl1 : u1.length < (wk pre k).length :=
    lt_of_lt_of_le (regsAt_lt pre u1 (Or.inl (by rw [hreg]))) (by simp [wk])
  have hl2 : u2.length < (wk pre k).length :=
    lt_of_lt_of_le (regsAt_lt pre u2 (Or.inr (by rw [hreg]))) (by simp [wk])
  have hb1 : below f (wk pre k) u1 = f u1 := by simp only [below, if_pos hl1]
  have hb2 : below f (wk pre k) u2 = f u2 := by simp only [below, if_pos hl2]
  obtain ⟨dA, hdA⟩ := hAS
  obtain ⟨ht, hs⟩ := wk_trailing pre h0 k
  have hregB : (!(stripTrailing Digit.three (wk pre k)).isEmpty &&
      (stripTrailing Digit.three (wk pre k)).all (fun d => decide (d = Digit.two))) = false := by
    rw [hs]
    by_contra hc
    simp only [Bool.not_eq_false, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
      decide_eq_true_eq] at hc
    exact hpre (Or.inr (Or.inr hc.2))
  have hL := TileHalfTurnL.eLP_eq D.S (fun u => (below f (wk pre k) u).tOdd) (fun u => (below f (wk pre k) u).tEven)
    (fun u => (below f (wk pre k) u).aOdd) (fun u => (below f (wk pre k) u).aEven) (wk pre k) (!W1Odd pre) true hregB
  rw [hs, ht, hreg] at hL
  simp only [regOdo, hb1, hb2] at hL
  obtain ⟨ebr1, ebr2⟩ : TileHalfTurnL.eBridgePos (wk pre k) (!W1Odd pre) = eBr pre k ∧
      TileHalfTurnL.eAffAt (wk pre k) (!W1Odd pre) (TileHalfTurnL.eBridgeC (wk pre k) (!W1Odd pre)) = eBrA pre k := by
    have hpre' : stripTrailing Digit.three (wk pre k) = u1 ++ [d] := by rw [hs, hvd]
    cases hb : W1Odd pre
    · have := bridgeE (wk pre k) u1 d hd hpre' (by rw [hs, hb])
      rw [hs, ht] at this
      simpa using this
    · have := bridgeO (wk pre k) u1 d hd hpre' (by rw [hs, hb])
      rw [hs, ht] at this
      simpa using this
  have hLb : (LStepAssembly.evenPs D f (wk pre k) (!W1Odd pre) true)[k + 1]? =
      some (stdPiece (f u2).tEven (eBr pre k) (eBrA pre k)) := by
    unfold LStepAssembly.evenPs
    rw [hL, TileHalfTurnL.get_mid _ _ _ (by simp), ebr1, ebr2]
  have hLh : ∀ m ≤ 2 * k + 1, (LStepAssembly.evenPs D f (wk pre k) (!W1Odd pre) true)[k + 1 + 1 + eIdx pre k m]? =
      some (stdPiece (f u1).aOdd (ePos pre m - SurgicalAlt.altOffsetS u1)
        (eAffB pre m - (if W1Odd u1 then aP2 u1 else 0))) := by
    intro m hm
    obtain ⟨e1, e2, e3⟩ := ehead_at pre u1 d hd hvd h0 k m hm
    have eH : ConnectedAltL.eHeadPos (wk pre k) (!W1Odd pre) (eIdx pre k m) =
        ePos pre m - SurgicalAlt.altOffsetS u1 := by rw [← e1]; abel
    have eA : TileHalfTurnL.eAffAt (wk pre k) (!W1Odd pre) (TileHalfTurnL.eHeadC (wk pre k) (!W1Odd pre) (eIdx pre k m)) =
        eAffB pre m - (if W1Odd u1 then aP2 u1 else 0) := by rw [← e2]; abel
    unfold LStepAssembly.evenPs
    rw [hL, TileHalfTurnL.get_right _ _ _ (by simp), List.getElem?_map, List.getElem?_range (by simpa using e3)]
    simp only [Option.map_some, eH, eA]
  choose! bq hbq using hn
  obtain ⟨bB, hbB⟩ := hbr
  obtain ⟨cH, hcH⟩ : ∃ cH : ℕ → ℤ, ∀ m, cH m = κ (k + 1 + 1 + eIdx pre k m) + dA - bq m -
      (if W1Odd u1 then dotS (aP2 u1) (ePos pre m) else 0) := ⟨_, fun m => rfl⟩
  have gh : ∀ m ≤ 2 * k + 1, ∀ y ∈ placedSites (vRevStringAt (vWordOf u1 false).reverse 0),
      y + ePos pre m ∈ (gluedOdo (LStepAssembly.evenPs D f (wk pre k) (!W1Odd pre) true) κ).dom ∧
        y + ePos pre m ∈ tev.dom ∧
        (gluedOdo (LStepAssembly.evenPs D f (wk pre k) (!W1Odd pre) true) κ).val (y + ePos pre m) =
          tev.val (y + ePos pre m) + cH m := by
    intro m hm y hy
    obtain ⟨hya, -, hyv⟩ := hdA y hy
    have hlh := hLh m hm
    have hp : y + ePos pre m ∈ (stdPiece (f u1).aOdd (ePos pre m - SurgicalAlt.altOffsetS u1)
        (eAffB pre m - (if W1Odd u1 then aP2 u1 else 0))).placed :=
      Finset.mem_image.2 ⟨y + SurgicalAlt.altOffsetS u1, hya,
        show y + SurgicalAlt.altOffsetS u1 + (ePos pre m - SurgicalAlt.altOffsetS u1) = y + ePos pre m by abel⟩
    obtain ⟨ht', hv⟩ := hbq m hm y hy
    refine ⟨LSidesEven.mem_pieceUnion_of hlh hp, ht', ?_⟩
    rw [LSidesEven.glued_val _ κ hag _ _ hlh _ hp (by simp [stdPiece]), hv, hcH]
    have hsub : y + ePos pre m - (ePos pre m - SurgicalAlt.altOffsetS u1) = y + SurgicalAlt.altOffsetS u1 := by abel
    simp only [pieceVal, stdPiece, hsub, hyv]
    cases hv1 : W1Odd u1 <;>
      simp only [Bool.false_eq_true, if_true, if_false, dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.fst_zero, Prod.snd_zero] <;> ring
  have gb : ∀ y ∈ (f u2).tEven.dom,
      y + eBr pre k ∈ (gluedOdo (LStepAssembly.evenPs D f (wk pre k) (!W1Odd pre) true) κ).dom ∧
        y + eBr pre k ∈ tev.dom ∧
        (gluedOdo (LStepAssembly.evenPs D f (wk pre k) (!W1Odd pre) true) κ).val (y + eBr pre k) =
          tev.val (y + eBr pre k) + (κ (k + 1) - bB) := by
    intro y hy
    have hp : y + eBr pre k ∈ (stdPiece (f u2).tEven (eBr pre k) (eBrA pre k)).placed :=
      Finset.mem_image.2 ⟨y, hy, rfl⟩
    obtain ⟨ht', hv⟩ := hbB y hy
    refine ⟨LSidesEven.mem_pieceUnion_of hLb hp, ht', ?_⟩
    rw [LSidesEven.glued_val _ κ hag _ _ hLb _ hp (by simp [stdPiece]), hv]
    simp only [pieceVal, stdPiece, add_sub_cancel_right]
    ring
  -- the ends of the left strings of the registers
  have hpo : (parentsAt pre).odd = StandardClause.fracOdd u1 := (WeakStepAssembly.regsAt_parents pre).1 u1 (by rw [hreg])
  have hpe : (parentsAt pre).even = StandardClause.fracEven u2 :=
    (WeakStepAssembly.regsAt_parents pre).2 u2 (by rw [hreg])
  obtain ⟨l0, lB⟩ := left_ends_odd u1
  obtain ⟨m0, mV⟩ := left_ends_even u2
  have lB' : eB pre + ((1 : ℤ), (0 : ℤ)) ∈ placedSites (vRevStringAt (vWordOf u1 false).reverse 0) := by
    simp only [eB, hpo]; exact lB
  have mV' : eV pre + ((1 : ℤ), (0 : ℤ)) ∈ placedSites (vRevStringAt (vWordOf u2 true).reverse 0) := by
    simp only [eV, hpe]; exact mV
  obtain ⟨hS2, -⟩ := hgood u2 hl2
  have hR2 := (WeakStepAssembly.slice_respects D f u2 hS2).2
  have d0 : ((1 : ℤ), (0 : ℤ)) ∈ (f u2).tEven.dom := side_mem_dom hR2 .vMinus m0
  have dV : eV pre + ((1 : ℤ), (0 : ℤ)) ∈ (f u2).tEven.dom := side_mem_dom hR2 .vMinus mV'
  have step : ∀ m < 2 * k + 1, cH (m + 1) = cH m := by
    intro m hm
    have g1 := gh m (by omega) _ lB'
    have g2 := gh (m + 1) (by omega) _ l0
    have ex : eB pre + ((1 : ℤ), (0 : ℤ)) + ePos pre m = ((1 : ℤ), (0 : ℤ)) + ePos pre (m + 1) := by
      simp only [ePos]; push_cast; rw [add_smul, one_smul]; abel
    rw [ex] at g1
    rw [g1.2.2] at g2
    linarith [g2.2.2]
  have hall : ∀ m ≤ 2 * k + 1, cH m = cH 0 := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih => rw [step m (by omega), ih (by omega)]
  have hbk : κ (k + 1) - bB = cH 0 := by
    cases hb : W1Odd pre
    · have g1 := gb _ dV
      have g2 := gh 0 (by omega) _ l0
      have ex : eV pre + ((1 : ℤ), (0 : ℤ)) + eBr pre k = ((1 : ℤ), (0 : ℤ)) + ePos pre 0 := by
        simp only [eBr, ePos, hb, Bool.false_eq_true, if_false]; ext <;> (simp; try ring)
      rw [ex, g2.2.2] at g1
      linarith [g1.2.2]
    · have g1 := gb _ d0
      have g2 := gh (2 * k + 1) le_rfl _ lB'
      have ex : ((1 : ℤ), (0 : ℤ)) + eBr pre k = eB pre + ((1 : ℤ), (0 : ℤ)) + ePos pre (2 * k + 1) := by
        simp only [eBr, ePos, hb, if_true]; ext <;> (simp; try ring)
      rw [ex, g2.2.2, hall _ le_rfl] at g1
      linarith [g1.2.2]
  refine ⟨cH 0, fun x hx => ?_⟩
  rcases hcov x hx with ⟨m, hm, hxm⟩ | hxb
  · have g := gh m hm _ hxm
    rw [sub_add_cancel, hall m hm] at g
    exact g
  · have g := gb _ (side_mem_dom hR2 .vMinus hxb)
    rw [sub_add_cancel, hbk] at g
    exact g

/-- **The left side of the elongated even L-correction of sign `!W_1` after trailing `3`s**, both parts of `LSidesAgree` for the
left string, when the odd register of the prefix is not a base word. -/
theorem evenL_left_side_k (D : JointData) (hS : D.S = paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hAB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides) (f : Word → JSlice) (pre : Word)
    (hpre : ¬ IsBase pre) (h0 : trailingCount Digit.three pre = 0) (u1 u2 : Word) (hreg : regsAt pre = (some u1, some u2))
    (hu1 : ¬ IsBase u1) (k : ℕ) (hgood : GoodBelow D f (wk pre k).length) (wo we wao wae tod tev aod aev : PartialOdometer)
    (hT : TilePart D (below f (wk pre k)) (wk pre k) wo we wao wae tod tev aod aev) (κ : ℕ → ℤ)
    (hag : PiecesAgree (LStepAssembly.evenPs D f (wk pre k) (!W1Odd pre) true) κ) :
    RespectsTiles (sideOrient .vMinus).1 (sideOrient .vMinus).2
        (sideString (hWordOf (wk pre k) true) (vWordOf (wk pre k) true) 0 .vMinus)
        (gluedOdo (LStepAssembly.evenPs D f (wk pre k) (!W1Odd pre) true) κ).val ∧
      ∃ c : ℤ, ∀ x ∈ placedSites (sideString (hWordOf (wk pre k) true) (vWordOf (wk pre k) true) 0 .vMinus),
        x ∈ (gluedOdo (LStepAssembly.evenPs D f (wk pre k) (!W1Odd pre) true) κ).dom ∧ x ∈ tev.dom ∧
          (gluedOdo (LStepAssembly.evenPs D f (wk pre k) (!W1Odd pre) true) κ).val x = tev.val x + c := by
  have hl1 : u1.length < (wk pre k).length :=
    lt_of_lt_of_le (regsAt_lt pre u1 (Or.inl (by rw [hreg]))) (by simp [wk])
  obtain ⟨c, hc⟩ := evenL_left_k D hlS f pre hpre h0 u1 u2 hreg
    (AltStdLeft.alt_std_left D hS hA hAB hAnc hlS f _ hgood u1 hl1 hu1) k hgood wo we wao wae tod tev aod aev hT κ hag
  obtain ⟨-, -, -, -, -, hR, -⟩ := hT
  exact ⟨LSidesEven.respectsTiles_add_const _ _ _ _ _ c hR.2.2.2.1 (fun x hx => (hc x hx).2.2), c, hc⟩

/-- **The right side of the elongated even L-correction of sign `W_1` after trailing `3`s**: the right string of the even
child, from the left side of the correction of the other sign by the half-turn of the child (`TileHalfTurnL.lHalfTurn_even`,
`LSidesCorner.left_iff_right_even`). -/
theorem evenL_right_k (D : JointData) (hS : D.S = paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (pre : Word)
    (hpre : ¬ IsBase pre) (h0 : trailingCount Digit.three pre = 0) (u1 u2 : Word) (hreg : regsAt pre = (some u1, some u2))
    (hAS : ∃ d : ℤ, ∀ y ∈ placedSites (vRevStringAt (vWordOf u1 false).reverse 0),
      y + SurgicalAlt.altOffsetS u1 ∈ (f u1).aOdd.dom ∧ y ∈ (f u1).tOdd.dom ∧
      (f u1).aOdd.val (y + SurgicalAlt.altOffsetS u1) = (f u1).tOdd.val y + (if W1Odd u1 then dotS (aP2 u1) y else 0) + d)
    (k : ℕ) (hgood : GoodBelow D f (wk pre k).length) (wo we wao wae tod tev aod aev : PartialOdometer)
    (hT : TilePart D (below f (wk pre k)) (wk pre k) wo we wao wae tod tev aod aev)
    (hTP : TileProps (wk pre k) tod tev aod aev) (κp κm : ℕ → ℤ)
    (hagp : PiecesAgree (LStepAssembly.evenPs D f (wk pre k) (!W1Odd pre) true) κp)
    (hagm : PiecesAgree (LStepAssembly.evenPs D f (wk pre k) (W1Odd pre) true) κm) :
    ∃ c : ℤ, ∀ x ∈ placedSites (sideString (hWordOf (wk pre k) true) (vWordOf (wk pre k) true) 0 .vPlus),
      x ∈ (gluedOdo (LStepAssembly.evenPs D f (wk pre k) (W1Odd pre) true) κm).dom ∧ x ∈ tev.dom ∧
        (gluedOdo (LStepAssembly.evenPs D f (wk pre k) (W1Odd pre) true) κm).val x = tev.val x + c := by
  obtain ⟨v, d, hd, hvd⟩ := pre_split3 pre hpre h0
  have hu1 : u1 = v := by
    have := ConnectedAltL.regs_pre_fst v d hd
    rw [← hvd, hreg] at this
    exact Option.some.inj this
  rw [← hu1] at hvd
  obtain ⟨htc, hst⟩ := wk_trailing pre h0 k
  obtain ⟨hnb, -, -, -, -⟩ := LSidesEvenK.wk_facts pre hpre k
  have hpreS : stripTrailing Digit.three (wk pre k) = u1 ++ [d] := by rw [hst, hvd]
  have hregB : (!(stripTrailing Digit.three (wk pre k)).isEmpty &&
      (stripTrailing Digit.three (wk pre k)).all (fun d => decide (d = Digit.two))) = false := by
    rw [hst]
    by_contra hc
    simp only [Bool.not_eq_false, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
      decide_eq_true_eq] at hc
    exact hpre (Or.inr (Or.inr hc.2))
  have hdef : EvenLDefined (wk pre k) := ⟨u1, d, k, hd, by rw [wk, hvd]⟩
  have hagm' : PiecesAgree (LStepAssembly.evenPs D f (wk pre k) (!(!W1Odd pre)) true) κm := by
    rwa [Bool.not_not]
  have hRs := JointGlue.respectsPieces_glued _ κp (JointGlue.evenLPieces_covered _ _ _ _ _ _ _ _) hagp
  have hRt := JointGlue.respectsPieces_glued _ κm (JointGlue.evenLPieces_covered _ _ _ _ _ _ _ _) hagm'
  have hconn := (ConnectedL.connectedL_of D hS hA f (wk pre k) (fun u hu => (hgood u hu).1)
    (fun u hu => (hgood u hu).2.2.1)).2 (!W1Odd pre) true hdef
  have hr1 : (regsAt (stripTrailing Digit.three (wk pre k))).1 = some u1 := by
    rw [hpreS]; exact ConnectedAltL.regs_pre_fst u1 d hd
  have hr2 : (regsAt (stripTrailing Digit.three (wk pre k))).2 = some u2 := by rw [hst, hreg]
  have hl1 : u1.length < (wk pre k).length :=
    lt_of_lt_of_le (regsAt_lt pre u1 (Or.inl (by rw [hreg]))) (by simp [wk])
  have hl2 : u2.length < (wk pre k).length :=
    lt_of_lt_of_le (regsAt_lt pre u2 (Or.inr (by rw [hreg]))) (by simp [wk])
  have hSt : TileHalfTurnStd.RawHT (regOdo D.S (fun u => (below f (wk pre k) u).tOdd)
      (fun u => (below f (wk pre k) u).tEven) (regsAt (stripTrailing Digit.three (wk pre k))).1 true)
      (TileHalfTurnStd.cOdd (parentsAt (stripTrailing Digit.three (wk pre k))).odd)
      (TileHalfTurnStd.aF (parentsAt (stripTrailing Digit.three (wk pre k))).odd) := by
    rw [hr1]
    show TileHalfTurnStd.RawHT (below f (wk pre k) u1).tOdd _ _
    rw [JointRot.below_of_lt f (wk pre k) u1 hl1]
    exact TileHalfTurnInput.raw_reg_odd D hS hA f (wk pre k).length hgood _ u1 hr1 hl1
  have hBr : TileHalfTurnStd.RawHT (regOdo D.S (fun u => (below f (wk pre k) u).tOdd)
      (fun u => (below f (wk pre k) u).tEven) (regsAt (stripTrailing Digit.three (wk pre k))).2 false)
      (TileHalfTurnStd.cEven (parentsAt (stripTrailing Digit.three (wk pre k))).even)
      (TileHalfTurnStd.aF (parentsAt (stripTrailing Digit.three (wk pre k))).even) := by
    rw [hr2]
    show TileHalfTurnStd.RawHT (below f (wk pre k) u2).tEven _ _
    rw [JointRot.below_of_lt f (wk pre k) u2 hl2]
    exact TileHalfTurnInput.raw_reg_even D hS hA f (wk pre k).length hgood _ u2 hr2 hl2
  have hHd : TileHalfTurnStd.RawHT (regOdo D.S (fun u => (below f (wk pre k) u).aOdd)
      (fun u => (below f (wk pre k) u).aEven) (regsAt (stripTrailing Digit.three (wk pre k))).1 true)
      (altD u1 true) (altE u1) := by
    rw [hr1]
    show TileHalfTurnStd.RawHT (below f (wk pre k) u1).aOdd _ _
    rw [JointRot.below_of_lt f (wk pre k) u1 hl1]
    exact (TileHalfTurnInput.raw_below D hS hA f (wk pre k).length hgood u1 hl1).2.2.1
  have hX := TileHalfTurnL.lHalfTurn_even D.S _ _ _ _ (wk pre k) u1 d hd hpreS hregB (!W1Odd pre) true _ _ hRs hRt hconn
    hSt hBr hHd
  have hsl := TileHalfTurnInput.slopes_below D hS hA f (wk pre k).length hgood
  have hRtev := (hT.2.1 hnb).2.1
  have hsz := LSidesEvenK.tev_slope_zero D hS f pre hpre u1 u2 hreg k hgood tev hRtev (hsl u1 hl1).1 (hsl u2 hl2).2.1
  have hHt := TileHalfTurnStd.raw_of_tileHalfTurn tev _ _ _ hTP.2.2.2.1 hsz
  obtain ⟨c0, hc0⟩ := evenL_left_k D hlS f pre hpre h0 u1 u2 hreg hAS k hgood wo we wao wae tod tev aod aev hT κp hagp
  rw [← Bool.not_not (W1Odd pre)]
  exact LSidesEvenK.top_of_bottom _ _ tev _ _
    {x | x ∈ placedSites (sideString (hWordOf (wk pre k) true) (vWordOf (wk pre k) true) 0 .vPlus)}
    {x | x ∈ placedSites (sideString (hWordOf (wk pre k) true) (vWordOf (wk pre k) true) 0 .vMinus)}
    (fun x => by
      show _ ↔ _ ∈ placedSites (sideString (hWordOf (wk pre k) true) (vWordOf (wk pre k) true) 0 .vMinus)
      rw [LSidesCorner.left_iff_right_even, sub_sub_cancel]; exact Iff.rfl) ⟨c0, hc0⟩ hX hHt

/-- **The right side of the elongated even L-correction of sign `W_1` after trailing `3`s**, both parts of `LSidesAgree` for the
right string, when the odd register of the prefix is not a base word. -/
theorem evenL_right_side_k (D : JointData) (hS : D.S = paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hAB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides) (f : Word → JSlice) (pre : Word)
    (hpre : ¬ IsBase pre) (h0 : trailingCount Digit.three pre = 0) (u1 u2 : Word) (hreg : regsAt pre = (some u1, some u2))
    (hu1 : ¬ IsBase u1) (k : ℕ) (hgood : GoodBelow D f (wk pre k).length) (wo we wao wae tod tev aod aev : PartialOdometer)
    (hT : TilePart D (below f (wk pre k)) (wk pre k) wo we wao wae tod tev aod aev)
    (hTP : TileProps (wk pre k) tod tev aod aev) (κp κm : ℕ → ℤ)
    (hagp : PiecesAgree (LStepAssembly.evenPs D f (wk pre k) (!W1Odd pre) true) κp)
    (hagm : PiecesAgree (LStepAssembly.evenPs D f (wk pre k) (W1Odd pre) true) κm) :
    RespectsTiles (sideOrient .vPlus).1 (sideOrient .vPlus).2
        (sideString (hWordOf (wk pre k) true) (vWordOf (wk pre k) true) 0 .vPlus)
        (gluedOdo (LStepAssembly.evenPs D f (wk pre k) (W1Odd pre) true) κm).val ∧
      ∃ c : ℤ, ∀ x ∈ placedSites (sideString (hWordOf (wk pre k) true) (vWordOf (wk pre k) true) 0 .vPlus),
        x ∈ (gluedOdo (LStepAssembly.evenPs D f (wk pre k) (W1Odd pre) true) κm).dom ∧ x ∈ tev.dom ∧
          (gluedOdo (LStepAssembly.evenPs D f (wk pre k) (W1Odd pre) true) κm).val x = tev.val x + c := by
  have hl1 : u1.length < (wk pre k).length :=
    lt_of_lt_of_le (regsAt_lt pre u1 (Or.inl (by rw [hreg]))) (by simp [wk])
  obtain ⟨c, hc⟩ := evenL_right_k D hS hA hlS f pre hpre h0 u1 u2 hreg
    (AltStdLeft.alt_std_left D hS hA hAB hAnc hlS f _ hgood u1 hl1 hu1) k hgood wo we wao wae tod tev aod aev hT hTP
    κp κm hagp hagm
  obtain ⟨-, -, -, -, -, hR, -⟩ := hT
  exact ⟨LSidesEven.respectsTiles_add_const _ _ _ _ _ c hR.2.2.2.2 (fun x hx => (hc x hx).2.2), c, hc⟩

end FLatticePaper.Tiles.LSidesEvenV
