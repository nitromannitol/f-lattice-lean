import FLatticePaper.Tiles.CorrectedEdges
import FLatticePaper.Tiles.CorrectedAlternatePolygons

/-! # The triple points of the corrected even alternate decomposition after a `3`

`CorrectedInputs.CorrectedChordInput` asks, at the corrected even alternate decomposition `aEP` of `w = w_d 3`, for a point common
to the two L-corrections and to the copy of `T(q_1)` opposite to each of them. Here are such points.

Let `pre = w_0 s` (`s ∈ {1, 2}`) be `w_d` without its trailing `3`s. The heads of the elongated L-corrections of `w_d` are copies of
the alternate tile `T̂` of `w_0`, and the head `1` of the plus correction and the head `2k + 1` of the minus correction occupy the
same place in the child (`k` the number of trailing `3`s of `w_d`). The first triple point lies in that head, at a corner of one
of the two polygons of `T̂(w_0)`: the corner `0` (`W_1` odd) or the opposite corner `a + b + (1, -1)` (`W_1` even), with
`a = v_{p,1} + v_{q,1}`, `b = v_{p,2} + v_{q,2}` the sides of the parents of `w_0` (`CorrectedAlternatePolygons.MixedAt`, taken as
a hypothesis when `w_0` is not a base word, and the explicit base tiles otherwise). The other memberships are corners on the
kept sides of the L-corrections, the point of `OddPtVMinus.pt_vMinus_odd`, the cross half-turn of the two L-corrections, the
half-turn of `T(q_1)`, and one band test of `T(q_1)` (`CorrectedPlacedSources.full_band`). -/

namespace FLatticePaper.Tiles.CorrectedTriple

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.JointInduction (GoodBelow)
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo)
open FLatticePaper.Tiles.Standard (IsBase oddTile evenTile)
open FLatticePaper.Tiles.CorrectedCellsBands (Band allowances probe cross oddSite transverse)
open FLatticePaper.Tiles.ConnectedAltL (eHeadPos)
open FLatticePaper.Tiles.LCorrecProps (altOddT)
open FLatticePaper.Tiles.SiteStrings (hWordOf vWordOf)
open FLatticePaper.Tiles.CorrectedInputs

/-! ### Points of a band -/

/-- A point of even parity in the band of the sides `a`, `b`, from the four determinant tests read at the probe of `a`. -/
theorem band_of (a b z : Site) (hz : oddSite z = false) (c1 : 0 ≤ cross a (probe a false) + cross a z)
    (c2 : cross a z ≤ cross a (b + ((1 : ℤ), (-1 : ℤ))) + cross a (probe a false)) (c3 : 0 ≤ cross z b)
    (c4 : cross z b ≤ cross (a + ((1 : ℤ), (-1 : ℤ))) b) : Band a b 0 0 z := by
  have ht : probe (transverse b) true = ((0 : ℤ), (1 : ℤ)) := by simp [probe]
  simp only [Band, allowances, hz, Bool.not_false, ht]
  generalize probe a false = r at c1 c2 ⊢
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨z1, z2⟩ := z
  obtain ⟨r1, r2⟩ := r
  simp only [cross, mulI, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Nat.cast_zero, zero_mul,
    add_zero] at c1 c2 c3 c4 ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The probe of a side `a` with `a₂ ≤ a₁` lies on its left, and the two tests at the corners need only one bound on the
determinant `m`. -/
theorem probe_tests (a1 a2 m : ℤ) (hle : a2 ≤ a1) (hA : 2 * a2 ≤ m) :
    0 ≤ cross (a1, a2) (probe (a1, a2) false) ∧ 0 ≤ m - a1 - a2 + cross (a1, a2) (probe (a1, a2) false) := by
  simp only [probe, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> simp only [cross] <;> constructor <;> linarith

theorem probe_nonneg (a1 a2 : ℤ) (hle : a2 ≤ a1) : 0 ≤ cross (a1, a2) (probe (a1, a2) false) := by
  simp only [probe, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> simp only [cross] <;> linarith

/-- The corner `0` and the opposite corner `a + b + (1, -1)` of the band of two sides whose coordinates are those of
`a = v_{p,1} + v_{q,1}`, `b = v_{p,2} + v_{q,2}` for fractions `p = n_p/d_p`, `q = n_q/d_q` of the unit interval, `q` even. -/
theorem band_pair (a b : Site) (np dp nq dq : ℤ) (ha : a = (2 * dp + dq, 2 * np + nq))
    (hb : b = (np - dp + (nq - dq), np + dp + (nq + dq))) (pd : 0 < dp) (pn : 0 ≤ np) (ph : np ≤ dp) (qd : 0 < dq)
    (qn : 0 ≤ nq) (qh : nq ≤ dq) (qpar : (nq + dq) % 2 = 0) :
    Band a b 0 0 0 ∧ Band a b 0 0 (a + b + ((1 : ℤ), (-1 : ℤ))) := by
  subst ha hb
  have e1 : 0 ≤ np * (2 * dp - np) := mul_nonneg pn (by linarith)
  have e2 : 0 ≤ (dp - 1) * dp := mul_nonneg (by linarith) (by linarith)
  have e3 : 0 ≤ (dp - 1) * np := mul_nonneg (by linarith) pn
  have g1 : 0 ≤ (dp - np) * (dp + np) := mul_nonneg (by linarith) (by linarith)
  have f1 : 0 ≤ nq * (2 * dq - nq) := mul_nonneg qn (by linarith)
  have f2 : 0 ≤ (dq - 1) * dq := mul_nonneg (by linarith) (by linarith)
  have f3 : 0 ≤ (dq - 1) * nq := mul_nonneg (by linarith) qn
  have g2 : 0 ≤ (dq - nq) * (dq + nq) := mul_nonneg (by linarith) (by linarith)
  have y1 : 0 ≤ dq * (dp + np) := mul_nonneg (by linarith) (by linarith)
  have y2 : 0 ≤ nq * (dp - np) := mul_nonneg qn (by linarith)
  have z1 : 0 ≤ np * (dq - nq) := mul_nonneg pn (by linarith)
  have z2 : 0 ≤ dp * (dq + nq) := mul_nonneg (by linarith) (by linarith)
  obtain ⟨t1, t2⟩ := probe_tests (2 * dp + dq) (2 * np + nq)
    (cross (2 * dp + dq, 2 * np + nq) (np - dp + (nq - dq), np + dp + (nq + dq))) (by linarith)
    (by simp only [cross]; linarith)
  have h3 : 0 ≤ cross (2 * dp + dq, 2 * np + nq) (np - dp + (nq - dq), np + dp + (nq + dq)) +
      (np - dp + (nq - dq)) + (np + dp + (nq + dq)) := by
    simp only [cross]; linarith
  have hD : oddSite ((2 * dp + dq, 2 * np + nq) + (np - dp + (nq - dq), np + dp + (nq + dq)) +
      ((1 : ℤ), (-1 : ℤ))) = false := by
    simp only [oddSite, Prod.fst_add, Prod.snd_add, decide_eq_false_iff_not]; omega
  refine ⟨band_of _ _ _ (by simp [oddSite]) ?_ ?_ ?_ ?_, band_of _ _ _ hD ?_ ?_ ?_ ?_⟩
  all_goals
    simp only [cross, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at t1 t2 h3 ⊢
    linarith

/-- The two corners of the band of the alternate tile of `w_0` (`CorrectedAlternatePolygons.MixedAt`). -/
theorem band_w0 (w0 : Word) :
    Band (vP1 w0 + vQ1 w0) (vP2 w0 + vQ2 w0) 0 0 0 ∧
      Band (vP1 w0 + vQ1 w0) (vP2 w0 + vQ2 w0) 0 0 (vP1 w0 + vQ1 w0 + (vP2 w0 + vQ2 w0) + ((1 : ℤ), (-1 : ℤ))) := by
  obtain ⟨pd, pn, ph⟩ := (parentsAt_valid w0).odd_bounds
  obtain ⟨qd, qn, qh⟩ := (parentsAt_valid w0).even_bounds
  exact band_pair _ _ (parentsAt w0).odd.num (parentsAt w0).odd.den (parentsAt w0).even.num (parentsAt w0).even.den rfl rfl
    pd pn ph qd qn qh (parentsAt_valid w0).even_parity

/-! ### The heads of the elongated even L-corrections -/

/-- A point whose offset from the head `i` of the elongated even L-correction of `u` lies in the alternate tile `T̂(w_0)` of
the odd register `w_0` of the prefix lies in that L-correction. -/
theorem mem_lEven_head (D : JointData) (hB : PaperAltBdry D) (f : Word → JSlice) (u w0 : Word)
    (hJ : IsJointSlice D f u) (hdef : EvenLDefined u) (hw0 : (regsAt (stripTrailing Digit.three u)).1 = some w0)
    (hl0 : w0.length < u.length) (hJ0 : IsJointSlice D f w0) (plus : Bool) (i : ℕ)
    (hi : i < 2 * (trailingCount Digit.three u + 1)) (y : Site) (hy : y - eHeadPos u plus i ∈ altOddT w0) :
    y ∈ ((f u).lEven plus true).dom := by
  have hR := (hJ.2.2.2.2 plus true hdef).1
  rw [hR.1, JointRot.evenLPieces_split]
  refine JointGlue.mem_pieceUnion.2 ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 (by simpa using hi),
    rfl⟩), Finset.mem_image.2 ⟨y - eHeadPos u plus i, ?_, sub_add_cancel _ _⟩⟩
  obtain ⟨-, -, ⟨-, -, -, -, -, -, -, -, -, -, ho, -⟩, -⟩ := hJ0
  show y - eHeadPos u plus i ∈ (regOdo D.S (fun v => (below f u v).aOdd) (fun v => (below f u v).aEven)
    (regsAt (stripTrailing Digit.three u)).1 true).dom
  rw [hw0]
  simp only [regOdo, JointRot.below_of_lt f u w0 hl0]
  rw [ho, (hB w0).1]
  exact hy

/-- The odd register of `w_0 s` (`s ∈ {1, 2}`) is `w_0`. -/
theorem regs_snoc (w0 : Word) (s : Digit) (hs : s ≠ Digit.three) : (regsAt (w0 ++ [s])).1 = some w0 := by
  rw [WeakStepPaper.regsAt_snoc]
  cases s <;> first | rfl | exact absurd rfl hs

/-! ### The place of the triple point in the head -/

theorem setup (w wd w0 : Word) (s : Digit) (hw : w = wd ++ [Digit.three]) (hpre : stripTrailing Digit.three wd = w0 ++ [s]) :
    parentsAt w = ⟨(parentsAt (w0 ++ [s])).odd,
      ⟨(parentsAt (w0 ++ [s])).even.num + 2 * ((trailingCount Digit.three wd : ℤ) + 1) * (parentsAt (w0 ++ [s])).odd.num,
        (parentsAt (w0 ++ [s])).even.den + 2 * ((trailingCount Digit.three wd : ℤ) + 1) * (parentsAt (w0 ++ [s])).odd.den⟩⟩ ∧
    parentsAt wd = ⟨(parentsAt (w0 ++ [s])).odd,
      ⟨(parentsAt (w0 ++ [s])).even.num + 2 * (trailingCount Digit.three wd : ℤ) * (parentsAt (w0 ++ [s])).odd.num,
        (parentsAt (w0 ++ [s])).even.den + 2 * (trailingCount Digit.three wd : ℤ) * (parentsAt (w0 ++ [s])).odd.den⟩⟩ ∧
    W1Odd w = W1Odd wd ∧ W1Odd wd = W1Odd (w0 ++ [s]) := by
  subst hw
  have hpw := TileHalfTurnL.parents_strip_three (wd ++ [Digit.three])
  rw [JointRot.stripTrailing_snoc, if_pos rfl, JointRot.trailingCount_snoc, if_pos rfl, hpre] at hpw
  have hpd := TileHalfTurnL.parents_strip_three wd
  rw [hpre] at hpd
  refine ⟨?_, hpd, ?_, ?_⟩
  · rw [hpw]; push_cast; rfl
  · unfold W1Odd; exact JointRot.phase_snoc_three wd
  · rw [TileHalfTurnL.w1Odd_strip_three wd, hpre]

/-- `W_1` odd: the corner `a_3` of the minus L-correction, in the frame of the plus one, minus the head `1` of the plus one. -/
theorem res_odd (w wd w0 : Word) (s : Digit) (hs : s = Digit.one ∨ s = Digit.two) (hw : w = wd ++ [Digit.three])
    (hpre : stripTrailing Digit.three wd = w0 ++ [s]) (hW : W1Odd wd = true) :
    altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Minus) + (SurgicalDict.altShifts (W1Odd w) (vP2 w) (vQ1 w)).2 - altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Plus) - eHeadPos wd true 1 =
      if s = Digit.two then vP2 (w0 ++ [s]) - vQ1 (w0 ++ [s]) - vQ2 (w0 ++ [s]) else 0 := by
  obtain ⟨hpw, hpd, hWw, -⟩ := setup w wd w0 s hw hpre
  simp only [eHeadPos, evenLInitOff, q0Off, SurgicalDict.offsetQ0, altOff, vP1, vP2, vQ1, vQ2, hWw, hW, hpre, hpw,
    List.getLast?_concat, Option.some.injEq, ↓reduceIte]
  rcases hs with rfl | rfl <;> ext <;>
    simp [evenKCoeff, SurgicalAlt.altQ0Coeff, SurgicalDict.altShifts, SurgicalAlt.coeffOff, texV1Odd, texV1Even, texV2] <;>
    ring

/-- `W_1` even: the first triple point `a_2 + 2 v_{p,2} + (1, -1)` in the frame of the plus L-correction, minus its head `1`. -/
theorem res_even_plus (w wd w0 : Word) (s : Digit) (hs : s = Digit.one ∨ s = Digit.two) (hw : w = wd ++ [Digit.three])
    (hpre : stripTrailing Digit.three wd = w0 ++ [s]) (hW : W1Odd wd = false) :
    altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Minus) + ((2 : ℤ) • vP2 w + ((1 : ℤ), (-1 : ℤ))) - altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Plus) - eHeadPos wd true 1 =
      if s = Digit.two then vP1 (w0 ++ [s]) + (2 : ℤ) • vP2 (w0 ++ [s]) - vQ2 (w0 ++ [s]) + ((1 : ℤ), (-1 : ℤ))
      else vP2 (w0 ++ [s]) + vQ1 (w0 ++ [s]) + ((1 : ℤ), (-1 : ℤ)) := by
  obtain ⟨hpw, hpd, hWw, -⟩ := setup w wd w0 s hw hpre
  simp only [eHeadPos, evenLInitOff, q0Off, SurgicalDict.offsetQ0, altOff, vP1, vP2, vQ1, vQ2, hWw, hW, hpre, hpw, hpd,
    List.getLast?_concat, Option.some.injEq, ↓reduceIte, Bool.false_eq_true]
  rcases hs with rfl | rfl <;> ext <;>
    simp [evenKCoeff, SurgicalAlt.altQ0Coeff, SurgicalAlt.coeffOff, texV1Odd, texV1Even, texV2] <;> ring

/-- `W_1` even: the same point in the frame of the minus L-correction, minus its head `2k + 1`. -/
theorem res_even_minus (w wd w0 : Word) (s : Digit) (hs : s = Digit.one ∨ s = Digit.two) (hw : w = wd ++ [Digit.three])
    (hpre : stripTrailing Digit.three wd = w0 ++ [s]) (hW : W1Odd wd = false) :
    altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Minus) + ((2 : ℤ) • vP2 w + ((1 : ℤ), (-1 : ℤ))) - (altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Minus) + (SurgicalDict.altShifts (W1Odd w) (vP2 w) (vQ1 w)).2) -
        eHeadPos wd false (2 * trailingCount Digit.three wd + 1) =
      if s = Digit.two then vP1 (w0 ++ [s]) + (2 : ℤ) • vP2 (w0 ++ [s]) - vQ2 (w0 ++ [s]) + ((1 : ℤ), (-1 : ℤ))
      else vP2 (w0 ++ [s]) + vQ1 (w0 ++ [s]) + ((1 : ℤ), (-1 : ℤ)) := by
  obtain ⟨hpw, hpd, hWw, -⟩ := setup w wd w0 s hw hpre
  simp only [eHeadPos, evenLInitOff, q0Off, SurgicalDict.offsetQ0, altOff, vP1, vP2, vQ1, vQ2, hWw, hW, hpre, hpw, hpd,
    List.getLast?_concat, Option.some.injEq, ↓reduceIte, Bool.false_eq_true]
  rcases hs with rfl | rfl <;> ext <;>
    simp [evenKCoeff, SurgicalAlt.altQ0Coeff, SurgicalDict.altShifts, SurgicalAlt.coeffOff, texV1Odd, texV1Even, texV2] <;>
    ring

/-! ### The corners in the alternate tile of `w_0` -/

theorem count_one_base (w0 : Word) (hb : IsBase w0) : w0.count Digit.one = 0 := by
  rcases hb with rfl | h | h
  · rfl
  · exact List.count_eq_zero.2 fun hm => by have := h _ hm; cases this
  · exact List.count_eq_zero.2 fun hm => by have := h _ hm; cases this

/-- A base word is `2^j` or `3^(j+1)`. -/
theorem base_cases (w0 : Word) (hb : IsBase w0) :
    (∃ j, w0 = List.replicate j Digit.two) ∨ ∃ j, w0 = List.replicate (j + 1) Digit.three := by
  rcases hb with rfl | h | h
  · exact Or.inl ⟨0, rfl⟩
  · rcases Nat.eq_zero_or_pos w0.length with hl | hl
    · exact Or.inl ⟨0, List.eq_nil_of_length_eq_zero hl⟩
    · exact Or.inr ⟨w0.length - 1, by rw [Nat.sub_add_cancel hl]; exact List.eq_replicate_iff.2 ⟨rfl, h⟩⟩
  · exact Or.inl ⟨w0.length, List.eq_replicate_iff.2 ⟨rfl, h⟩⟩

/-- The alternate odd tile of `2^j` and of `3^(j+1)`. -/
theorem alt_twos (j : ℕ) (z : Site) :
    z ∈ altOddT (List.replicate j Digit.two) ↔ z - ((0 : ℤ), (-1 : ℤ)) ∈ PaperAltBase.nearStairAltF (2 * (j : ℤ) + 3) := by
  unfold altOddT
  rw [AltRotStep.altOddTile_of_base _ (AltRotStep.isBase_replicate_two j)]
  change z ∈ (AltRotStep.B (List.replicate j Digit.two)).1 ↔ _
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [List.replicate_zero, AltRotStep.B_nil, Standard.mem_shift]; norm_num
  · rw [AltRotStep.B_two j hj, Standard.mem_shift]

theorem alt_threes (j : ℕ) (z : Site) :
    z ∈ altOddT (List.replicate (j + 1) Digit.three) ↔
      z - ((1 : ℤ), (1 : ℤ)) ∈ PaperAltBase.ladderAltF (2 * ((j + 1 : ℕ) : ℤ) + 2) := by
  unfold altOddT
  rw [AltRotStep.altOddTile_of_base _ (AltRotStep.isBase_replicate_three (j + 1))]
  change z ∈ (AltRotStep.B (List.replicate (j + 1) Digit.three)).1 ↔ _
  rw [AltRotStep.B_three (j + 1) (by omega), Standard.mem_shift]

theorem parents_twos (j : ℕ) : parentsAt (List.replicate j Digit.two) = ⟨⟨(j : ℤ), (j : ℤ) + 1⟩, ⟨1, 1⟩⟩ := by
  have h := JointRot.parents_append_twos [] j
  simp only [List.nil_append] at h
  rw [h]
  show (⟨⟨0 + (j : ℤ) * 1, 1 + (j : ℤ) * 1⟩, ⟨1, 1⟩⟩ : Parents) = _
  congr 2 <;> ring

theorem parents_threes (j : ℕ) :
    parentsAt (List.replicate j Digit.three) = ⟨⟨0, 1⟩, ⟨1, 1 + 2 * (j : ℤ)⟩⟩ := by
  have h := JointRot.parents_append_threes [] j
  simp only [List.nil_append] at h
  rw [h]
  show (⟨⟨0, 1⟩, ⟨1 + 2 * (j : ℤ) * 0, 1 + 2 * (j : ℤ) * 1⟩⟩ : Parents) = _
  congr 2; ring

/-- `W_1` odd: the corner of the head. -/
theorem head_odd (hmix : ∀ w0 : Word, ¬ IsBase w0 → CorrectedAlternatePolygons.MixedAt w0 false) (w0 : Word) (s : Digit)
    (hs : s = Digit.one ∨ s = Digit.two) (hW : W1Odd (w0 ++ [s]) = true) :
    (if s = Digit.two then vP2 (w0 ++ [s]) - vQ1 (w0 ++ [s]) - vQ2 (w0 ++ [s]) else 0) ∈ altOddT w0 := by
  have hph := SiteScope.phase_snoc w0 s
  have hW' : phase (w0 ++ [s]) = 1 := by simpa [W1Odd] using hW
  by_cases hb : IsBase w0
  · have h0 : phase w0 = 0 := by simp [phase, count_one_base w0 hb]
    rcases hs with rfl | rfl
    · rw [if_neg (by decide)]
      rcases base_cases w0 hb with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [alt_twos]
        simp [PaperAltBase.nearStairAltF, PaperAltBase.boxF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        omega
      · rw [alt_threes]
        simp [PaperAltBase.ladderAltF, PaperAltBase.boxF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        omega
    · rw [hph, if_neg (by decide), h0] at hW'; exact absurd hW' (by norm_num)
  · have hm := hmix w0 hb
    rcases hs with rfl | rfl
    · rw [if_neg (by decide)]
      exact (hm 0).2 (Or.inl (band_w0 w0).1)
    · rw [if_pos rfl]
      have h1 : phase w0 = 1 := by rw [hph, if_neg (by decide)] at hW'; exact hW'
      have he : (parentsAt w0).odd.det (parentsAt w0).even = 1 := by rw [SiteScope.det_parentsAt, h1]; norm_num
      refine (hm _).2 (Or.inr ?_)
      convert (band_w0 w0).1 using 1
      rw [he]
      ext <;> simp [vP2, vQ1, vQ2, parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine,
        texV1Even, texV2] <;> ring

/-- `W_1` even: the opposite corner of the head. -/
theorem head_even (hmix : ∀ w0 : Word, ¬ IsBase w0 → CorrectedAlternatePolygons.MixedAt w0 false) (w0 : Word) (s : Digit)
    (hs : s = Digit.one ∨ s = Digit.two) (hW : W1Odd (w0 ++ [s]) = false) :
    (if s = Digit.two then vP1 (w0 ++ [s]) + (2 : ℤ) • vP2 (w0 ++ [s]) - vQ2 (w0 ++ [s]) + ((1 : ℤ), (-1 : ℤ))
      else vP2 (w0 ++ [s]) + vQ1 (w0 ++ [s]) + ((1 : ℤ), (-1 : ℤ))) ∈ altOddT w0 := by
  have hph := SiteScope.phase_snoc w0 s
  have hW' : phase (w0 ++ [s]) ≠ 1 := by simpa [W1Odd] using hW
  have hlt := Nat.mod_lt (w0.count Digit.one) (show 0 < 2 by norm_num)
  by_cases hb : IsBase w0
  · have h0 : phase w0 = 0 := by simp [phase, count_one_base w0 hb]
    rcases hs with rfl | rfl
    · rw [hph, if_pos rfl, h0] at hW'; exact absurd rfl hW'
    · rw [if_pos rfl]
      rcases base_cases w0 hb with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [alt_twos]
        simp only [vP1, vP2, vQ2, parentsAt_append_singleton, parents_twos, Parents.step, Parents.current,
          Parents.combine, texV1Odd, texV2]
        simp [PaperAltBase.nearStairAltF, PaperAltBase.boxF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        omega
      · rw [alt_threes]
        simp only [vP1, vP2, vQ2, parentsAt_append_singleton, parents_threes, Parents.step, Parents.current,
          Parents.combine, texV1Odd, texV2]
        simp [PaperAltBase.ladderAltF, PaperAltBase.boxF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        omega
  · have hm := hmix w0 hb
    rcases hs with rfl | rfl
    · rw [if_neg (by decide)]
      refine (hm _).2 (Or.inl ?_)
      convert (band_w0 w0).2 using 1
      ext <;> simp [vP1, vP2, vQ1, vQ2, parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine,
        texV1Odd, texV1Even, texV2] <;> ring
    · rw [if_pos rfl]
      have h0 : phase w0 = 0 := by
        rw [hph, if_neg (by decide)] at hW'; simp only [phase] at hW' ⊢; omega
      have he : (parentsAt w0).odd.det (parentsAt w0).even = -1 := by rw [SiteScope.det_parentsAt, h0]; norm_num
      refine (hm _).2 (Or.inr ?_)
      convert (band_w0 w0).2 using 1
      rw [he]
      ext <;> simp [vP1, vP2, vQ1, vQ2, parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine,
        texV1Odd, texV1Even, texV2] <;> ring

/-! ### The point `2 v_{p,2} + (1, -1)` of `T(q_1)`, `W_1` even -/

theorem even_point (w wd w0 : Word) (s : Digit) (hs : s ≠ Digit.three) (hw : w = wd ++ [Digit.three])
    (hpre : stripTrailing Digit.three wd = w0 ++ [s]) :
    (2 : ℤ) • vP2 w + ((1 : ℤ), (-1 : ℤ)) ∈ evenTile wd := by
  rw [CorrectedPlacedSources.full_band]
  obtain ⟨hpw, -, -, -⟩ := setup w wd w0 s hw hpre
  obtain ⟨pd, pn, ph⟩ := (parentsAt_valid (w0 ++ [s])).odd_bounds
  obtain ⟨qd, qn, qh⟩ := (parentsAt_valid (w0 ++ [s])).even_bounds
  have hnp : 1 ≤ (parentsAt (w0 ++ [s])).odd.num := SiteScope.odd_num_pos _ ⟨s, by simp, hs⟩
  have hdet := (parentsAt_valid (w0 ++ [s])).unit_det
  simp only [Fraction.det] at hdet
  have hU : (CorrectedEvenPlacement.periods wd).fullU =
      ((parentsAt (w0 ++ [s])).even.den + ((trailingCount Digit.three wd : ℤ) + 1) * (2 * (parentsAt (w0 ++ [s])).odd.den),
        (parentsAt (w0 ++ [s])).even.num + ((trailingCount Digit.three wd : ℤ) + 1) * (2 * (parentsAt (w0 ++ [s])).odd.num)) := by
    simp only [CorrectedEvenPlacement.periods, vQ1, vP1, texV1Odd, texV1Even, hpre]
    ext <;> simp
  have hV : (CorrectedEvenPlacement.periods wd).fullV =
      ((parentsAt (w0 ++ [s])).even.num - (parentsAt (w0 ++ [s])).even.den +
          2 * ((trailingCount Digit.three wd : ℤ) + 1) * ((parentsAt (w0 ++ [s])).odd.num - (parentsAt (w0 ++ [s])).odd.den),
        (parentsAt (w0 ++ [s])).even.num + (parentsAt (w0 ++ [s])).even.den +
          2 * ((trailingCount Digit.three wd : ℤ) + 1) * ((parentsAt (w0 ++ [s])).odd.num + (parentsAt (w0 ++ [s])).odd.den)) := by
    simp only [CorrectedEvenPlacement.periods, vQ2, vP2, texV2, hpre]
    ext <;> simp
  have hz : (2 : ℤ) • vP2 w + ((1 : ℤ), (-1 : ℤ)) =
      (2 * ((parentsAt (w0 ++ [s])).odd.num - (parentsAt (w0 ++ [s])).odd.den) + 1,
        2 * ((parentsAt (w0 ++ [s])).odd.num + (parentsAt (w0 ++ [s])).odd.den) - 1) := by
    simp only [vP2, hpw, texV2]
    ext <;> simp
    ring
  rw [hU, hV, hz]
  have hm1 : (1 : ℤ) ≤ (trailingCount Digit.three wd : ℤ) + 1 := by omega
  generalize (trailingCount Digit.three wd : ℤ) + 1 = m at hm1 ⊢
  generalize (parentsAt (w0 ++ [s])).odd.num = np at pd pn ph hnp hdet ⊢
  generalize (parentsAt (w0 ++ [s])).odd.den = dp at pd pn ph hnp hdet ⊢
  generalize (parentsAt (w0 ++ [s])).even.num = nq at qd qn qh hdet ⊢
  generalize (parentsAt (w0 ++ [s])).even.den = dq at qd qn qh hdet ⊢
  have X0 : 0 ≤ np * (2 * dp - np) := mul_nonneg (by linarith) (by linarith)
  have X1 : 0 ≤ (dp - 1) * dp := mul_nonneg (by linarith) (by linarith)
  have X2 : 0 ≤ (dp - 1) * np := mul_nonneg (by linarith) (by linarith)
  have X3 : 0 ≤ (dp - np) * (dp + np) := mul_nonneg (by linarith) (by linarith)
  have Z1 : 0 ≤ np * (dq - nq) := mul_nonneg (by linarith) (by linarith)
  have Z2 : 0 ≤ (dp - 1) * (dq + nq) := mul_nonneg (by linarith) (by linarith)
  have Y1 : 0 ≤ dq * (dp + np) := mul_nonneg (by linarith) (by linarith)
  have Y2 : 0 ≤ nq * (dp - np) := mul_nonneg (by linarith) (by linarith)
  have W1 : 0 ≤ (dq - nq) * (dq + nq) := mul_nonneg (by linarith) (by linarith)
  have W2 : 0 ≤ dq * nq := mul_nonneg (by linarith) (by linarith)
  have hZ : 0 ≤ np * (dq - nq) + dp * (dq + nq) := by linarith
  have hY : 0 ≤ dq * (dp + np) + nq * (dp - np) := by linarith
  have hXp : 1 ≤ dp * dp + 2 * dp * np - np * np := by linarith
  have hX2 : 0 ≤ 2 * (dp * dp + 2 * dp * np - np * np) - dp - np := by linarith
  have M1 : 0 ≤ (m - 1) * (np * (dq - nq) + dp * (dq + nq)) := mul_nonneg (by linarith) hZ
  have M2 : 0 ≤ m * (dq * (dp + np) + nq * (dp - np)) := mul_nonneg (by linarith) hY
  have M3 : 0 ≤ m * (m - 1) * (dp * dp + 2 * dp * np - np * np) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have M4 : 0 ≤ m * (2 * (dp * dp + 2 * dp * np - np * np) - dp - np) := mul_nonneg (by linarith) hX2
  have M5 : 0 ≤ m * (np * (dq - nq) + dp * (dq + nq)) := mul_nonneg (by linarith) hZ
  have M6 : 0 ≤ (m - 1) * (m + 1) * (dp * dp + 2 * dp * np - np * np) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have M7 : 0 ≤ (m - 1) * np := mul_nonneg (by linarith) (by linarith)
  have M8 : 0 ≤ m * (dp - np) := mul_nonneg (by linarith) (by linarith)
  have M9 : 0 ≤ m * np := mul_nonneg (by linarith) (by linarith)
  have hd1 : -1 ≤ np * dq - nq * dp ∧ np * dq - nq * dp ≤ 1 := by
    rcases hdet with h | h <;> constructor <;> linarith
  have hpr := probe_nonneg (dq + m * (2 * dp)) (nq + m * (2 * np)) (by linarith)
  refine band_of _ _ _ ?_ ?_ ?_ ?_ ?_
  · simp only [oddSite, decide_eq_false_iff_not]; omega
  all_goals
    simp only [cross, Prod.fst_add, Prod.snd_add] at hpr ⊢
    linarith

/-! ### The triple points -/

/-- **The triple points of the corrected even alternate decomposition after a `3`** (`CorrectedInputs.CorrectedChordInput`),
from the two-polygon form of the alternate tiles of the words that are not base words. -/
theorem chordInput_of (D : JointData) (hlS : D.lSides = paperLSides)
    (hmix : ∀ w0 : Word, ¬ IsBase w0 → CorrectedAlternatePolygons.MixedAt w0 false) : CorrectedChordInput D := by
  intro hS hB hA f w hg h3 a b c habc p q r hp hq hr
  obtain ⟨u1, u2, hrg, hl1, hl2, -, hdE, -, -, -, -⟩ := StdPairCompatPaper.regs_data D hS f w hg h3.1
  have hw : w = w.dropLast ++ [Digit.three] := (List.dropLast_append_getLast? (l := w) (a := Digit.three) h3.2).symm
  have hu2 : u2 = w.dropLast := by
    have e := ConnectedAltL.regs_pre_snd w.dropLast Digit.three (by decide)
    rw [← hw, hrg] at e
    exact Option.some.inj e
  subst hu2
  obtain ⟨g1, g2, -, -, -⟩ := StdPairCompatPaper.aEP_get D f w u1 w.dropLast hrg hl1 hl2 h3.2
  obtain ⟨g0, g3⟩ := CorrectedAltEven.aEP_getL D f w hl2 h3.2
  have hdef : EvenLDefined w.dropLast := JointRot.evenLDefined_of_mem _ (by
    by_contra hc
    simp only [not_exists, not_and, not_not] at hc
    exact h3.1 (Or.inr (Or.inl fun d hd => by
      rw [hw] at hd; simp only [List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl; exacts [hc d hd, rfl])))
  obtain ⟨w0, s, k', hs, hwd⟩ := id hdef
  have hpre : stripTrailing Digit.three w.dropLast = w0 ++ [s] := by rw [hwd]; exact JointRot.strip_of_defined _ _ hs _ _
  have hs12 : s = Digit.one ∨ s = Digit.two := by
    cases s with
    | one => exact Or.inl rfl
    | two => exact Or.inr rfl
    | three => exact absurd rfl hs
  have hlen := congrArg List.length hwd
  simp only [List.length_append, List.length_singleton, List.length_replicate] at hlen
  have hJd : IsJointSlice D f w.dropLast := (hg _ hl2).1
  have hJ0 : IsJointSlice D f w0 := (hg _ (by omega)).1
  have hreg : (regsAt (stripTrailing Digit.three w.dropLast)).1 = some w0 := by rw [hpre]; exact regs_snoc w0 s hs
  have hl0 : w0.length < w.dropLast.length := by omega
  have hWd : W1Odd w = W1Odd w.dropLast := (setup w w.dropLast w0 s hw hpre).2.2.1
  have hWp : W1Odd w.dropLast = W1Odd (w0 ++ [s]) := (setup w w.dropLast w0 s hw hpre).2.2.2
  -- the kept sides of the two L-corrections
  have hJl := hJd.2.2.2
  obtain ⟨-, c0, hc0⟩ := (hJl.2 true true hdef).2
  obtain ⟨-, c3, hc3⟩ := (hJl.2 false true hdef).2
  rw [hlS] at hc0 hc3
  -- the half-turn of `T(q_1)` and the cross half-turn of the L-corrections
  have hq := (WeakStepAssembly.regsAt_parents w).2 w.dropLast (by rw [hrg])
  obtain ⟨βQ, hdQ, hcQ, hhQ⟩ := AltSevenFamily.regEven_data D hS hA f _ hg w.dropLast hl2
  rw [← hq] at hhQ
  have hwl : w.dropLast.length + 1 = w.length := by
    have : w ≠ [] := by rintro rfl; exact absurd h3.2 (by simp)
    rw [List.length_dropLast]; have := List.length_pos_of_ne_nil this; omega
  have hG' : GoodBelow D f (w.dropLast.length + 1) := hwl ▸ hg
  have hspec := TileHalfTurnLRot.specialLHalfTurn_of_rot D
  obtain ⟨_, hKp⟩ := TileHalfTurnInput.crossEven D hS hA hspec f w.dropLast hG' hdef true true
  obtain ⟨_, hKm⟩ := TileHalfTurnInput.crossEven D hS hA hspec f w.dropLast hG' hdef false true
  have hcur : (parentsAt w.dropLast).current .even = (parentsAt w).even := by rw [hq]; rfl
  rw [hcur] at hKp hKm
  simp only [Bool.not_true, Bool.not_false] at hKp hKm
  have hDT : TileHalfTurnStd.cEven (parentsAt w).even = vQ1 w + vQ2 w + ((1 : ℤ), (-1 : ℤ)) := rfl
  have hhalf : ∀ y ∈ (f w.dropLast).tEven.dom, vQ1 w + vQ2 w + ((1 : ℤ), (-1 : ℤ)) - y ∈ (f w.dropLast).tEven.dom :=
    fun y hy => Finset.mem_coe.1 (hhQ y (Finset.mem_coe.2 hy)).1
  have mp : ∀ {o : PartialOdometer} {off aff z : Site}, z - off ∈ o.dom → z ∈ (stdPiece o off aff).placed :=
    fun h => JointRot.mem_placed.2 h
  rcases habc with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h
  · -- `(L^+, L^-, Q^-)`
    rw [g0] at hp; rw [g3] at hq; rw [g2] at hr
    obtain rfl := Option.some.inj hp
    obtain rfl := Option.some.inj hq
    obtain rfl := Option.some.inj hr
    rcases Bool.eq_false_or_eq_true (W1Odd w.dropLast) with hW | hW
    · -- `W_1` odd: the corner `a_3` of `L^-`
      have hside : Side.vMinus ∈ paperLSides false (W1Odd w.dropLast) false true := by
        simp [paperLSides, printedEvenSides, hW]
      have hpt := OddPtVMinus.pt_vMinus_odd w.dropLast (by rw [← hw]; exact h3.1) (by rw [← hw, hWd]; exact hW)
      rw [← hw] at hpt
      refine ⟨altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Minus) + (SurgicalDict.altShifts (W1Odd w) (vP2 w) (vQ1 w)).2, mp ?_, mp ?_, mp ?_⟩
      · exact mem_lEven_head D hB f w.dropLast w0 hJd hdef hreg hl0 hJ0 true 1 (by omega) _
          (by rw [res_odd w w.dropLast w0 s hs12 hw hpre hW]; exact head_odd hmix w0 s hs12 (hWp ▸ hW))
      · rw [sub_self]; exact (hc3 .vMinus hside _ (CorrectedAltEven.vMinus_zero w.dropLast)).1
      · have hm := (hc3 .vMinus hside _ hpt).2.1
        convert hhalf _ hm using 1
        rw [hWd, hW]
        ext <;> simp [SurgicalDict.altShifts, vQ1, vQ2, vP2] <;> ring
    · -- `W_1` even: the point `a_2 + 2 v_{p,2} + (1, -1)`
      refine ⟨altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Minus) + ((2 : ℤ) • vP2 w + ((1 : ℤ), (-1 : ℤ))), mp ?_, mp ?_, mp ?_⟩
      · exact mem_lEven_head D hB f w.dropLast w0 hJd hdef hreg hl0 hJ0 true 1 (by omega) _
          (by rw [res_even_plus w w.dropLast w0 s hs12 hw hpre hW]; exact head_even hmix w0 s hs12 (hWp ▸ hW))
      · exact mem_lEven_head D hB f w.dropLast w0 hJd hdef hreg hl0 hJ0 false (2 * trailingCount Digit.three w.dropLast + 1)
          (by omega) _
          (by rw [res_even_minus w w.dropLast w0 s hs12 hw hpre hW]; exact head_even hmix w0 s hs12 (hWp ▸ hW))
      · rw [add_sub_cancel_left, hdE]; exact even_point w w.dropLast w0 s hs hw hpre
  · -- `(L^-, L^+, Q^+)`
    rw [g3] at hp; rw [g0] at hq; rw [g1] at hr
    obtain rfl := Option.some.inj hp
    obtain rfl := Option.some.inj hq
    obtain rfl := Option.some.inj hr
    rcases Bool.eq_false_or_eq_true (W1Odd w.dropLast) with hW | hW
    · -- `W_1` odd: the corner `D` of `L^+`
      have hsP : Side.vPlus ∈ paperLSides false (W1Odd w.dropLast) true true := by
        simp [paperLSides, printedEvenSides, hW]
      have hsM : Side.vMinus ∈ paperLSides false (W1Odd w.dropLast) false true := by
        simp [paperLSides, printedEvenSides, hW]
      have hpt := OddPtVMinus.pt_vMinus_odd w.dropLast (by rw [← hw]; exact h3.1) (by rw [← hw, hWd]; exact hW)
      rw [← hw] at hpt
      have hDs := (AltLSides.even_side_more w.dropLast).2.2.2.1
      rw [← hw] at hDs
      have h0 : altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Minus) + (SurgicalDict.altShifts (W1Odd w) (vP2 w) (vQ1 w)).2 - altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Plus) ∈ ((f w.dropLast).lEven true true).dom :=
        mem_lEven_head D hB f w.dropLast w0 hJd hdef hreg hl0 hJ0 true 1 (by omega) _
          (by rw [res_odd w w.dropLast w0 s hs12 hw hpre hW]; exact head_odd hmix w0 s hs12 (hWp ▸ hW))
      refine ⟨altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Plus) + (vQ1 w + vQ2 w + ((1 : ℤ), (-1 : ℤ))), mp ?_, mp ?_, mp ?_⟩
      · convert (hKp _ h0).1 using 1
        rw [hDT]; abel
      · rw [add_sub_cancel_left]; exact (hc0 .vPlus hsP _ hDs).1
      · have hm := (hc3 .vMinus hsM _ hpt).2.1
        convert hm using 1
        rw [hWd, hW]
        ext <;> simp [SurgicalDict.altShifts, vQ1, vQ2, vP2] <;> ring
    · -- `W_1` even: the image of the first point under the cross half-turn
      have h0 : altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Minus) + ((2 : ℤ) • vP2 w + ((1 : ℤ), (-1 : ℤ))) - altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Plus) ∈ ((f w.dropLast).lEven true true).dom :=
        mem_lEven_head D hB f w.dropLast w0 hJd hdef hreg hl0 hJ0 true 1 (by omega) _
          (by rw [res_even_plus w w.dropLast w0 s hs12 hw hpre hW]; exact head_even hmix w0 s hs12 (hWp ▸ hW))
      have h3' : altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Minus) + ((2 : ℤ) • vP2 w + ((1 : ℤ), (-1 : ℤ))) - (altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Minus) + (SurgicalDict.altShifts (W1Odd w) (vP2 w) (vQ1 w)).2) ∈ ((f w.dropLast).lEven false true).dom :=
        mem_lEven_head D hB f w.dropLast w0 hJd hdef hreg hl0 hJ0 false (2 * trailingCount Digit.three w.dropLast + 1)
          (by omega) _
          (by rw [res_even_minus w w.dropLast w0 s hs12 hw hpre hW]; exact head_even hmix w0 s hs12 (hWp ▸ hW))
      have hQ2 : (2 : ℤ) • vP2 w + ((1 : ℤ), (-1 : ℤ)) ∈ (f w.dropLast).tEven.dom := by
        rw [hdE]; exact even_point w w.dropLast w0 s hs hw hpre
      refine ⟨altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Plus) + (altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Minus) + (SurgicalDict.altShifts (W1Odd w) (vP2 w) (vQ1 w)).2) + TileHalfTurnStd.cEven (parentsAt w).even -
        (altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Minus) + ((2 : ℤ) • vP2 w + ((1 : ℤ), (-1 : ℤ)))), mp ?_, mp ?_, mp ?_⟩
      · convert (hKp _ h0).1 using 1; abel
      · convert (hKm _ h3').1 using 1; abel
      · convert hhalf _ hQ2 using 1
        rw [hDT]; abel

/-- **Condition (C) at the four corrected decompositions** (`TileWalkZeroInput`) for the paper data, from the local
compatibility of the L-corrections, the separation of the L-corrections from the copies of the odd register opposite to them, and
the two-polygon form of the alternate tiles of the words that are not base words. -/
theorem tileWalkZero_mixed (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hlS : D.lSides = paperLSides) (hB : PaperAltBdry D) (hcc : TileCompatInputs.CorrectedCompatInput D)
    (hdis : CorrectedLDisjointInput D)
    (hmix : ∀ w0 : Word, ¬ IsBase w0 → CorrectedAlternatePolygons.MixedAt w0 false) : TileStepAssembly.TileWalkZeroInput D :=
  CorrectedEdges.tileWalkZero_paper D hS hA hlS hB hcc hdis (chordInput_of D hlS hmix)

end FLatticePaper.Tiles.CorrectedTriple
