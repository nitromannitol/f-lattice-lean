import FLatticePaper.Tiles.GlueColumns
import FLatticePaper.Tiles.WeakStepAssembly

/-! # Kept copies on the overlaps of an even child

The copy exclusions for the lattice overlaps of the weakly glued even child after a final `2`.
The two copies of the even parent are disjoint on their full domains.
-/

namespace FLatticePaper.Tiles.WeakCorrectedEvenOverlap

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.Standard FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SiteInduction FLatticePaper.Tiles.SurgicalWeak
open FLatticePaper.Tiles.ChildGlue FLatticePaper.Tiles.WeakStepAssembly
open FLatticePaper.Tiles.JointFamily

/-- After a final `2`, the odd parent is at least as large as the even parent in numerator,
    and its denominator is strictly larger. -/
theorem parent_bounds_after_two (w u1 u2 : Word)
    (hreg : regsAt w = (some u1, some u2)) (hlast : w.getLast? = some Digit.two) :
    (fracEven u2).num ≤ (fracOdd u1).num ∧
      (fracEven u2).den + 1 ≤ (fracOdd u1).den := by
  have hw : w ≠ [] := by
    intro h
    subst w
    simp at hlast
  have hp : (parentsAt w).odd = fracOdd u1 := (regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (regsAt_parents w).2 u2 (by rw [hreg])
  obtain ⟨p', q', h1, h2, h3, h4, _, _, _, _, htwo, _⟩ :=
    GlueBlockBounds.last_facts w hw
  rw [hp, hq] at htwo
  obtain ⟨hnp, hdp, hnq, hdq⟩ := htwo hlast
  constructor <;> omega

/-- The later even-parent copy is disjoint from the earlier one after a final `2`. -/
theorem even_parent_copies_disjoint (w u1 u2 : Word)
    (hreg : regsAt w = (some u1, some u2)) (hlast : w.getLast? = some Digit.two)
    (x : GInt)
    (h5 : x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 5)
    (h4 : x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 4) : False := by
  have hp : (parentsAt w).odd = fracOdd u1 := (regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (regsAt_parents w).2 u2 (by rw [hreg])
  have hparents := parent_bounds_after_two w u1 u2 hreg hlast
  have hpl := GlueColumns.pos_odd u1
  have hql := GlueColumns.pos_even u2
  by_cases hph : phase w = 1
  · have hP := ClosedPathAssembly.evenP_of w hph
    have hQ := ClosedPathAssembly.evenQ_of w hph
    have pc4 : pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 4 =
        shiftS (tEvenSet u2) (texV1Odd (fracOdd u1)) := by
      simp [pieceSet, hP, hQ, hp, hq, add_assoc]
    have pc5 : pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 5 =
        shiftS (tEvenSet u2) (texV2 (fracOdd u1) + texV2 (fracOdd u1)) := by
      simp [pieceSet, hP, hQ, hp, hq, add_assoc]
    rw [pc4] at h4
    rw [pc5] at h5
    have b4 := ClosedPathExcluded.box_shift_even u2 _ x h4
    have b5 := ClosedPathExcluded.box_shift_even u2 _ x h5
    simp only [texV1Odd, texV2, Prod.fst_add, Prod.snd_add] at b4 b5
    omega
  · have hP := ClosedPathAssembly.evenP_ef w hph
    have hQ := ClosedPathAssembly.evenQ_ef w hph
    have pc4 : pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 4 =
        shiftS (tEvenSet u2) 0 := by
      simp [pieceSet, hP, hQ, hp, hq]
    have pc5 : pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 5 =
        shiftS (tEvenSet u2) (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV2 (fracOdd u1)) := by
      simp [pieceSet, hP, hQ, hp, hq, add_assoc]
    rw [pc4] at h4
    rw [pc5] at h5
    have b4 := ClosedPathExcluded.box_shift_even u2 _ x h4
    have b5 := ClosedPathExcluded.box_shift_even u2 _ x h5
    simp only [texV1Odd, texV2, Prod.fst_add, Prod.snd_add,
      Prod.fst_zero, Prod.snd_zero, sub_zero] at b4 b5
    omega

/-- Every site of the later even-parent copy is retained. -/
theorem even_parent_copy_five_kept (w u1 u2 : Word)
    (hreg : regsAt w = (some u1, some u2)) (hlast : w.getLast? = some Digit.two)
    (x : GInt)
    (h5 : x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 5) :
    x ∈ keptSet (pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2))
      (pieceFlag (evenP w)) dblEven 5 := by
  refine ⟨h5, ?_⟩
  rintro ⟨j, hj, hf, _, hjx⟩
  interval_cases j <;> simp [pieceFlag, ClosedPathCycle.evenP_length] at hf
  exact even_parent_copies_disjoint w u1 u2 hreg hlast x h5 hjx


/-- The window of either earlier odd-parent copy, expressed in the parent coordinates.
The first inequality is used for the second lattice vector; the phase-dependent inequalities
are used for the first. -/
theorem early_odd_parent_window (w u1 u2 : Word)
    (hreg : regsAt w = (some u1, some u2)) (hlast : w.getLast? = some Digit.two)
    (j : ℕ) (hj : j = 0 ∨ j = 1) (x : GInt)
    (hx : x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) j) :
    -2 * tOf (fracOdd u1) ≤ tCo (fracOdd u1) x ∧
      (phase w ≠ 1 → 3 * (fracOdd u1).den + 2 * (fracOdd u1).num + 2 ≤
        sCo (fracOdd u1) x) ∧
      (phase w = 1 → sCo (fracOdd u1) x ≤
        2 * tOf (fracOdd u1) + 2 * (fracOdd u1).num + (fracOdd u1).den - 2) := by
  have hp : (parentsAt w).odd = fracOdd u1 := (regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (regsAt_parents w).2 u2 (by rw [hreg])
  have hparents := parent_bounds_after_two w u1 u2 hreg hlast
  have hpl := GlueColumns.pos_odd u1
  have hql := GlueColumns.pos_even u2
  have hqe := GlueColumns.par_even u2
  have hdq : (fracEven u2).num + 2 ≤ (fracEven u2).den := by omega
  have ht : 1 ≤ tOf (fracOdd u1) := by
    unfold tOf
    nlinarith [sq_nonneg ((fracOdd u1).den - (fracOdd u1).num)]
  simp only [tOf] at ht
  have hroom1 : 0 ≤ ((fracEven u2).den - 3) *
      ((fracOdd u1).den + (fracOdd u1).num) := mul_nonneg (by omega) (by omega)
  have hroom2 : 0 ≤ ((fracEven u2).num - 1) *
      ((fracOdd u1).den - (fracOdd u1).num) := mul_nonneg (by omega) (by omega)
  by_cases hph : phase w = 1
  · have hdet := GlueColumns.det_of w u1 u2 hp hq
    rw [hph] at hdet
    norm_num at hdet
    have hP := ClosedPathAssembly.evenP_of w hph
    have hoff : ∃ off, (off = 0 ∨ off = texV2 (fracOdd u1)) ∧
        x ∈ shiftS (tOddSet u1) off := by
      rcases hj with rfl | rfl
      · refine ⟨0, Or.inl rfl, ?_⟩
        simpa [pieceSet, hP, hp, hq, add_assoc] using hx
      · refine ⟨texV2 (fracOdd u1), Or.inr rfl, ?_⟩
        simpa [pieceSet, hP, hp, hq, add_assoc] using hx
    obtain ⟨off, hoff, hxoff⟩ := hoff
    have hW := GlueColumns.window_odd u1 off x hxoff
    dsimp only [] at hW
    rcases hoff with rfl | rfl <;>
      simp only [tCo, sCo, tOf, texV2, Prod.fst_sub, Prod.snd_sub, sub_zero] at hW ⊢ <;>
      rcases hW with ⟨htlo, hthi, hslo, hshi⟩ <;>
      refine ⟨by nlinarith [htlo], fun h => (h hph).elim, fun _ => ?_⟩
    all_goals nlinarith [hshi]
  · have hdet := GlueColumns.det_of w u1 u2 hp hq
    rw [ClosedPathTriOdd.phase_zero_of w hph] at hdet
    norm_num at hdet
    have hP := ClosedPathAssembly.evenP_ef w hph
    have hoff : ∃ off, (off = texV1Even (fracEven u2) ∨
        off = texV1Even (fracEven u2) + texV2 (fracOdd u1)) ∧
        x ∈ shiftS (tOddSet u1) off := by
      rcases hj with rfl | rfl
      · refine ⟨texV1Even (fracEven u2), Or.inl rfl, ?_⟩
        simpa [pieceSet, hP, hp, hq, add_assoc] using hx
      · refine ⟨texV1Even (fracEven u2) + texV2 (fracOdd u1), Or.inr rfl, ?_⟩
        simpa [pieceSet, hP, hp, hq, add_assoc] using hx
    obtain ⟨off, hoff, hxoff⟩ := hoff
    have hW := GlueColumns.window_odd u1 off x hxoff
    dsimp only [] at hW
    rcases hoff with rfl | rfl <;>
      simp only [tCo, sCo, tOf, texV1Even, texV2, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub] at hW ⊢ <;>
      rcases hW with ⟨htlo, hthi, hslo, hshi⟩ <;>
      refine ⟨by nlinarith [htlo], fun _ => ?_, fun h => (hph h).elim⟩
    all_goals nlinarith [hslo, hroom1, hroom2]


/-- Coordinate bounds for any site of the even child. -/
theorem even_child_window (w : Word) (x : GInt) (hx : x ∈ evenTile w) :
    1 - tOf (fracEven w) ≤ tCo (fracEven w) x ∧
      tCo (fracEven w) x ≤ (fracEven w).den + (fracEven w).num - 1 ∧
      2 - (fracEven w).den ≤ sCo (fracEven w) x ∧
      sCo (fracEven w) x ≤ tOf (fracEven w) + 2 * (fracEven w).num + (fracEven w).den - 2 ∧
      (fracEven w).num - (fracEven w).den + 1 ≤ x.1 ∧
      x.1 ≤ (fracEven w).den ∧ 0 ≤ x.2 ∧
      x.2 ≤ 2 * (fracEven w).num + (fracEven w).den - 1 := by
  have hs : x ∈ shiftS (tEvenSet w) 0 := ⟨x, hx, by simp⟩
  have hW := GlueColumns.window_even w 0 x hs
  have hB := ClosedPathExcluded.box_shift_even w 0 x hs
  dsimp only [] at hW
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at hW hB
  exact ⟨hW.1, hW.2.1, hW.2.2.1, hW.2.2.2,
    hB.1, hB.2.1, hB.2.2.1, hB.2.2.2⟩

/-- An early odd-parent copy is disjoint from the left first-vector overlap in the even phase. -/
theorem early_odd_excluded_left (w u1 u2 : Word)
    (hreg : regsAt w = (some u1, some u2)) (hlast : w.getLast? = some Digit.two)
    (hph : phase w ≠ 1) (j : ℕ) (hj : j = 0 ∨ j = 1) (x : GInt)
    (hx : x ∈ evenTile w) (hxv : x + texV1Even (fracEven w) ∈ evenTile w)
    (hcopy : x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) j) : False := by
  have hp : (parentsAt w).odd = fracOdd u1 := (regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (regsAt_parents w).2 u2 (by rw [hreg])
  have hn : (fracEven w).num = 2 * (fracOdd u1).num + (fracEven u2).num := by
    simp [fracEven, Parents.current, Parents.combine, hp, hq]
  have hd : (fracEven w).den = 2 * (fracOdd u1).den + (fracEven u2).den := by
    simp [fracEven, Parents.current, Parents.combine, hp, hq]
  have hdet := GlueColumns.det_of w u1 u2 hp hq
  rw [ClosedPathTriOdd.phase_zero_of w hph] at hdet
  norm_num at hdet
  have hdet' : (fracOdd u1).num * (fracEven u2).den -
      (fracOdd u1).den * (fracEven u2).num = -1 := by nlinarith [hdet]
  have hP := (early_odd_parent_window w u1 u2 hreg hlast j hj x hcopy).2.1 hph
  have hC := even_child_window w x hx
  have hCv := even_child_window w (x + texV1Even (fracEven w)) hxv
  have hpos := GlueColumns.pos_even w
  have hppos := GlueColumns.pos_odd u1
  have hlow : -3 * (fracEven w).den ≤ x.1 - x.2 := by omega
  have hleft : sCo (fracEven w) x ≤
      2 * (fracEven w).num + (fracEven w).den - 2 := by
    have hu := hCv.2.2.2.1
    simp only [sCo, tOf, texV1Even, Prod.fst_add, Prod.snd_add] at hu ⊢
    nlinarith
  have hleft' : sCo (fracEven w) x ≤ 3 * (fracEven w).den - 2 := by omega
  have hidentity : (fracOdd u1).den * sCo (fracEven w) x =
      (fracEven w).den * sCo (fracOdd u1) x -
        ((fracOdd u1).num * (fracEven u2).den -
          (fracOdd u1).den * (fracEven u2).num) * (x.1 - x.2) := by
    simp only [sCo, hn, hd]
    ring
  rw [hdet'] at hidentity
  norm_num at hidentity
  have hs1 := mul_le_mul_of_nonneg_left hP (show 0 ≤ (fracEven w).den by omega)
  have hs2 := mul_le_mul_of_nonneg_left hleft' (show 0 ≤ (fracOdd u1).den by omega)
  nlinarith [hidentity, hs1, hs2]


private theorem odd_phase_gap (a b c d : ℤ)
    (ha : 1 ≤ a) (hab : a + 1 ≤ b) (hc : 1 ≤ c) (hcd : c + 2 ≤ d) :
    4 * b * (2 * b + d) ≤
      b * ((2 * b + d)^2 + 2 * (2 * b + d) * (2 * a + c) - (2 * a + c)^2) -
        2 * (2 * b + d) * (b^2 + 2 * b * a - a^2) := by
  let D := 2 * b + d
  let N := 2 * a + c
  let E := D^2 + 2 * D * N - N^2
  let Ep := b^2 + 2 * b * a - a^2
  have hbD : 0 ≤ b * D := mul_nonneg (by omega) (by dsimp [D]; omega)
  have hprod : 0 ≤ b * D * c * (d - c) :=
    mul_nonneg (mul_nonneg hbD (by omega)) (by omega)
  have hid : d * (b * E - 2 * D * Ep - b * D * (d + c)) =
      b * D * c * (d - c) + 2 * (a * d - b * c)^2 := by
    dsimp [D, N, E, Ep]
    ring
  have hgap : 0 ≤ b * E - 2 * D * Ep - b * D * (d + c) := by
    by_contra h
    have hn : b * E - 2 * D * Ep - b * D * (d + c) ≤ -1 := by omega
    have hm := mul_le_mul_of_nonneg_left hn (show 0 ≤ d by omega)
    nlinarith [sq_nonneg (a * d - b * c)]
  have hroom : 0 ≤ b * D * (d + c - 4) := mul_nonneg hbD (by omega)
  dsimp [D, N, E, Ep] at hgap hroom ⊢
  nlinarith

/-- An early odd-parent copy is disjoint from the right first-vector overlap in the odd phase. -/
theorem early_odd_excluded_right (w u1 u2 : Word)
    (hreg : regsAt w = (some u1, some u2)) (hlast : w.getLast? = some Digit.two)
    (hph : phase w = 1) (j : ℕ) (hj : j = 0 ∨ j = 1) (x : GInt)
    (hx : x ∈ evenTile w) (hxv : x - texV1Even (fracEven w) ∈ evenTile w)
    (hcopy : x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) j) : False := by
  have hp : (parentsAt w).odd = fracOdd u1 := (regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (regsAt_parents w).2 u2 (by rw [hreg])
  have hn : (fracEven w).num = 2 * (fracOdd u1).num + (fracEven u2).num := by
    simp [fracEven, Parents.current, Parents.combine, hp, hq]
  have hd : (fracEven w).den = 2 * (fracOdd u1).den + (fracEven u2).den := by
    simp [fracEven, Parents.current, Parents.combine, hp, hq]
  have hdet := GlueColumns.det_of w u1 u2 hp hq
  rw [hph] at hdet
  norm_num at hdet
  have hdet' : (fracOdd u1).num * (fracEven u2).den -
      (fracOdd u1).den * (fracEven u2).num = 1 := by nlinarith [hdet]
  have hP := (early_odd_parent_window w u1 u2 hreg hlast j hj x hcopy).2.2 hph
  have hC := even_child_window w x hx
  have hCv := even_child_window w (x - texV1Even (fracEven w)) hxv
  have hpos := GlueColumns.pos_even w
  have hppos := GlueColumns.pos_odd u1
  have hqpos := GlueColumns.pos_even u2
  have hqpar := GlueColumns.par_even u2
  have hqgap : (fracEven u2).num + 2 ≤ (fracEven u2).den := by omega
  have hlow : -3 * (fracEven w).den ≤ x.1 - x.2 := by omega
  have hright : tOf (fracEven w) + 2 - (fracEven w).den ≤ sCo (fracEven w) x := by
    have hl := hCv.2.2.1
    simp only [sCo, tOf, texV1Even, Prod.fst_sub, Prod.snd_sub] at hl ⊢
    nlinarith
  have hidentity : (fracOdd u1).den * sCo (fracEven w) x =
      (fracEven w).den * sCo (fracOdd u1) x -
        ((fracOdd u1).num * (fracEven u2).den -
          (fracOdd u1).den * (fracEven u2).num) * (x.1 - x.2) := by
    simp only [sCo, hn, hd]
    ring
  rw [hdet'] at hidentity
  norm_num at hidentity
  have hs1 := mul_le_mul_of_nonneg_left hP (show 0 ≤ (fracEven w).den by omega)
  have hs2 := mul_le_mul_of_nonneg_left hright (show 0 ≤ (fracOdd u1).den by omega)
  have hlin : 2 * (fracOdd u1).num + (fracOdd u1).den + 1 ≤
      3 * (fracOdd u1).den - 1 := by omega
  have hlin' := mul_le_mul_of_nonneg_left hlin (show 0 ≤ (fracEven w).den by omega)
  have hgap := odd_phase_gap (fracOdd u1).num (fracOdd u1).den
    (fracEven u2).num (fracEven u2).den (by omega) (by omega) (by omega) hqgap
  rw [← hn, ← hd] at hgap
  simp only [tOf] at hgap hs1 hs2
  nlinarith [hidentity, hs1, hs2, hlin', hgap]


set_option maxHeartbeats 400000 in
/-- An early odd-parent copy is disjoint from the upper second-vector overlap. -/
theorem early_odd_excluded_upper (w u1 u2 : Word)
    (hreg : regsAt w = (some u1, some u2)) (hlast : w.getLast? = some Digit.two)
    (j : ℕ) (hj : j = 0 ∨ j = 1) (y : GInt)
    (hyv : y - texV2 (fracEven w) ∈ evenTile w)
    (hcopy : y ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) j) : False := by
  have hp : (parentsAt w).odd = fracOdd u1 := (regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (regsAt_parents w).2 u2 (by rw [hreg])
  have hn : (fracEven w).num = 2 * (fracOdd u1).num + (fracEven u2).num := by
    simp [fracEven, Parents.current, Parents.combine, hp, hq]
  have hd : (fracEven w).den = 2 * (fracOdd u1).den + (fracEven u2).den := by
    simp [fracEven, Parents.current, Parents.combine, hp, hq]
  have hparent := parent_bounds_after_two w u1 u2 hreg hlast
  have hppos := GlueColumns.pos_odd u1
  have hqpos := GlueColumns.pos_even u2
  have hqpar := GlueColumns.par_even u2
  have hqgap : (fracEven u2).num + 2 ≤ (fracEven u2).den := by omega
  have hpos := GlueColumns.pos_even w
  have hdet := GlueColumns.det_of w u1 u2 hp hq
  have hdethi : (fracOdd u1).num * (fracEven u2).den -
      (fracOdd u1).den * (fracEven u2).num ≤ 1 := by
    by_cases hph : phase w = 1
    · rw [hph] at hdet
      norm_num at hdet
      nlinarith [hdet]
    · rw [ClosedPathTriOdd.phase_zero_of w hph] at hdet
      norm_num at hdet
      nlinarith [hdet]
  let x : GInt := y - texV2 (fracEven w)
  have hW := even_child_window w x hyv
  have hP := (early_odd_parent_window w u1 u2 hreg hlast j hj y hcopy).1
  have hlower : (fracEven u2).num * ((fracOdd u1).den - (fracOdd u1).num) +
      (fracEven u2).den * ((fracOdd u1).num + (fracOdd u1).den) ≤
        tCo (fracOdd u1) x := by
    dsimp [x]
    simp only [tCo, tOf, texV2, Prod.fst_sub, Prod.snd_sub, hn, hd] at hP ⊢
    nlinarith
  have hidentity : (fracEven w).num * tCo (fracOdd u1) x =
      (fracOdd u1).num * tCo (fracEven w) x +
        ((fracOdd u1).num * (fracEven u2).den -
          (fracOdd u1).den * (fracEven u2).num) * x.2 := by
    simp only [tCo, hn, hd]
    ring
  have hdetmul : 0 ≤ (1 - ((fracOdd u1).num * (fracEven u2).den -
      (fracOdd u1).den * (fracEven u2).num)) * x.2 :=
    mul_nonneg (by omega) hW.2.2.2.2.2.2.1
  have hscaled := mul_le_mul_of_nonneg_left hW.2.1
    (show 0 ≤ (fracOdd u1).num by omega)
  have hymax := hW.2.2.2.2.2.2.2
  have hrelation : (fracOdd u1).num * (fracEven w).den =
      (fracOdd u1).den * (fracEven w).num +
        ((fracOdd u1).num * (fracEven u2).den -
          (fracOdd u1).den * (fracEven u2).num) := by
    rw [hn, hd]
    ring
  have hroom : 0 ≤ ((fracEven w).num - 3) * ((fracOdd u1).den + 1) :=
    mul_nonneg (by omega) (by omega)
  have hden : (fracEven w).den ≤ (fracEven w).num * ((fracOdd u1).den + 1) := by
    nlinarith [hroom]
  have hupper : tCo (fracOdd u1) x ≤
      (fracOdd u1).num + 2 * (fracOdd u1).den + 3 := by
    by_contra h
    have hh : (fracOdd u1).num + 2 * (fracOdd u1).den + 4 ≤
        tCo (fracOdd u1) x := by omega
    have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ (fracEven w).num by omega)
    nlinarith [hidentity, hdetmul, hscaled, hh', hden, hrelation, hdethi, hymax]
  have hroom1 : 0 ≤ (fracEven u2).num *
      ((fracOdd u1).den - (fracOdd u1).num) := mul_nonneg (by omega) (by omega)
  have hroom2 : 0 ≤ ((fracEven u2).den - 3) *
      ((fracOdd u1).num + (fracOdd u1).den) := mul_nonneg (by omega) (by omega)
  nlinarith [hlower, hupper, hroom1, hroom2]


private theorem late_odd_kept_of_exclusions (w u1 u2 : Word) (i : ℕ)
    (hi : i = 2 ∨ i = 3) (x : GInt)
    (hx : x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) i)
    (hex : ∀ j, j = 0 ∨ j = 1 →
      x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) j → False) :
    x ∈ keptSet (pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2))
      (pieceFlag (evenP w)) dblEven i := by
  refine ⟨hx, ?_⟩
  rintro ⟨j, hj, hf, hd, hjx⟩
  rcases hi with rfl | rfl <;> interval_cases j <;>
    first
    | (simp [pieceFlag, ClosedPathCycle.evenP_length] at hf; done)
    | (simp [dblEven] at hd; done)
    | exact hex 0 (by simp) hjx
    | exact hex 1 (by simp) hjx

/-- A late odd-parent copy is retained on the appropriate first-vector overlap. -/
theorem late_odd_kept_first_overlap (w u1 u2 : Word)
    (hreg : regsAt w = (some u1, some u2)) (hlast : w.getLast? = some Digit.two)
    (i : ℕ) (hi : i = 2 ∨ i = 3) (x : GInt) (hx : x ∈ evenTile w)
    (hside : (phase w ≠ 1 ∧ x + texV1Even (fracEven w) ∈ evenTile w) ∨
      (phase w = 1 ∧ x - texV1Even (fracEven w) ∈ evenTile w))
    (hcopy : x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) i) :
    x ∈ keptSet (pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2))
      (pieceFlag (evenP w)) dblEven i := by
  apply late_odd_kept_of_exclusions w u1 u2 i hi x hcopy
  intro j hj hjx
  rcases hside with ⟨hph, hxv⟩ | ⟨hph, hxv⟩
  · exact early_odd_excluded_left w u1 u2 hreg hlast hph j hj x hx hxv hjx
  · exact early_odd_excluded_right w u1 u2 hreg hlast hph j hj x hx hxv hjx

/-- A late odd-parent copy is retained on the upper second-vector overlap. -/
theorem late_odd_kept_second_overlap (w u1 u2 : Word)
    (hreg : regsAt w = (some u1, some u2)) (hlast : w.getLast? = some Digit.two)
    (i : ℕ) (hi : i = 2 ∨ i = 3) (y : GInt)
    (hyv : y - texV2 (fracEven w) ∈ evenTile w)
    (hcopy : y ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) i) :
    y ∈ keptSet (pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2))
      (pieceFlag (evenP w)) dblEven i := by
  apply late_odd_kept_of_exclusions w u1 u2 i hi y hcopy
  intro j hj hjx
  exact early_odd_excluded_upper w u1 u2 hreg hlast j hj y hyv hjx


/-- The actual weak glue agrees with a late odd-parent copy on the first-vector overlap. -/
theorem late_odd_values_first_overlap (f : Word → JSlice) (w u1 u2 : Word)
    (hreg : regsAt w = (some u1, some u2)) (hlast : w.getLast? = some Digit.two)
    (κo κe : ℕ → ℤ) (go ge : GInt → ℤ) (hglue : GluedChildren f w u1 u2 κo κe go ge)
    (i : ℕ) (hi : i = 2 ∨ i = 3) (x : GInt) (hx : x ∈ evenTile w)
    (hside : (phase w ≠ 1 ∧ x + texV1Even (fracEven w) ∈ evenTile w) ∨
      (phase w = 1 ∧ x - texV1Even (fracEven w) ∈ evenTile w))
    (hcopy : x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) i) :
    ge x = ClosedPathAssembly.placedEven w (f u1).tOdd.val (f u2).tEven.val 0 i x + κe i := by
  have hn : i < (evenP w).length + (evenQ w).length := by
    rw [ClosedPathCycle.evenP_length, ClosedPathCycle.evenQ_length]
    rcases hi with rfl | rfl <;> omega
  exact hglue.2.2.2.2.2 i hn x
    (late_odd_kept_first_overlap w u1 u2 hreg hlast i hi x hx hside hcopy)

/-- The actual weak glue agrees with a late odd-parent copy on the upper second-vector overlap. -/
theorem late_odd_values_second_overlap (f : Word → JSlice) (w u1 u2 : Word)
    (hreg : regsAt w = (some u1, some u2)) (hlast : w.getLast? = some Digit.two)
    (κo κe : ℕ → ℤ) (go ge : GInt → ℤ) (hglue : GluedChildren f w u1 u2 κo κe go ge)
    (i : ℕ) (hi : i = 2 ∨ i = 3) (y : GInt)
    (hyv : y - texV2 (fracEven w) ∈ evenTile w)
    (hcopy : y ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) i) :
    ge y = ClosedPathAssembly.placedEven w (f u1).tOdd.val (f u2).tEven.val 0 i y + κe i := by
  have hn : i < (evenP w).length + (evenQ w).length := by
    rw [ClosedPathCycle.evenP_length, ClosedPathCycle.evenQ_length]
    rcases hi with rfl | rfl <;> omega
  exact hglue.2.2.2.2.2 i hn y
    (late_odd_kept_second_overlap w u1 u2 hreg hlast i hi y hyv hcopy)

/-- The actual weak glue agrees with the later even-parent copy on its full domain. -/
theorem even_parent_copy_five_values (f : Word → JSlice) (w u1 u2 : Word)
    (hreg : regsAt w = (some u1, some u2)) (hlast : w.getLast? = some Digit.two)
    (κo κe : ℕ → ℤ) (go ge : GInt → ℤ) (hglue : GluedChildren f w u1 u2 κo κe go ge)
    (x : GInt)
    (hcopy : x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 5) :
    ge x = ClosedPathAssembly.placedEven w (f u1).tOdd.val (f u2).tEven.val 0 5 x + κe 5 := by
  apply hglue.2.2.2.2.2 5
  · rw [ClosedPathCycle.evenP_length, ClosedPathCycle.evenQ_length]
    omega
  · exact even_parent_copy_five_kept w u1 u2 hreg hlast x hcopy

end FLatticePaper.Tiles.WeakCorrectedEvenOverlap
