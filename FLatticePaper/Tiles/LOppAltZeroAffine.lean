import FLatticePaper.Tiles.LOppAltZeroHeadTrace
import FLatticePaper.Construction.OddChartParity

/-! # Affine factors in the alternate zero-run chart

The transverse period has even parity, and translating a head by that period
does not change its slope in the common quarter-turn chart. -/

namespace FLatticePaper.Tiles.LOppAltZeroAffine

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict
open LOppAltZeroHeadTrace

/-- The affine factor in the common chart of a positive head. -/
def headSlope (D : JointData) (f : Word → JSlice) (v : Word) (s : Digit) (i : ℕ) : Site :=
  JointRot.rotR (CorrectedHeadHeights.head D f (v ++ [s]) true true i).aff -
    (altCf v true).2 - JointRot.hHalf (headChartOffset D f v s i)

/-- The top-edge factor of the standard opposite entry in the same chart. -/
def oppositeSlope (u : Word) : Site :=
  ((fracOdd (swapW u)).num, -(fracOdd (swapW u)).den) +
    JointRot.rotR (CorrectedLQ.affQ (u ++ [Digit.three]) false)

/-- In the odd phase the unreflected bottom trace need not have the standard
top-edge slope, for either exit. -/
theorem odd_phase_unreflected_factors (D : JointData) (f : Word → JSlice) :
    headSlope D f [Digit.one] Digit.two 0 = ((-8 : ℤ), 5) ∧
      oppositeSlope [Digit.one, Digit.two] = ((-1 : ℤ), -11) ∧
      headSlope D f [Digit.two, Digit.one, Digit.one] Digit.one 0 = ((-26 : ℤ), 19) ∧
      oppositeSlope [Digit.two, Digit.one, Digit.one, Digit.one] = ((-7 : ℤ), -65) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- All four period vectors have even coordinate sum. -/
theorem period_vectors_even (u : Word) :
    EvenSite (vP1 u) ∧ EvenSite (vP2 u) ∧ EvenSite (vQ1 u) ∧ EvenSite (vQ2 u) := by
  have hq : ((parentsAt u).even.num + (parentsAt u).even.den) % 2 = 0 :=
    (parentsAt_valid u).even_parity
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [EvenSite, vP1, vP2, vQ1, vQ2, texV1Odd, texV1Even, texV2] <;> omega

private theorem even_smul (n : ℤ) (a : Site) (ha : EvenSite a) : EvenSite (n • a) := by
  unfold EvenSite at ha ⊢
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero ha
  apply Int.emod_eq_zero_of_dvd
  refine ⟨n * k, ?_⟩
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [← mul_add, hk]
  ring

/-- Every integer combination of the four period vectors is even. -/
theorem alt_offset_even (u : Word) (c : AltCoeff) : EvenSite (altOff u c) := by
  obtain ⟨hp, hq, hr, hs⟩ := period_vectors_even u
  have h : altOff u c = c.1 • vP1 u + c.2.1 • vP2 u +
      c.2.2.1 • vQ1 u + c.2.2.2 • vQ2 u := by
    apply Prod.ext <;> simp [altOff, coeffOff]
  rw [h]
  exact evenSite_add (evenSite_add (evenSite_add (even_smul _ _ hp) (even_smul _ _ hq))
    (even_smul _ _ hr)) (even_smul _ _ hs)

private theorem initial_even (u : Word) : EvenSite (evenLInitOff u true) := by
  obtain ⟨_, _, hq, _⟩ := period_vectors_even u
  cases h : W1Odd u <;> simp [evenLInitOff, q0Off, offsetQ0, h, evenSite_zero, hq]

/-- Every positive elongated head offset is even in the enclosing child. -/
theorem head_offset_even (D : JointData) (f : Word → JSlice) (u : Word) (i : ℕ) :
    EvenSite (CorrectedHeadHeights.head D f u true true i).off := by
  change EvenSite (evenLInitOff u true +
    altOff (stripTrailing Digit.three u)
      ((trailingCount Digit.three u : ℤ) • (JointRot.eK u true).1 +
        (JointRot.eK u true).2.1 + (JointRot.eK u true).2.2.1 +
        ((i : ℤ) + 1) • (JointRot.eK u true).2.2.2) +
    CorrectedHeadColumn.evenOff u true true)
  apply evenSite_add (evenSite_add (initial_even u) (alt_offset_even _ _))
  change EvenSite (altOff (u ++ [Digit.three]) _)
  exact alt_offset_even _ _

private theorem standard_center_even (u : Word) : EvenSite (texV1Even (fracEven u)) := by
  have hq : ((fracEven u).num + (fracEven u).den) % 2 = 0 :=
    (parentsAt_valid u).current_even_parity
  change ((fracEven u).den + (fracEven u).num) % 2 = 0
  omega

private theorem alternate_center_even (v : Word) :
    EvenSite ((altCf v true).1 + ((0 : ℤ), (1 : ℤ))) := by
  obtain ⟨_, hp, hq, _⟩ := period_vectors_even v
  unfold EvenSite at hp hq ⊢
  cases h : W1Odd v <;>
    simp only [altCf, h, Bool.false_eq_true, if_false, if_true, texV1Odd,
      Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> omega

private theorem even_rotR (a : Site) (ha : EvenSite a) : EvenSite (JointRot.rotR a) := by
  unfold EvenSite at ha ⊢
  simp only [JointRot.rotR]
  omega

/-- Both head chart offsets, and in fact every positive head offset, are even. -/
theorem head_chart_even (D : JointData) (f : Word → JSlice) (v : Word) (s : Digit) (i : ℕ) :
    EvenSite (headChartOffset D f v s i) := by
  let u := v ++ [s]
  have he : EvenSite (CorrectedLQ.offQ (u ++ [Digit.three]) false) := by
    change EvenSite (altOff (u ++ [Digit.three]) _)
    exact alt_offset_even _ _
  have hc : EvenSite (oppositeOrigin u - (altCf v true).1) := by
    have e : oppositeOrigin u - (altCf v true).1 =
        (texV1Even (fracEven u) + CorrectedLQ.offQ (u ++ [Digit.three]) false) -
          ((altCf v true).1 + ((0 : ℤ), (1 : ℤ))) := by
      simp only [oppositeOrigin]
      abel
    rw [e]
    exact evenSite_sub (evenSite_add (standard_center_even u) he) (alternate_center_even v)
  unfold headChartOffset
  exact even_rotR _ (evenSite_sub hc (head_offset_even D f u i))

/-- The rotated transverse period has even coordinate sum. -/
theorem rotated_period_even (u : Word) : EvenSite (JointRot.rotR (vP2 u)) := by
  simp only [EvenSite, JointRot.rotR, vP2, texV2]
  omega

/-- On even sites the half-turn correction factor is additive under subtraction. -/
theorem hHalf_sub (a b : Site) (ha : EvenSite a) (hb : EvenSite b) :
    JointRot.hHalf (a - b) = JointRot.hHalf a - JointRot.hHalf b := by
  unfold EvenSite at ha hb
  apply Prod.ext <;>
    simp only [JointRot.hHalf, Prod.fst_sub, Prod.snd_sub] <;> omega

/-- The rotated affine period cancels the change in the rotation correction. -/
theorem rotated_period_factor (u : Word) :
    JointRot.rotR (aP2 u) + JointRot.hHalf (JointRot.rotR (vP2 u)) = 0 := by
  apply Prod.ext <;>
    simp only [aP2, vP2, offsetA, texV2, JointRot.rotR, JointRot.hHalf,
      Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] <;> omega

/-- The two first heads have the same common-chart slope. Their physical
placements and period are those of `head_stride`. -/
theorem head_slopes_eq (D : JointData) (f : Word → JSlice) (v : Word) (s : Digit)
    (hs : s ≠ Digit.three)
    (hg : GoodBelow D f (((v ++ [s]) ++ [Digit.three]).length)) :
    headSlope D f v s 1 = headSlope D f v s 0 := by
  let u := v ++ [s]
  let H := CorrectedHeadHeights.head D f u true true
  have h := head_stride D f v s hs hg
  have hδ := h.2.2.1
  have ha := h.2.1
  have he := head_chart_even D f v s 0
  have hrot : JointRot.rotR ((H 0).aff + aP2 u) =
      JointRot.rotR (H 0).aff + JointRot.rotR (aP2 u) := by
    apply Prod.ext
    · rfl
    · simp [JointRot.rotR, add_comm]
  have hz := rotated_period_factor u
  dsimp only [H, u] at hrot hz
  unfold headSlope
  rw [ha, hδ, hHalf_sub _ _ he (rotated_period_even u), hrot]
  dsimp only [u] at hz ⊢
  have hz1 := congrArg Prod.fst hz
  have hz2 := congrArg Prod.snd hz
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub,
    Prod.snd_sub, Prod.fst_zero, Prod.snd_zero] at hz1 hz2 ⊢ <;> omega

/-- The two placed bottom traces have an affine expression without an extra
parity hypothesis. The remaining membership conditions are the boundary
overlap conditions used by the alternate trace provider. -/
theorem affine_bottom_traces (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hAB : PaperAltBdry D)
    (hAnc : PaperAltAnc D) (f : Word → JSlice) (v : Word) (s : Digit)
    (hs : s ≠ Digit.three)
    (hg : GoodBelow D f (((v ++ [s]) ++ [Digit.three]).length)) :
    ∃ C : ℤ, ∀ (i : Fin 2) (x : Site),
      let H := CorrectedHeadHeights.head D f (v ++ [s]) true true i.val
      let δ := headChartOffset D f v s i.val
      let y := x + δ
      let z := mulI x + oppositeOrigin (v ++ [s])
      y ∈ evenTile (swapW v) →
      y + texV2 (fracEven (swapW v)) ∈ evenTile (swapW v) →
      z ∈ H.placed ∧ pieceVal H z - h0 x =
        dotS (headSlope D f v s i.val) x +
          (C + dotS H.aff (oppositeOrigin (v ++ [s])) -
            dotS (altCf v true).2 δ - centeredQuarterTurnCorrection δ) := by
  obtain ⟨C, hC⟩ := placed_bottom_traces D hS hA hAB hAnc f v s hs hg
  refine ⟨C, fun i x => ?_⟩
  dsimp only
  intro hy hy'
  have h := hC i x hy hy'
  exact ⟨h.1, h.2.2 (head_chart_even D f v s i.val)⟩

/-- The half-turned alternate boundary trace in the same physical chart.
The hypotheses describe the bottom overlap before the half turn; the displayed
factor retains the half-turn affine term and both rotation corrections. -/
theorem reflected_head_traces (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hAB : PaperAltBdry D)
    (hAnc : PaperAltAnc D) (f : Word → JSlice) (v : Word) (s : Digit)
    (hs : s ≠ Digit.three)
    (hg : GoodBelow D f (((v ++ [s]) ++ [Digit.three]).length)) :
    ∃ C : ℤ, ∀ (i : Fin 2) (x : Site),
      let H := CorrectedHeadHeights.head D f (v ++ [s]) true true i.val
      let y := x + headChartOffset D f v s i.val
      let t := altD (swapW v) false - y
      let z := mulI x + oppositeOrigin (v ++ [s])
      t ∈ evenTile (swapW v) →
      t + texV2 (fracEven (swapW v)) ∈ evenTile (swapW v) →
      z ∈ H.placed ∧
      2 * (pieceVal H z - h0 x) =
        2 * (h0 y - h0 x - dotS (altCf v true).2 y + dotS H.aff z + C) +
          dotS (altE (swapW v)) (altD (swapW v) false) - 2 * dotS (altE (swapW v)) t := by
  let u := v ++ [s]
  let w := u ++ [Digit.three]
  have hv : v.length < w.length := by simp [u, w]
  have hrv : (swapW v).length < w.length := by rwa [JointRot.length_swapW]
  have sl (k : Word) (hk : k.length < w.length) :=
    JointRot.family_slopes D f k.length (fun l hl => (hg l (lt_of_le_of_lt hl hk)).1)
      (JointRot.baseSlopes_paper D hS hA) k le_rfl
  obtain ⟨β, -, -, hhalf, hbottom⟩ := AltLatticeOddWFamily.alt_parent_data D hAB f (swapW v)
    (hg (swapW v) hrv).1 (hg (swapW v) hrv).2 (sl (swapW v) hrv).2.2.2 (hAnc (swapW v)).1
  have hrot := JointRot.rawRot_of_altRotation_slopes (f v).aOdd (f (swapW v)).aEven
    (altCf v true).1 (altCf v true).2 (hg v hv).2.2.2.1.2.2.1
    (sl v hv).2.2.1 (sl (swapW v) hrv).2.2.2
  obtain ⟨R, hR⟩ := hrot
  refine ⟨β - R, fun i x => ?_⟩
  dsimp only
  intro ht ht'
  let H := CorrectedHeadHeights.head D f u true true i.val
  let y := x + headChartOffset D f v s i.val
  let t := altD (swapW v) false - y
  let z := mulI x + oppositeOrigin u
  have hb := hbottom t ht ht'
  obtain ⟨hy, hh⟩ := hhalf t hb.1
  have heq : altD (swapW v) false - t = y := by dsimp [t]; abel
  rw [heq] at hy hh
  obtain ⟨hm, hr⟩ := hR y hy
  have hchart : mulI y + (altCf v true).1 + H.off = z :=
    head_chart_site D f v s i.val x
  have hsub : z - H.off = mulI y + (altCf v true).1 := by rw [← hchart]; abel
  have hodo : H.odo = (f v).aOdd := head_odo D f v s hs i.val
  constructor
  · rw [JointRot.mem_placed, hodo, hsub]
    exact hm
  · unfold pieceVal
    rw [hodo, hsub]
    linarith only [hr, hb.2, hh]

end FLatticePaper.Tiles.LOppAltZeroAffine
