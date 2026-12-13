import FLatticePaper.Tiles.LOppAltZeroPlacedTrace
import FLatticePaper.Tiles.AltLatticeOddWFamily

/-! # Rotated bottom traces of the first two alternate heads

The two positive heads are read in the quarter-turn chart of the opposite
standard entry. The bottom trace is stated on the overlap portion supplied by
the alternate boundary theorem, with the rotation and placement terms kept. -/

namespace FLatticePaper.Tiles.LOppAltZeroHeadTrace

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue SurgicalWeak

/-- The origin of the standard opposite entry in the original physical frame,
after including the center of its quarter turn. -/
def oppositeOrigin (u : Word) : Site :=
  texV1Even (fracEven u) - ((0 : ℤ), (1 : ℤ)) +
    CorrectedLQ.offQ (u ++ [Digit.three]) false

/-- The chart has the same physical point as the placed standard trace. -/
theorem opposite_chart_site (u : Word) (x : Site) :
    mulI x + (texV1Even (fracEven u) - ((0 : ℤ), (1 : ℤ))) +
        CorrectedLQ.offQ (u ++ [Digit.three]) false =
      mulI x + oppositeOrigin u := by
  simp only [oppositeOrigin, add_assoc]

/-- The local rotated head coordinate is the common coordinate plus this
offset. The head is the positive elongated head in the enclosing child. -/
def headChartOffset (D : JointData) (f : Word → JSlice) (v : Word) (s : Digit) (i : ℕ) : Site :=
  JointRot.rotR (oppositeOrigin (v ++ [s]) - (altCf v true).1 -
    (CorrectedHeadHeights.head D f (v ++ [s]) true true i).off)

/-- Both charts give the same physical point before evaluating either piece. -/
theorem head_chart_site (D : JointData) (f : Word → JSlice) (v : Word) (s : Digit) (i : ℕ) (x : Site) :
    mulI (x + headChartOffset D f v s i) + (altCf v true).1 +
        (CorrectedHeadHeights.head D f (v ++ [s]) true true i).off =
      mulI x + oppositeOrigin (v ++ [s]) := by
  ext <;> simp [headChartOffset, mulI, JointRot.rotR] <;> ring

/-- At a zero-run exit each placed head uses the inherited alternate odd
odometer of the preceding word. -/
theorem head_odo (D : JointData) (f : Word → JSlice) (v : Word) (s : Digit)
    (hs : s ≠ Digit.three) (i : ℕ) :
    (CorrectedHeadHeights.head D f (v ++ [s]) true true i).odo = (f v).aOdd := by
  let u := v ++ [s]
  have hv : v.length < u.length := by simp [u]
  have hstrip : stripTrailing Digit.three u = u := by
    simp [u, JointRot.stripTrailing_snoc, hs]
  have hreg : (regsAt (stripTrailing Digit.three u)).1 = some v := by
    rw [hstrip]
    exact ConnectedAltL.regs_pre_fst v s hs
  change regOdo D.S (fun w => (below f u w).aOdd) (fun w => (below f u w).aEven)
    (regsAt (stripTrailing Digit.three u)).1 true = _
  rw [hreg]
  exact congrArg JSlice.aOdd (JointRot.below_of_lt f u v hv)

/-- The two physical head placements, their chart offsets, and the inherited
period use the same transverse vector and affine factor. -/
theorem head_stride (D : JointData) (f : Word → JSlice) (v : Word) (s : Digit)
    (hs : s ≠ Digit.three)
    (hg : GoodBelow D f (((v ++ [s]) ++ [Digit.three]).length)) :
    let u := v ++ [s]
    let H := CorrectedHeadHeights.head D f u true true
    (H 1).off = (H 0).off + vP2 u ∧
    (H 1).aff = (H 0).aff + aP2 u ∧
    headChartOffset D f v s 1 = headChartOffset D f v s 0 - JointRot.rotR (vP2 u) ∧
    LatticeSelfCompatible (f v).aOdd (vP2 u) (aP2 u) := by
  let u := v ++ [s]
  have hstrip : stripTrailing Digit.three u = u := by
    simp [u, JointRot.stripTrailing_snoc, hs]
  have h := CorrectedHeadHeights.stride D f u true true 1
  simp only [if_true, Nat.cast_one, one_smul, hstrip] at h
  refine ⟨h.1, h.2, ?_, LOppAltZeroContact.head_register_period D f v s hs hg⟩
  unfold headChartOffset
  rw [h.1]
  ext <;> simp [JointRot.rotR] <;> ring

/-- The two positive heads have the alternate bottom trace in the same
physical chart as the opposite standard entry. The two standard-tile membership
hypotheses are exactly the overlap form of the bottom trace. `PaperAltAnc`
supplies the zero anchor (for the paper data, `JointFamilyPaper.paper_anc`).
When the translated chart offset has even coordinate sum, the last clause
also displays the slope and intercept in that common chart. -/
theorem placed_bottom_traces (D : JointData) (hS : D.S = WeakStepPaper.paperS)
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
      z ∈ H.placed ∧
      pieceVal H z - h0 x =
        h0 y - h0 x - dotS (altCf v true).2 y + dotS H.aff z + C ∧
      (EvenSite δ → pieceVal H z - h0 x =
        dotS (JointRot.rotR H.aff - (altCf v true).2 - JointRot.hHalf δ) x +
          (C + dotS H.aff (oppositeOrigin (v ++ [s])) -
            dotS (altCf v true).2 δ - centeredQuarterTurnCorrection δ)) := by
  let u := v ++ [s]
  let w := u ++ [Digit.three]
  have hv : v.length < w.length := by simp [u, w]
  have hrv : (swapW v).length < w.length := by rwa [JointRot.length_swapW]
  have sl (k : Word) (hk : k.length < w.length) :=
    JointRot.family_slopes D f k.length (fun l hl => (hg l (lt_of_le_of_lt hl hk)).1)
      (JointRot.baseSlopes_paper D hS hA) k le_rfl
  obtain ⟨β, -, -, -, hbottom⟩ := AltLatticeOddWFamily.alt_parent_data D hAB f (swapW v)
    (hg (swapW v) hrv).1 (hg (swapW v) hrv).2 (sl (swapW v) hrv).2.2.2 (hAnc (swapW v)).1
  have hrot := JointRot.rawRot_of_altRotation_slopes (f v).aOdd (f (swapW v)).aEven
    (altCf v true).1 (altCf v true).2 (hg v hv).2.2.2.1.2.2.1
    (sl v hv).2.2.1 (sl (swapW v) hrv).2.2.2
  obtain ⟨R, hR⟩ := hrot
  refine ⟨β - R, fun i x => ?_⟩
  dsimp only
  intro hy hy'
  let H := CorrectedHeadHeights.head D f u true true i.val
  let δ := headChartOffset D f v s i.val
  let y := x + δ
  let z := mulI x + oppositeOrigin u
  have hchart : mulI y + (altCf v true).1 + H.off = z :=
    head_chart_site D f v s i.val x
  have hsub : z - H.off = mulI y + (altCf v true).1 := by rw [← hchart]; abel
  have hodo : H.odo = (f v).aOdd := head_odo D f v s hs i.val
  have hb := hbottom y hy hy'
  obtain ⟨hm, hr⟩ := hR y hb.1
  have hz : z ∈ H.placed := by
    rw [JointRot.mem_placed, hodo, hsub]
    exact hm
  have hval : pieceVal H z - h0 x =
      h0 y - h0 x - dotS (altCf v true).2 y + dotS H.aff z + (β - R) := by
    unfold pieceVal
    rw [hodo, hsub]
    linarith only [hr, hb.2]
  refine ⟨hz, hval, fun he => ?_⟩
  have hquad := JointRot.h0_sub y δ he
  have heq : y - δ = x := by dsimp [y]; abel
  rw [heq] at hquad
  dsimp only [y, z] at hquad hval ⊢
  simp only [dotS, mulI, JointRot.rotR, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub] at hquad hval ⊢
  linarith only [hquad, hval]

end FLatticePaper.Tiles.LOppAltZeroHeadTrace
