import FLatticePaper.Tiles.LOppAltZeroEntryTwoCycle
import FLatticePaper.Tiles.LOppAltZeroSecondWordPeriod
import FLatticePaper.Tiles.VerticalCover

/-! # The retained odd side at the direct entry-two contact

The positive corrected odd copy reads the ordinary odd right-side trace
at the actual first-period overlap. -/

namespace FLatticePaper.Tiles.LOppAltZeroEntryTwoCorrected

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly LCorrecProps CorrectedHeadHeights SiteStrings CorrectedCellsBands
open LOppAltZeroEntryTwoContact LOppAltZeroEntryTwoDirect LOppAltZeroEntryTwoSchedule
open LOppAltZeroEntryTwoCycle

/-- A standard odd first-period overlap on the right belongs both to the
actual right string and to the right boundary walk. -/
theorem odd_right_overlap_string_edge (p : Word) (x : Site)
    (hx : x ∈ oddTile p) (hxX : x - texV1Odd (fracOdd p) ∈ oddTile p) :
    x ∈ placedSites (sideString (hWordOf p false) (vWordOf p false) 0 .vPlus) ∧
      MixedCompatEdges.edge (hWordOf p false) (hWordOf (swapW p) true)
        (texV1Odd (fracOdd p)) (texV2 (fracOdd p)) .vPlus x := by
  have hw := OverlapSides.odd_right_of_overlap p x hx hxX
  have hcover := VerticalCover.S3_odd p x hw
  have hs : x ∈ placedSites (sideString (hWordOf p false) (vWordOf p false) 0 .vPlus) := by
    change x ∈ placedSites (vStringAt (vWordOf p false) (lastPosOf (hStringAt (hWordOf p false) 0)))
    exact (StdPseudoAnchoredSets.mem_placedSites_iff_tileCovers _ _).2 hcover
  have hrot : StandardBoundary.oddRight p =
      (gH (hWordOf (swapW p) true)).map Unit4.mulI := by
    rw [VerticalRight.oddRight_eq_gV, gV]
    exact congrArg (fun s => (gH s).map Unit4.mulI) (VerticalRight.flipW_vWordOf p false)
  have hsum : F2Word.sum (StandardBoundary.oddBottom p) =
      texV1Odd (fracOdd p) - ((0 : ℤ), (1 : ℤ)) := by
    have h := H3Data.sum_oddBottom_eq p
    simpa [fracOdd, texV1Odd] using h
  rw [hrot, VerticalRight.walk_map_mulI_shift, List.mem_map] at hw
  obtain ⟨y, hy, hpoint⟩ := hw
  refine ⟨hs, ?_⟩
  change ∃ y ∈ F2Word.walk 0 (gH (hWordOf (swapW p) true)),
    x = mulI y + (texV1Odd (fracOdd p) - ((0 : ℤ), (1 : ℤ)))
  refine ⟨y, hy, ?_⟩
  rw [← hpoint, hsum]
  apply Prod.ext <;> simp [rotI, mulI] <;> ring

/-- The positive elongated odd correction has one retained-side reading
on all actual right first-period overlap sites. -/
theorem retained_odd_right_trace (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = true) (hlast : v.getLast? = some Digit.two) :
    let p := v.dropLast
    let X := texV1Odd (fracOdd p)
    ∃ C : ℤ, ∀ x ∈ oddTile p, x - X ∈ oddTile p →
      x ∈ ((f p).lOdd true true).dom ∧ x ∈ (f p).tOdd.dom ∧
        ((f p).lOdd true true).val x + h0 (x - X) = C := by
  let p := v.dropLast
  let X := texV1Odd (fracOdd p)
  have hlt : p.length < (((v ++ [Digit.one]) ++ [Digit.three]).length) := by
    have h := JointRot.dropLast_length_lt hlast
    dsimp [p]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hvform := JointRot.eq_dropLast_append hlast
  have hphase : W1Odd p = true := by
    have h := ConnectedAltL.W1Odd_snoc_two p
    rw [← hvform, hp] at h
    exact h.symm
  have hdef : OddLDefined p := JointRot.oddLDefined_dropLast hv hlast
  have hL := (((hg p hlt).1.2.2.2).1 true true hdef).2
  rw [hlS] at hL
  obtain ⟨_, cL, hL⟩ := hL
  have hside : Side.vPlus ∈ paperLSides true (W1Odd p) true true := by
    simp [paperLSides, hphase]
  obtain ⟨cT, hT⟩ := LOppAltZeroSecondWordPeriod.odd_side_trace D hS hA f p _ hg hlt .vPlus
  refine ⟨cT + cL, ?_⟩
  intro x hx hxX
  have hsites := odd_right_overlap_string_edge p x hx hxX
  obtain ⟨hLx, hTx, hval⟩ := hL .vPlus hside x hsites.1
  have htrace := hT x hTx hsites.2
  simp only [MixedCompatEdges.edgeHeight] at htrace
  exact ⟨hLx, hTx, by linarith only [hval, htrace]⟩

/-- Translating the harmonic correction by the old even transverse
period cancels its affine factor in a difference. -/
theorem old_even_correction_shift (v : Word) (δ : Site) :
    centeredQuarterTurnCorrection (vP2 v - vQ2 v) -
        centeredQuarterTurnCorrection (vP2 v - vQ2 v + δ) - dotS (aQ2 v) δ =
      centeredQuarterTurnCorrection (vP2 v) - centeredQuarterTurnCorrection (vP2 v + δ) := by
  let Y := vP2 v
  let V := vQ2 v
  let Q := aQ2 v
  have hV : EvenSite V := (LOppAltZeroAffine.period_vectors_even v).2.2.2
  have h1 := centeredQuarterTurnCorrection_add (Y - V) hV
  have h2 := centeredQuarterTurnCorrection_add (Y - V + δ) hV
  have hX : (V.1 + V.2) / 2 = Q.1 := by
    simp only [V, Q, vQ2, aQ2, texV2, offsetA]
    omega
  have hY : (V.1 - V.2) / 2 = Q.2 := by
    simp only [V, Q, vQ2, aQ2, texV2, offsetA]
    omega
  rw [hX, hY] at h1 h2
  have he1 : Y - V + V = Y := by abel
  have he2 : Y - V + δ + V = Y + δ := by abel
  rw [he1] at h1
  rw [he2] at h2
  simp only [dotS, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at h1 h2 ⊢
  linarith only [h1, h2]

/-- The two supported odd right-overlap sites are read through actual
alternate entry two, giving the corrected raw increment. -/
theorem final_two_corrected_increment (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = true) (hlast : v.getLast? = some Digit.two)
    (hx₀ : vP1 v + vP2 v - vQ2 v ∈ oddTile v.dropLast)
    (hx₀X : vP2 v - vQ2 v ∈ oddTile v.dropLast)
    (hx₁ : vP1 v + vP2 v - vQ2 v + contactStep v ∈ oddTile v.dropLast)
    (hx₁X : vP2 v - vQ2 v + contactStep v ∈ oddTile v.dropLast) :
    let u := v ++ [Digit.one]
    let r := vP2 v + vQ1 u
    let δ := contactStep v
    (aOP D f v)[2]? = some
        (stdPiece ((f v.dropLast).lOdd true true) (vQ1 v + vQ2 v) (aQ2 v)) ∧
      r ∈ (f v).aOdd.dom ∧ r + δ ∈ (f v).aOdd.dom ∧
      (f v).aOdd.val r - (f v).aOdd.val (r + δ) =
        centeredQuarterTurnCorrection (vP2 v) -
          centeredQuarterTurnCorrection (vP2 v + δ) := by
  let u := v ++ [Digit.one]
  let r := vP2 v + vQ1 u
  let δ := contactStep v
  let X := vP1 v
  let Y := vP2 v
  let V := vQ2 v
  let p := v.dropLast
  let x₀ := X + Y - V
  let x₁ := x₀ + δ
  let O := stdPiece ((f p).lOdd true true) (vQ1 v + V) (aQ2 v)
  have haxes := AltParentSharedSites.axes_at v true
  have hW : vQ1 u = X + vQ1 v := by
    simpa [u, X, CorrectedPlacementFrames.exit] using haxes.2.2.1
  have hreg : (regsAt v).1 = some p := by
    have hvform := JointRot.eq_dropLast_append hlast
    rw [hvform]
    exact ConnectedAltL.regs_pre_fst p Digit.two (by decide)
  have hX : texV1Odd (fracOdd p) = X := by
    change texV1Odd ((parentsAt p).current .odd) = vP1 v
    rw [(JointRot.parents_of_regs v).1 p hreg]
    rfl
  have hx₀' : x₀ - texV1Odd (fracOdd p) ∈ oddTile p := by
    rw [hX]
    have he : x₀ - X = Y - V := by dsimp [x₀]; abel
    rwa [he]
  have hx₁' : x₁ - texV1Odd (fracOdd p) ∈ oddTile p := by
    rw [hX]
    have he : x₁ - X = Y - V + δ := by dsimp [x₁, x₀]; abel
    rwa [he]
  obtain ⟨c, hc⟩ := retained_odd_right_trace D hS hA hlS f v hv hg hp hlast
  have hc₀ := hc x₀ hx₀ hx₀'
  have hc₁ := hc x₁ hx₁ hx₁'
  change x₀ ∈ ((f p).lOdd true true).dom ∧ x₀ ∈ (f p).tOdd.dom ∧
    ((f p).lOdd true true).val x₀ + h0 (x₀ - texV1Odd (fracOdd p)) = c at hc₀
  change x₁ ∈ ((f p).lOdd true true).dom ∧ x₁ ∈ (f p).tOdd.dom ∧
    ((f p).lOdd true true).val x₁ + h0 (x₁ - texV1Odd (fracOdd p)) = c at hc₁
  rw [hX] at hc₀ hc₁
  have hr₀ : r - (vQ1 v + V) = x₀ := by dsimp [r, x₀]; rw [hW]; abel
  have hr₁ : r + δ - (vQ1 v + V) = x₁ := by dsimp [x₁]; rw [← hr₀]; abel
  have hO₀ : r ∈ O.placed := by
    rw [JointRot.mem_placed]
    change r - (vQ1 v + V) ∈ ((f p).lOdd true true).dom
    rw [hr₀]
    exact hc₀.1
  have hO₁ : r + δ ∈ O.placed := by
    rw [JointRot.mem_placed]
    change r + δ - (vQ1 v + V) ∈ ((f p).lOdd true true).dom
    rw [hr₁]
    exact hc₁.1
  obtain ⟨heO, _, bO, _, hO, _⟩ := final_two_entry_readings D f v hv hg hp hlast
  have hvlen : v.length < (((v ++ [Digit.one]) ++ [Digit.three]).length) := by simp
  have hR : RespectsPieces (f v).aOdd (aOP D f v) :=
    ((hg v hvlen).1.2.2.1.2.1 hv).2.2.1
  have hm₀ : r ∈ (f v).aOdd.dom := by
    rw [hR.1]
    exact JointGlue.mem_pieceUnion.mpr ⟨O, List.mem_of_getElem? heO, hO₀⟩
  have hm₁ : r + δ ∈ (f v).aOdd.dom := by
    rw [hR.1]
    exact JointGlue.mem_pieceUnion.mpr ⟨O, List.mem_of_getElem? heO, hO₁⟩
  have hval₀ := hO r hO₀
  have hval₁ := hO (r + δ) hO₁
  change (f v).aOdd.val r = ((f p).lOdd true true).val (r - (vQ1 v + V)) +
    dotS (aQ2 v) r + bO at hval₀
  change (f v).aOdd.val (r + δ) = ((f p).lOdd true true).val (r + δ - (vQ1 v + V)) +
    dotS (aQ2 v) (r + δ) + bO at hval₁
  rw [hr₀] at hval₀
  rw [hr₁] at hval₁
  have he₀ : x₀ - X = Y - V := by dsimp [x₀]; abel
  have he₁ : x₁ - X = Y - V + δ := by dsimp [x₁, x₀]; abel
  rw [he₀] at hc₀
  rw [he₁] at hc₁
  have hcorr := old_even_correction_shift v δ
  change centeredQuarterTurnCorrection (Y - V) -
      centeredQuarterTurnCorrection (Y - V + δ) - dotS (aQ2 v) δ =
    centeredQuarterTurnCorrection Y - centeredQuarterTurnCorrection (Y + δ) at hcorr
  simp only [h0, dotS, Prod.fst_add, Prod.snd_add] at hc₀ hc₁ hval₀ hval₁ hcorr ⊢
  refine ⟨heO, hm₀, hm₁, ?_⟩
  linarith only [hc₀.2.2, hc₁.2.2, hval₀, hval₁, hcorr]

/-- The shifted even transverse corner and its first-period translate
are in the even band without an ordering assumption on the odd parent. -/
theorem shifted_even_corner_bands (k l : ℤ) (hk : 1 ≤ k) (hkl : k < l)
    (hpar : (k + l) % 2 = 0) (hne : l ≠ 2 * k) :
    let U : Site := (l, k)
    let V : Site := (k - l, k + l)
    let δ : Site := if 2 * k > l then (1, -3) else (1, -2)
    Band U V 0 0 (V + δ) ∧ Band U V 0 0 (U + V + δ) := by
  let U : Site := (l, k)
  let V : Site := (k - l, k + l)
  let δ : Site := if 2 * k > l then (1, -3) else (1, -2)
  change Band U V 0 0 (V + δ) ∧ Band U V 0 0 (U + V + δ)
  have hU : EvenSite U := by unfold EvenSite; dsimp [U]; omega
  have h1 : 0 ≤ (l - k - 1) * (l + k) := mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ l * (k - 1) := mul_nonneg (by omega) (by omega)
  have harea : 0 ≤ CorrectedCellsBands.cross U V := by
    simp only [U, V, CorrectedCellsBands.cross]
    nlinarith only [h1, h2, hk, hkl]
  by_cases h : 2 * k > l
  · have hprobe : ¬ 3 * k ≤ l := by omega
    have ho : oddSite (V + δ) = false := by
      unfold oddSite
      simp only [decide_eq_false_iff_not, V, δ, if_pos h, Prod.fst_add, Prod.snd_add]
      omega
    have hc : allowances U V false =
        (-2 * k, CorrectedCellsBands.cross U V - l + k, 0,
          CorrectedCellsBands.cross U V + 2 * k) := by
      simp [allowances, probe, U, V, CorrectedCellsBands.cross, mulI, hprobe]; ring_nf; simp
    have hlo : -2 * k ≤ CorrectedCellsBands.cross U (V + δ) := by
      simp only [U, V, δ, if_pos h, CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add]
      nlinarith only [h1, h2, hk, hkl]
    have hhi : CorrectedCellsBands.cross U (V + δ) ≤ CorrectedCellsBands.cross U V - l + k := by
      simp only [U, V, δ, if_pos h, CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add]
      nlinarith only [hk, hkl]
    have ht : 0 ≤ CorrectedCellsBands.cross (V + δ) V ∧
        CorrectedCellsBands.cross (V + δ) V ≤ 2 * k := by
      simp only [V, δ, if_pos h, CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add]
      constructor <;> nlinarith only [h, hkl]
    have hb : Band U V 0 0 (V + δ) := by
      simp only [Band, ho, hc, Nat.cast_zero, zero_mul, add_zero]
      exact ⟨hlo, hhi, ht.1, by linarith only [ht.2, harea]⟩
    have hbU : Band U V 0 0 (V + δ + U) := by
      apply (LOppAltZeroFirstPeriodBands.band_add_first_iff U V (V + δ) hU harea hb).2
      rw [ho, hc]
      linarith only [ht.2]
    exact ⟨hb, by simpa [add_assoc, add_comm, add_left_comm] using hbU⟩

  · have hlt : 2 * k < l := by omega
    have hprobe : ¬ 3 * (l - k) ≤ k + l := by omega
    have ho : oddSite (V + δ) = true := by
      unfold oddSite
      simp only [decide_eq_true_eq, V, δ, if_neg h, Prod.fst_add, Prod.snd_add]
      omega
    have hc : allowances U V true =
        (-l, CorrectedCellsBands.cross U V - k, 3 * k - l,
          CorrectedCellsBands.cross U V + l - k) := by
      simp [allowances, probe, U, V, CorrectedCellsBands.cross, mulI, hprobe]; ring_nf; simp
    have hlo : -l ≤ CorrectedCellsBands.cross U (V + δ) := by
      simp only [U, V, δ, if_neg h, CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add]
      nlinarith only [h1, h2, hk, hkl]
    have hhi : CorrectedCellsBands.cross U (V + δ) ≤ CorrectedCellsBands.cross U V - k := by
      simp only [U, V, δ, if_neg h, CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add]
      nlinarith only [hk, hkl]
    have ht : 3 * k - l ≤ CorrectedCellsBands.cross (V + δ) V ∧
        CorrectedCellsBands.cross (V + δ) V ≤ l - k := by
      simp only [V, δ, if_neg h, CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add]
      constructor <;> nlinarith only [hlt]
    have hb : Band U V 0 0 (V + δ) := by
      simp only [Band, ho, hc, Nat.cast_zero, zero_mul, add_zero]
      exact ⟨hlo, hhi, ht.1, by linarith only [ht.2, harea]⟩
    have hbU : Band U V 0 0 (V + δ + U) := by
      apply (LOppAltZeroFirstPeriodBands.band_add_first_iff U V (V + δ) hU harea hb).2
      rw [ho, hc]
      linarith only [ht.2]
    exact ⟨hb, by simpa [add_assoc, add_comm, add_left_comm] using hbU⟩


/-- The two shifted corner sites belong to the actual old even
register in every nonbase direct phase, including after a final two. -/
theorem direct_even_corner_overlap (v q : Word) (hv : ¬ IsBase v)
    (hp : W1Odd v = true) (hq : (regsAt v).2 = some q) :
    vQ2 v + contactStep v ∈ evenTile q ∧
      vQ1 v + vQ2 v + contactStep v ∈ evenTile q := by
  let p := (parentsAt v).odd
  let e := (parentsAt v).even
  have hproper : 0 < p.num ∧ p.num < p.den ∧ 0 < e.num ∧ e.num < e.den :=
    SiteScope.proper_of_not_base v hv
  have hdet : p.num * e.den - e.num * p.den = 1 := by
    have h := AltParentSharedSites.phase_at v
    simp [hp, Fraction.det] at h
    dsimp [p, e]
    nlinarith only [h]
  have hpar : (e.num + e.den) % 2 = 0 := (parentsAt_valid v).even_parity
  have hne := even_parent_ne_double p.num p.den e.num e.den hproper.2.2.1 hdet hpar
  have hb := shifted_even_corner_bands e.num e.den (by omega) hproper.2.2.2 hpar hne
  have heq : fracEven q = e := (JointRot.parents_of_regs v).2 q hq
  have haxis : texV1Even (fracEven q) = vQ1 v := by rw [heq]; rfl
  have htrans : texV2 (fracEven q) = vQ2 v := by rw [heq]; rfl
  have heven (z : Site) : z ∈ evenTile q ↔ Band (vQ1 v) (vQ2 v) 0 0 z := by
    rw [CorrectedCellsBands.even_band]
    change Band (texV1Even (fracEven q)) (texV2 (fracEven q)) 0 0 z ↔ _
    rw [haxis, htrans]
  simp only [heven]
  simpa [e, vQ1, vQ2, texV1Even, texV2, contactStep] using hb

/-- The shifted direct row site is supported by the actual old even
register entry, independently of the last digit. -/
theorem direct_even_row_support (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (f : Word → JSlice) (v q : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = true) (hq : (regsAt v).2 = some q) :
    vQ2 (v ++ [Digit.one]) + contactStep v ∈ (f v).tEven.dom := by
  let Y := vP2 v
  let V := vQ2 v
  let δ := contactStep v
  let F := stdPiece (f q).tEven ((2 : ℤ) • Y) ((2 : ℤ) • aP2 v)
  have hvlen : v.length < (((v ++ [Digit.one]) ++ [Digit.three]).length) := by simp
  have hqlt : q.length < v.length := regsAt_lt v q (Or.inr hq)
  have hqlen : q.length < (((v ++ [Digit.one]) ++ [Digit.three]).length) := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hb : below f v q = f q := JointRot.below_of_lt f v q hqlt
  have hdom : (f q).tEven.dom = evenTile q := CorrectedLQFam.tEven_dom D hS f q (hg q hqlen).1
  have hVδ : V + δ ∈ (f q).tEven.dom := by
    rw [hdom]
    exact (direct_even_corner_overlap v q hv hp hq).1
  have haff := direct_cycle_affines D f v hg hp
  have heF : (tEP D f v)[5]? = some F := by
    simp [tEP, tileEvenPieces, F, Y, hq, regOdo, hb, haff.2.2.2.1, haff.2.2.2.2]
  have hR : RespectsPieces (f v).tEven (tEP D f v) :=
    ((hg v hvlen).1.2.2.1.2.1 hv).2.1
  have haxes := AltParentSharedSites.axes_at v true
  have hV : vQ2 (v ++ [Digit.one]) = Y + Y + V := by
    simpa [Y, V, CorrectedPlacementFrames.exit] using haxes.2.2.2
  rw [hR.1]
  apply JointGlue.mem_pieceUnion.mpr
  refine ⟨F, List.mem_of_getElem? heF, ?_⟩
  rw [JointRot.mem_placed]
  change vQ2 (v ++ [Digit.one]) + δ - (2 : ℤ) • Y ∈ (f q).tEven.dom
  have heq : vQ2 (v ++ [Digit.one]) + δ - (2 : ℤ) • Y = V + δ := by
    rw [hV, two_smul]
    abel
  rwa [heq]

/-- The actual left trace determines the shifted even corner increment. -/
theorem direct_even_corner_trace (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (f : Word → JSlice) (v q : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = true) (hq : (regsAt v).2 = some q) :
    (f q).tEven.val (vQ2 v + contactStep v) -
        (f q).tEven.val (vQ2 v + ((1 : ℤ), (0 : ℤ))) =
      centeredQuarterTurnCorrection (vQ2 v + contactStep v) -
        centeredQuarterTurnCorrection (vQ2 v + ((1 : ℤ), (0 : ℤ))) := by
  have hqlt : q.length < v.length := regsAt_lt v q (Or.inr hq)
  have hqlen : q.length < (((v ++ [Digit.one]) ++ [Digit.three]).length) := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hdom : (f q).tEven.dom = evenTile q := CorrectedLQFam.tEven_dom D hS f q (hg q hqlen).1
  have hs := direct_even_corner_overlap v q hv hp hq
  have hVδ : vQ2 v + contactStep v ∈ (f q).tEven.dom := by rw [hdom]; exact hs.1
  have hVe : vQ2 v + ((1 : ℤ), (0 : ℤ)) ∈ (f q).tEven.dom := by
    have h := direct_old_even_corner D f v hv hg
    rw [hq] at h
    change vQ2 v + ((1 : ℤ), (0 : ℤ)) ∈ (below f v q).tEven.dom at h
    rwa [JointRot.below_of_lt f v q hqlt] at h
  have heq : texV1Even (fracEven q) = vQ1 v := by
    have he : fracEven q = (parentsAt v).even := (JointRot.parents_of_regs v).2 q hq
    rw [he]
    rfl
  have hplus : vQ2 v + contactStep v + texV1Even (fracEven q) ∈ evenTile q := by
    rw [heq]
    have h : vQ2 v + contactStep v + vQ1 v = vQ1 v + vQ2 v + contactStep v := by abel
    rw [h]
    exact hs.2
  have hedge := even_left_edge_of_overlap q (vQ2 v + contactStep v) hs.1 hplus
  have hcorner := plain_corner_left_edge v q hq
  obtain ⟨K, hK⟩ := LOppAltZeroEvenRegisterValues.even_left_trace D hS hA f q _ hg hqlen
  have h₁ := hK _ hVδ hedge
  have h₂ := hK _ hVe hcorner
  simp only [h0] at h₁ h₂
  linarith only [h₁, h₂]

/-- After a final two in the direct phase, the differences of the two
parent coordinates form a proper positive fraction. -/
theorem final_two_parent_gaps (v : Word) (hp : W1Odd v = true)
    (hlast : v.getLast? = some Digit.two) :
    1 ≤ (parentsAt v).odd.num - (parentsAt v).even.num ∧
      (parentsAt v).odd.num - (parentsAt v).even.num + 1 ≤
        (parentsAt v).odd.den - (parentsAt v).even.den := by
  let p := (parentsAt v).odd
  let q := (parentsAt v).even
  have hbase := SiteScope.parents_bounds v.dropLast
  have hvform := JointRot.eq_dropLast_append hlast
  have hgap : 0 ≤ p.num - q.num ∧ 1 ≤ p.den - q.den - (p.num - q.num) := by
    dsimp [p, q]
    rw [hvform]
    simp only [parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine]
    constructor <;> omega
  have hq := SiteScope.parents_bounds v
  change 1 ≤ p.den - p.num ∧ 0 ≤ p.num ∧
    1 ≤ q.num ∧ 0 ≤ q.den - q.num at hq
  have hdet : p.num * q.den - q.num * p.den = 1 := by
    have h := AltParentSharedSites.phase_at v
    simp [hp, Fraction.det] at h
    dsimp [p, q]
    nlinarith only [h]
  have hpos : 1 ≤ p.num - q.num := by
    by_contra h
    have heq : p.num - q.num = 0 := by omega
    have hzero : (p.num - q.num) * q.den = 0 := by rw [heq]; ring
    have hmul : 0 ≤ q.num * (p.den - q.den) := mul_nonneg (by omega) (by omega)
    nlinarith only [hdet, hzero, hmul]
  change 1 ≤ p.num - q.num ∧ p.num - q.num + 1 ≤ p.den - q.den
  exact ⟨hpos, by omega⟩

/-- The old odd and even parents lie on the same strict side of one
half in the final-two direct phase. -/
theorem final_two_half_side (v : Word) (hv : ¬ IsBase v)
    (hp : W1Odd v = true) (hlast : v.getLast? = some Digit.two) :
    (2 * (parentsAt v).even.num > (parentsAt v).even.den →
      2 * (parentsAt v).odd.num > (parentsAt v).odd.den) ∧
    (¬ 2 * (parentsAt v).even.num > (parentsAt v).even.den →
      2 * (parentsAt v).odd.num < (parentsAt v).odd.den) := by
  let p := (parentsAt v).odd
  let q := (parentsAt v).even
  have hproper := SiteScope.proper_of_not_base v hv
  change 0 < p.num ∧ p.num < p.den ∧ 0 < q.num ∧ q.num < q.den at hproper
  have hgap := final_two_parent_gaps v hp hlast
  change 1 ≤ p.num - q.num ∧ p.num - q.num + 1 ≤ p.den - q.den at hgap
  have hdet : p.num * q.den - q.num * p.den = 1 := by
    have h := AltParentSharedSites.phase_at v
    simp [hp, Fraction.det] at h
    dsimp [p, q]
    nlinarith only [h]
  have hpar : (q.num + q.den) % 2 = 0 := (parentsAt_valid v).even_parity
  have hne := even_parent_ne_double p.num p.den q.num q.den hproper.2.2.1 hdet hpar
  change (2 * q.num > q.den → 2 * p.num > p.den) ∧
    (¬ 2 * q.num > q.den → 2 * p.num < p.den)
  constructor
  · intro hside
    by_contra hn
    have h1 : 0 ≤ (p.den - 2 * p.num) * q.den := mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ p.den * (2 * q.num - q.den) := mul_nonneg (by omega) (by omega)
    nlinarith only [hdet, h1, h2]
  · intro hside
    have hstrict : 2 * q.num < q.den := by omega
    by_contra hn
    have h1 : 0 ≤ (2 * p.num - p.den) * q.den := mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ p.den * (q.den - 2 * q.num - 1) := mul_nonneg (by omega) (by omega)
    have hd : 3 ≤ p.den := by omega
    nlinarith only [hdet, h1, h2, hd]

/-- The shifted corrected sites meet the exact right-overlap transverse
margin on either side of one half. -/
theorem final_two_transverse_margins (v : Word) (hv : ¬ IsBase v)
    (hp : W1Odd v = true) (hlast : v.getLast? = some Digit.two) :
    let Y := vP2 v
    let V := vQ2 v
    let δ := contactStep v
    let n := (parentsAt v).odd.num
    let d := (parentsAt v).odd.den
    (if 2 * (parentsAt v).even.num > (parentsAt v).even.den then
      0 ≤ CorrectedCellsBands.cross (Y - V + δ) Y ∧
        CorrectedCellsBands.cross (Y - V + δ) Y ≤ 2 * n
    else 3 * n - d ≤ CorrectedCellsBands.cross (Y - V + δ) Y ∧
        CorrectedCellsBands.cross (Y - V + δ) Y ≤ d - n) := by
  let p := (parentsAt v).odd
  let q := (parentsAt v).even
  have hproper := SiteScope.proper_of_not_base v hv
  change 0 < p.num ∧ p.num < p.den ∧ 0 < q.num ∧ q.num < q.den at hproper
  have hside := final_two_half_side v hv hp hlast
  change (2 * q.num > q.den → 2 * p.num > p.den) ∧
    (¬ 2 * q.num > q.den → 2 * p.num < p.den) at hside
  have hdet : p.num * q.den - q.num * p.den = 1 := by
    have h := AltParentSharedSites.phase_at v
    simp [hp, Fraction.det] at h
    dsimp [p, q]
    nlinarith only [h]
  by_cases h : 2 * q.num > q.den
  · have hs := hside.1 h
    simp only [contactStep, vP2, vQ2, texV2, q, if_pos h,
      CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    constructor <;> nlinarith only [hdet, hproper.1, hproper.2.1, hs]
  · have hs := hside.2 h
    simp only [contactStep, vP2, vQ2, texV2, q, if_neg h,
      CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    constructor <;> nlinarith only [hdet, hproper.1, hproper.2.1, hs]

/-- The unshifted and shifted corrected sites have ample horizontal
margin inside the odd-parent band. -/
theorem final_two_horizontal_margins (n d k l : ℤ)
    (hn : 1 ≤ n) (hnd : n < d) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hnk : 1 ≤ n - k) (hgap : n - k + 1 ≤ d - l) :
    let X : Site := (2 * d, 2 * n)
    let Y : Site := (n - d, n + d)
    let V : Site := (k - l, k + l)
    let δ : Site := if 2 * k > l then (1, -3) else (1, -2)
    let area := CorrectedCellsBands.cross X Y
    0 ≤ CorrectedCellsBands.cross X (Y - V) ∧
      0 ≤ CorrectedCellsBands.cross X (Y - V + δ) ∧
      CorrectedCellsBands.cross X (Y - V) ≤ area - 4 * n ∧
      CorrectedCellsBands.cross X (Y - V) ≤ area - 2 * (d - n) ∧
      CorrectedCellsBands.cross X (Y - V + δ) ≤ area - 2 * n := by
  let X : Site := (2 * d, 2 * n)
  let Y : Site := (n - d, n + d)
  let V : Site := (k - l, k + l)
  let δ : Site := if 2 * k > l then (1, -3) else (1, -2)
  have h1 : 0 ≤ (d + n) * (d - l - 2) := mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (d - n) * (n - k - 1) := mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ (d - n) * (k - 1) := mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ (d + n) * (l - 1) := mul_nonneg (by omega) (by omega)
  have hbase : 6 * d + 2 * n ≤ CorrectedCellsBands.cross X (Y - V) := by
    simp only [X, Y, V, CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub]
    nlinarith only [h1, h2]
  have harea : 4 * d ≤ CorrectedCellsBands.cross X Y - CorrectedCellsBands.cross X (Y - V) := by
    simp only [X, Y, V, CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub]
    nlinarith only [h3, h4]
  by_cases h : 2 * k > l
  · simp only [if_pos h, X, Y, V, CorrectedCellsBands.cross,
      Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hbase harea ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith only [hbase, harea, hn, hnd]
  · simp only [if_neg h, X, Y, V, CorrectedCellsBands.cross,
      Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hbase harea ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith only [hbase, harea, hn, hnd]

/-- The horizontal margins hold for the actual odd-register coordinates
after a final two. -/
theorem final_two_actual_horizontal_margins (v : Word) (hv : ¬ IsBase v)
    (hp : W1Odd v = true) (hlast : v.getLast? = some Digit.two) :
    let X := vP1 v
    let Y := vP2 v
    let V := vQ2 v
    let δ := contactStep v
    let n := (parentsAt v).odd.num
    let d := (parentsAt v).odd.den
    let area := CorrectedCellsBands.cross X Y
    0 ≤ CorrectedCellsBands.cross X (Y - V) ∧
      0 ≤ CorrectedCellsBands.cross X (Y - V + δ) ∧
      CorrectedCellsBands.cross X (Y - V) ≤ area - 4 * n ∧
      CorrectedCellsBands.cross X (Y - V) ≤ area - 2 * (d - n) ∧
      CorrectedCellsBands.cross X (Y - V + δ) ≤ area - 2 * n := by
  let p := (parentsAt v).odd
  let q := (parentsAt v).even
  have hproper := SiteScope.proper_of_not_base v hv
  change 0 < p.num ∧ p.num < p.den ∧ 0 < q.num ∧ q.num < q.den at hproper
  have hgap := final_two_parent_gaps v hp hlast
  change 1 ≤ p.num - q.num ∧ p.num - q.num + 1 ≤ p.den - q.den at hgap
  have h := final_two_horizontal_margins p.num p.den q.num q.den
    (by omega) hproper.2.1 (by omega) (by omega) hgap.1 hgap.2
  simpa [p, q, vP1, vP2, vQ2, texV1Odd, texV2, contactStep] using h

/-- The even-site allowances for a standard odd tile, with the two
possible horizontal probes displayed. -/
theorem odd_even_site_allowances (n d : ℤ) :
    let X : Site := (2 * d, 2 * n)
    let Y : Site := (n - d, n + d)
    let area := CorrectedCellsBands.cross X Y
    allowances X Y false = if 3 * n ≤ d then
      (-2 * (d - n), area - 4 * n, 0, area + 2 * n)
    else (-4 * n, area - 2 * (d - n), 0, area + 2 * n) := by
  by_cases h : 3 * n ≤ d
  · have hp : 3 * (2 * n) ≤ 2 * d := by omega
    simp [allowances, probe, CorrectedCellsBands.cross, mulI, h, hp]; ring_nf
    all_goals simp
  · have hp : ¬ 3 * (2 * n) ≤ 2 * d := by omega
    simp [allowances, probe, CorrectedCellsBands.cross, mulI, h, hp]; ring_nf
    all_goals simp

/-- In the lower-half case the odd-site allowances use the outer
transverse probe. -/
theorem odd_odd_site_allowances (n d : ℤ) (hnd : 2 * n < d) :
    let X : Site := (2 * d, 2 * n)
    let Y : Site := (n - d, n + d)
    let area := CorrectedCellsBands.cross X Y
    allowances X Y true = (-2 * d, area - 2 * n, 3 * n - d, area + d - n) := by
  have hp : ¬ 3 * (d - n) ≤ n + d := by omega
  have hp' : ¬ 3 * (d - n) ≤ d + n := by omega
  simp [allowances, probe, CorrectedCellsBands.cross, mulI, hp]; ring_nf
  all_goals simp

/-- The two corrected right-side sites and their first-period translates
satisfy the odd-parent determinant tests. -/
theorem final_two_odd_bands (v : Word) (hv : ¬ IsBase v)
    (hp : W1Odd v = true) (hlast : v.getLast? = some Digit.two) :
    let X := vP1 v
    let Y := vP2 v
    let V := vQ2 v
    let δ := contactStep v
    Band X Y 0 0 (Y - V) ∧ Band X Y 0 0 (Y - V + X) ∧
      Band X Y 0 0 (Y - V + δ) ∧ Band X Y 0 0 (Y - V + δ + X) := by
  let X := vP1 v
  let Y := vP2 v
  let V := vQ2 v
  let δ := contactStep v
  let Z := Y - V
  let p := (parentsAt v).odd
  let q := (parentsAt v).even
  let area := CorrectedCellsBands.cross X Y
  have hproper := SiteScope.proper_of_not_base v hv
  change 0 < p.num ∧ p.num < p.den ∧ 0 < q.num ∧ q.num < q.den at hproper
  have hside := final_two_half_side v hv hp hlast
  change (2 * q.num > q.den → 2 * p.num > p.den) ∧
    (¬ 2 * q.num > q.den → 2 * p.num < p.den) at hside
  have hhor := final_two_actual_horizontal_margins v hv hp hlast
  change 0 ≤ CorrectedCellsBands.cross X Z ∧
    0 ≤ CorrectedCellsBands.cross X (Z + δ) ∧
    CorrectedCellsBands.cross X Z ≤ area - 4 * p.num ∧
    CorrectedCellsBands.cross X Z ≤ area - 2 * (p.den - p.num) ∧
    CorrectedCellsBands.cross X (Z + δ) ≤ area - 2 * p.num at hhor
  have htrans := final_two_transverse_margins v hv hp hlast
  change (if 2 * q.num > q.den then
    0 ≤ CorrectedCellsBands.cross (Z + δ) Y ∧
      CorrectedCellsBands.cross (Z + δ) Y ≤ 2 * p.num
  else 3 * p.num - p.den ≤ CorrectedCellsBands.cross (Z + δ) Y ∧
      CorrectedCellsBands.cross (Z + δ) Y ≤ p.den - p.num) at htrans
  have hdet : p.num * q.den - q.num * p.den = 1 := by
    have h := AltParentSharedSites.phase_at v
    simp [hp, Fraction.det] at h
    dsimp [p, q]
    nlinarith only [h]
  have hcross : CorrectedCellsBands.cross Z Y = 2 := by
    simp only [Z, Y, V, vP2, vQ2, texV2, CorrectedCellsBands.cross,
      Prod.fst_sub, Prod.snd_sub]
    nlinarith only [hdet]
  have hX : EvenSite X := (LOppAltZeroAffine.period_vectors_even v).1
  have harea : 0 ≤ area := by linarith only [hhor.1, hhor.2.2.1, hproper.1]
  have hoZ : oddSite Z = false := by
    unfold oddSite
    simp only [decide_eq_false_iff_not, Z, Y, V, vP2, vQ2, texV2,
      Prod.fst_sub, Prod.snd_sub]
    omega
  have hcEven : allowances X Y false = if 3 * p.num ≤ p.den then
      (-2 * (p.den - p.num), area - 4 * p.num, 0, area + 2 * p.num)
    else (-4 * p.num, area - 2 * (p.den - p.num), 0, area + 2 * p.num) := by
    simpa [X, Y, area, p, vP1, vP2, texV1Odd, texV2] using
      odd_even_site_allowances p.num p.den
  have hZ : Band X Y 0 0 Z := by
    by_cases h3 : 3 * p.num ≤ p.den
    · have hc := hcEven
      simp only [if_pos h3] at hc
      simp only [Band, hoZ, hc, Nat.cast_zero, zero_mul, add_zero]
      refine ⟨?_, hhor.2.2.1, ?_, ?_⟩
      · linarith only [hhor.1, hproper.2.1]
      · rw [hcross]
        norm_num
      · rw [hcross]
        linarith only [harea, hproper.1]
    · have hc := hcEven
      simp only [if_neg h3] at hc
      simp only [Band, hoZ, hc, Nat.cast_zero, zero_mul, add_zero]
      refine ⟨?_, hhor.2.2.2.1, ?_, ?_⟩
      · linarith only [hhor.1, hproper.1]
      · rw [hcross]
        norm_num
      · rw [hcross]
        linarith only [harea, hproper.1]
  have hZU : Band X Y 0 0 (Z + X) := by
    apply (LOppAltZeroFirstPeriodBands.band_add_first_iff X Y Z hX harea hZ).2
    rw [hoZ, hcEven]
    split_ifs <;>
      rw [hcross] <;> linarith only [hproper.1]
  by_cases hphase : 2 * q.num > q.den
  · have hs := hside.1 hphase
    have hphase' : 2 * (parentsAt v).even.num > (parentsAt v).even.den := hphase
    have h3 : ¬ 3 * p.num ≤ p.den := by omega
    have ho : oddSite (Z + δ) = false := by
      unfold oddSite
      simp only [decide_eq_false_iff_not, Z, Y, V, δ, contactStep, vP2, vQ2, texV2,
        if_pos hphase', Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
      omega
    have hc := hcEven
    simp only [if_neg h3] at hc
    simp only [if_pos hphase] at htrans
    have hZd : Band X Y 0 0 (Z + δ) := by
      simp only [Band, ho, hc, Nat.cast_zero, zero_mul, add_zero]
      refine ⟨?_, ?_, htrans.1, ?_⟩
      · linarith only [hhor.2.1, hproper.1]
      · linarith only [hhor.2.2.2.2, hs]
      · linarith only [htrans.2, harea]
    have hZdU : Band X Y 0 0 (Z + δ + X) := by
      apply (LOppAltZeroFirstPeriodBands.band_add_first_iff X Y (Z + δ) hX harea hZd).2
      rw [ho, hc]
      linarith only [htrans.2]
    exact ⟨hZ, hZU, hZd, hZdU⟩

  · have hs := hside.2 hphase
    have hphase' : ¬ 2 * (parentsAt v).even.num > (parentsAt v).even.den := hphase
    have ho : oddSite (Z + δ) = true := by
      unfold oddSite
      simp only [decide_eq_true_eq, Z, Y, V, δ, contactStep, vP2, vQ2, texV2,
        if_neg hphase', Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
      omega
    have hc : allowances X Y true =
        (-2 * p.den, area - 2 * p.num, 3 * p.num - p.den, area + p.den - p.num) := by
      simpa [X, Y, area, p, vP1, vP2, texV1Odd, texV2] using
        odd_odd_site_allowances p.num p.den hs
    simp only [if_neg hphase] at htrans
    have hZd : Band X Y 0 0 (Z + δ) := by
      simp only [Band, ho, hc, Nat.cast_zero, zero_mul, add_zero]
      refine ⟨?_, hhor.2.2.2.2, htrans.1, ?_⟩
      · linarith only [hhor.2.1, hproper.1, hproper.2.1]
      · linarith only [htrans.2, harea]
    have hZdU : Band X Y 0 0 (Z + δ + X) := by
      apply (LOppAltZeroFirstPeriodBands.band_add_first_iff X Y (Z + δ) hX harea hZd).2
      rw [ho, hc]
      linarith only [htrans.2]
    exact ⟨hZ, hZU, hZd, hZdU⟩


/-- The actual preceding odd tile contains both corrected L-side points
and their translates by the negative first period. -/
theorem final_two_odd_support (v : Word) (hv : ¬ IsBase v)
    (hp : W1Odd v = true) (hlast : v.getLast? = some Digit.two) :
    vP1 v + vP2 v - vQ2 v ∈ oddTile v.dropLast ∧
      vP2 v - vQ2 v ∈ oddTile v.dropLast ∧
      vP1 v + vP2 v - vQ2 v + contactStep v ∈ oddTile v.dropLast ∧
      vP2 v - vQ2 v + contactStep v ∈ oddTile v.dropLast := by
  let p := v.dropLast
  let X := vP1 v
  let Y := vP2 v
  let V := vQ2 v
  let δ := contactStep v
  have hreg : (regsAt v).1 = some p := by
    have hvform := JointRot.eq_dropLast_append hlast
    rw [hvform]
    exact ConnectedAltL.regs_pre_fst p Digit.two (by decide)
  have hparent : fracOdd p = (parentsAt v).odd := (JointRot.parents_of_regs v).1 p hreg
  have haxis : texV1Odd (fracOdd p) = X := by rw [hparent]; rfl
  have htrans : texV2 (fracOdd p) = Y := by rw [hparent]; rfl
  have hb := final_two_odd_bands v hv hp hlast
  have he₀ : X + Y - V = Y - V + X := by abel
  have he₁ : X + Y - V + δ = Y - V + δ + X := by abel
  constructor
  · apply (CorrectedCellsBands.odd_band p _).2
    change Band (texV1Odd (fracOdd p)) (texV2 (fracOdd p)) 0 0 (X + Y - V)
    rw [haxis, htrans, he₀]
    exact hb.2.1
  constructor
  · apply (CorrectedCellsBands.odd_band p _).2
    change Band (texV1Odd (fracOdd p)) (texV2 (fracOdd p)) 0 0 (Y - V)
    rw [haxis, htrans]
    exact hb.1
  constructor
  · apply (CorrectedCellsBands.odd_band p _).2
    change Band (texV1Odd (fracOdd p)) (texV2 (fracOdd p)) 0 0 (X + Y - V + δ)
    rw [haxis, htrans, he₁]
    exact hb.2.2.2
  · apply (CorrectedCellsBands.odd_band p _).2
    change Band (texV1Odd (fracOdd p)) (texV2 (fracOdd p)) 0 0 (Y - V + δ)
    rw [haxis, htrans]
    exact hb.2.2.1

/-- Both corrected anchor readings are supported and have the harmonic
increment of the preceding odd transverse vector. -/
theorem final_two_actual_increment (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = true) (hlast : v.getLast? = some Digit.two) :
    let u := v ++ [Digit.one]
    let r := vP2 v + vQ1 u
    let δ := contactStep v
    (aOP D f v)[2]? = some
        (stdPiece ((f v.dropLast).lOdd true true) (vQ1 v + vQ2 v) (aQ2 v)) ∧
      r ∈ (f v).aOdd.dom ∧ r + δ ∈ (f v).aOdd.dom ∧
      (f v).aOdd.val r - (f v).aOdd.val (r + δ) =
        centeredQuarterTurnCorrection (vP2 v) -
          centeredQuarterTurnCorrection (vP2 v + δ) := by
  have hs := final_two_odd_support v hv hp hlast
  exact final_two_corrected_increment D hS hA hlS f v hv hg hp hlast
    hs.1 hs.2.1 hs.2.2.1 hs.2.2.2

/-- After a final two, the corrected head and the row use the same
comparison constant on the actual entry-two overlap. -/
theorem final_two_direct_comparison (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = true) (hlast : v.getLast? = some Digit.two) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true
    let L := outer f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    let R := physicalEntryTwo f v
    (tEP D f u)[2]? = some (localEntryTwo f v) ∧
      (tEP D f u)[4]? = some (LOppAltZeroRegister.rowOne f u v) ∧
      (aEP D f w)[0]? = some L ∧ (aEP D f w)[2]? = some P ∧
      ∃ C : ℤ,
        (∀ x ∈ Q.placed,
          (x ∈ (LOppAltZeroStemHeadFrame.physicalStem f v).placed ∨
            x ∈ (H 0).placed ∨ x ∈ (H 1).placed) → pieceVal L x - pieceVal P x = C) ∧
        ∀ x ∈ (H 1).placed, x ∈ R.placed → pieceVal L x - pieceVal P x = C := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let H := head D f u true true
  let L := outer f u true true
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let Q := LOppAltZeroStemHeadFrame.physicalRow f v
  let R := physicalEntryTwo f v
  let contact := localContact f v + P.off
  let δ := contactStep v
  let z := R.off + δ
  let Y := vP2 v
  let V := vQ2 v
  let P₀ := aP2 v
  let T := aP2 u
  let r := Y + vQ1 u
  obtain ⟨_, ⟨q, hq⟩⟩ := JointRot.regs_some v hv
  let F := stdPiece (f q).tEven ((2 : ℤ) • Y) ((2 : ℤ) • P₀)
  have hvlen : v.length < w.length := by simp [u, w]
  have hqlt : q.length < v.length := regsAt_lt v q (Or.inr hq)
  have hqlen : q.length < w.length := by simp [u, w]; omega
  have hbelow : below f v q = f q := JointRot.below_of_lt f v q hqlt
  have hdom : (f q).tEven.dom = evenTile q := CorrectedLQFam.tEven_dom D hS f q (hg q hqlen).1
  have hcoords := direct_cycle_coordinates D f v hp δ
  have haff := direct_cycle_affines D f v hg hp
  have hhead : R.off - (H 1).off = r := by
    have hframe := LOppAltZeroEntryTwoUnshifted.unshifted_frame v
    simp only [hp, if_true] at hframe
    exact (head_entry_two_offset D f v).trans hframe
  have hheadz : z - (H 1).off = r + δ := by dsimp [z]; rw [← hhead]; abel
  have hrow : z - Q.off = vQ2 u + δ := hcoords.2.2.2.1
  have hFz : z - Q.off - (2 : ℤ) • Y = V + δ := hcoords.2.2.2.2.1
  have hFc : contact - Q.off - (2 : ℤ) • Y = V + ((1 : ℤ), (0 : ℤ)) :=
    hcoords.2.2.2.2.2
  obtain ⟨he2, he4, heL, heP, hcR, hcQ, _, _, _, _, C, K, bQ, bH, _,
    hK, hQ, hH, hC, _, hreduce⟩ :=
      direct_contact_scalar D hS hA hB hAnc hlS f v hv hg hp
  change (∀ x ∈ (H 1).placed, x ∈ R.placed → pieceVal L x - pieceVal P x = C) ↔
    pieceVal (H 1) R.off - pieceVal Q contact = C + bQ - bH - R.aff.1 at hreduce
  have hinc := final_two_actual_increment D hS hA hlS f v hv hg hp hlast
  have hincVal : (f v).aOdd.val r - (f v).aOdd.val (r + δ) =
      centeredQuarterTurnCorrection Y - centeredQuarterTurnCorrection (Y + δ) := hinc.2.2.2
  have hHodo : (H 1).odo = (f v).aOdd :=
    LOppAltZeroHeadTrace.head_odo D f v Digit.one (by decide) 1
  have hzH : z ∈ (H 1).placed := by
    rw [JointRot.mem_placed, hHodo, hheadz]
    exact hinc.2.2.1
  have hzQ : z ∈ Q.placed := by
    rw [JointRot.mem_placed]
    change z - Q.off ∈ (f v).tEven.dom
    rw [hrow]
    exact direct_even_row_support D hS f v q hv hg hp hq
  have hVδ : V + δ ∈ (f q).tEven.dom := by
    rw [hdom]
    exact (direct_even_corner_overlap v q hv hp hq).1
  have hVe : V + ((1 : ℤ), (0 : ℤ)) ∈ (f q).tEven.dom := by
    have h := direct_old_even_corner D f v hv hg
    rw [hq] at h
    change V + ((1 : ℤ), (0 : ℤ)) ∈ (below f v q).tEven.dom at h
    rwa [hbelow] at h
  have heF : (tEP D f v)[5]? = some F := by
    simp [tEP, tileEvenPieces, F, Y, P₀, hq, regOdo, hbelow, haff.2.2.2.1, haff.2.2.2.2]
  have hRF : RespectsPieces (f v).tEven (tEP D f v) :=
    ((hg v hvlen).1.2.2.1.2.1 hv).2.1
  obtain ⟨bF, hF⟩ := hRF.2 F (List.mem_of_getElem? heF)
  have hFmemZ : z - Q.off ∈ F.placed := by
    rw [JointRot.mem_placed]
    change z - Q.off - (2 : ℤ) • Y ∈ (f q).tEven.dom
    rwa [hFz]
  have hFmemC : contact - Q.off ∈ F.placed := by
    rw [JointRot.mem_placed]
    change contact - Q.off - (2 : ℤ) • Y ∈ (f q).tEven.dom
    rwa [hFc]
  have hFzval := hF (z - Q.off) hFmemZ (by simp [F, stdPiece])
  have hFcval := hF (contact - Q.off) hFmemC (by simp [F, stdPiece])
  change (f v).tEven.val (z - Q.off) =
    (f q).tEven.val (z - Q.off - (2 : ℤ) • Y) +
      dotS ((2 : ℤ) • P₀) (z - Q.off) + bF at hFzval
  change (f v).tEven.val (contact - Q.off) =
    (f q).tEven.val (contact - Q.off - (2 : ℤ) • Y) +
      dotS ((2 : ℤ) • P₀) (contact - Q.off) + bF at hFcval
  rw [hFz] at hFzval
  rw [hFc] at hFcval
  have hHdiff : pieceVal (H 1) R.off - pieceVal (H 1) z =
      centeredQuarterTurnCorrection Y - centeredQuarterTurnCorrection (Y + δ) +
        dotS (H 1).aff (R.off - z) := by
    change (H 1).odo.val (R.off - (H 1).off) + dotS (H 1).aff R.off -
      ((H 1).odo.val (z - (H 1).off) + dotS (H 1).aff z) = _
    rw [hHodo, hhead, hheadz]
    simp only [dotS, Prod.fst_sub, Prod.snd_sub, mul_sub]
    linarith only [hincVal]
  have hQdiff : pieceVal Q z - pieceVal Q contact =
      centeredQuarterTurnCorrection (V + δ) -
        centeredQuarterTurnCorrection (V + ((1 : ℤ), (0 : ℤ))) +
        dotS ((2 : ℤ) • P₀) (z - contact) + dotS Q.aff (z - contact) := by
    have htrace := direct_even_corner_trace D hS hA f v q hv hg hp hq
    change (f q).tEven.val (V + δ) -
        (f q).tEven.val (V + ((1 : ℤ), (0 : ℤ))) =
      centeredQuarterTurnCorrection (V + δ) -
        centeredQuarterTurnCorrection (V + ((1 : ℤ), (0 : ℤ))) at htrace
    change (f v).tEven.val (z - Q.off) + dotS Q.aff z -
      ((f v).tEven.val (contact - Q.off) + dotS Q.aff contact) = _
    simp only [dotS, Prod.fst_sub, Prod.snd_sub, mul_sub] at hFzval hFcval ⊢
    linarith only [hFzval, hFcval, htrace]
  have hHaff : (H 1).aff = (2 : ℤ) • T := haff.1
  have hQaff : Q.aff = T := haff.2.1
  have hRaff : R.aff = (2 : ℤ) • T + P₀ := haff.2.2.1
  have hcontact : contact = R.off + ((1 : ℤ), (0 : ℤ)) := hcoords.1
  have hcycle : pieceVal (H 1) R.off - pieceVal (H 1) z - pieceVal Q contact + pieceVal Q z + R.aff.1 = 0 := by
    have hcorr := contact_correction v
    change -h0 Y + h0 (Y + δ) - h0 (V + δ) + h0 (V + ((1 : ℤ), (0 : ℤ))) +
      dotS (-T + (2 : ℤ) • P₀) δ + (T - P₀).1 = 0 at hcorr
    calc
      _ = (pieceVal (H 1) R.off - pieceVal (H 1) z) +
          (pieceVal Q z - pieceVal Q contact) + R.aff.1 := by ring
      _ = 0 := by
        rw [hHdiff, hQdiff, hHaff, hQaff, hRaff, hcontact]
        dsimp only [z]
        simp only [two_smul, h0, dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.fst_neg, Prod.snd_neg] at hcorr ⊢
        linear_combination hcorr
  have hrowC := hC z hzQ (Or.inr (Or.inr hzH))
  have hLz := hH z hzH
  have hPz := hQ z hzQ
  change pieceVal L z - pieceVal P z = C at hrowC
  change pieceVal L z = pieceVal (H 1) z + bH at hLz
  change pieceVal P z = pieceVal Q z + bQ at hPz
  refine ⟨he2, he4, heL, heP, C, hC, ?_⟩
  apply hreduce.2
  linarith only [hrowC, hLz, hPz, hcycle]

/-- In the direct phase the actual entry-two overlap has the same
comparison constant as the row, for every nonbase preceding word. -/
theorem direct_entry_two_comparison (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = true) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true
    let L := outer f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    let R := physicalEntryTwo f v
    (tEP D f u)[2]? = some (localEntryTwo f v) ∧
      (tEP D f u)[4]? = some (LOppAltZeroRegister.rowOne f u v) ∧
      (aEP D f w)[0]? = some L ∧ (aEP D f w)[2]? = some P ∧
      ∃ C : ℤ,
        (∀ x ∈ Q.placed,
          (x ∈ (LOppAltZeroStemHeadFrame.physicalStem f v).placed ∨
            x ∈ (H 0).placed ∨ x ∈ (H 1).placed) → pieceVal L x - pieceVal P x = C) ∧
        ∀ x ∈ (H 1).placed, x ∈ R.placed → pieceVal L x - pieceVal P x = C := by
  cases hlast : v.getLast? with
  | none => exact absurd (Or.inl (List.getLast?_eq_none_iff.1 hlast)) hv
  | some d =>
    cases d with
    | one => exact plain_direct_comparison D hS hA hB hAnc hlS f v hv hg hp (Or.inl hlast)
    | two => exact final_two_direct_comparison D hS hA hB hAnc hlS f v hv hg hp hlast
    | three => exact plain_direct_comparison D hS hA hB hAnc hlS f v hv hg hp (Or.inr hlast)

end FLatticePaper.Tiles.LOppAltZeroEntryTwoCorrected
