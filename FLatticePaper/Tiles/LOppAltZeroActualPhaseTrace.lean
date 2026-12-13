import FLatticePaper.Tiles.LOppAltZeroOddBandProjection
import FLatticePaper.Tiles.LOppAltZeroEntryFourBottom

/-! # Actual value traces on the exit-one row overlap

The two phase-dependent head supports and donor edges determine the value
formula at every actual overlap site in the common quarter-turn chart. -/

namespace FLatticePaper.Tiles.LOppAltZeroActualPhaseTrace

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly LCorrecProps SiteStrings CorrectedHeadColumn CorrectedHeadHeights
open LOppAltZeroStemHeadFrame LOppAltZeroHeadTrace LOppAltZeroRegister

/-- The nonconstant part of the direct head and top-donor comparison. -/
def directHeight (D : JointData) (f : Word → JSlice) (v : Word) (x : Site) : ℤ :=
  let u := v ++ [Digit.one]
  let H := head D f u true true 1
  let Q := physicalRow f v
  let yH := x + headChartOffset D f v Digit.one 1
  let yQ := x + rowOneChartOffset u v
  let z := mulI x + oppositeOrigin u
  let α : Site := ((fracOdd (swapW v)).num, -(fracOdd (swapW v)).den)
  h0 yH - h0 yQ - dotS (altCf v true).2 yH - dotS α yQ +
    dotS H.aff z - dotS Q.aff z

/-- Twice the nonconstant part of the reflected head and bottom-donor
comparison, including its half-turn correction. -/
def reflectedHeight (D : JointData) (f : Word → JSlice) (v : Word) (x : Site) : ℤ :=
  let u := v ++ [Digit.one]
  let H := head D f u true true 1
  let Q := physicalRow f v
  let yH := x + headChartOffset D f v Digit.one 1
  let yQ := x + rowOneChartOffset u v
  let t := altD (swapW v) false - yH
  let z := mulI x + oppositeOrigin u
  2 * (h0 yH - h0 yQ - dotS (altCf v true).2 yH + dotS H.aff z - dotS Q.aff z) +
    dotS (altE (swapW v)) (altD (swapW v) false) - 2 * dotS (altE (swapW v)) t

/-- Both phase-dependent trace formulas hold on the actual added-head and
row-one intersection, retaining the two registered entries. -/
theorem actual_phase_traces (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hB : PaperAltBdry D) (hAnc : PaperAltAnc D) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true 1
    let L := outer f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := physicalRow f v
    (tEP D f u)[4]? = some (rowOne f u v) ∧
      (aEP D f w)[0]? = some L ∧ (aEP D f w)[2]? = some P ∧
      ∃ CD CR : ℤ,
        (∀ x : Site, W1Odd v = true →
          let z := mulI x + oppositeOrigin u
          z ∈ H.placed → z ∈ Q.placed →
            pieceVal L z - pieceVal P z = directHeight D f v x + CD) ∧
        (∀ x : Site, W1Odd v = false →
          let z := mulI x + oppositeOrigin u
          z ∈ H.placed → z ∈ Q.placed →
            2 * (pieceVal L z - pieceVal P z) = reflectedHeight D f v x + 2 * CR) := by
  let u := v ++ [Digit.one]
  obtain ⟨heL, heP, CD, hD⟩ :=
    LOppAltZeroAddedHeadTrace.added_head_registered_trace D hS hA hB hAnc f v hv hg
  obtain ⟨_, _, CR, hR⟩ :=
    LOppAltZeroEntryFourBottom.added_head_reflected_bottom_trace D hS hA hB hAnc f v hv hg
  have hs := LOppAltZeroOddBandProjection.actual_head_support_by_phase D hS hB f v hv hg 0
  refine ⟨hs.1, heL, heP, CD, CR, ?_, ?_⟩
  · intro x hp
    dsimp only
    intro hH hQ
    have hu : W1Odd u = false := by
      simpa only [hp, Bool.not_true] using ConnectedAltL.W1Odd_snoc_one v
    have hsupport := (LOppAltZeroOddBandProjection.actual_head_support_by_phase D hS hB f v hv hg x).2.2 hH hQ
    simp only [hp, if_true] at hsupport
    have he := (LOppAltZeroDirectDonor.direct_donor_edge D hS hB f v hv hg hu x).2.2 hH hQ
    have ht := hD x hsupport.1 hsupport.2 he.1 he.2
    simpa only [directHeight, add_assoc] using ht.2.2
  · intro x hp
    dsimp only
    intro hH hQ
    have hu : W1Odd u = true := by
      simpa only [hp, Bool.not_false] using ConnectedAltL.W1Odd_snoc_one v
    have hsupport := (LOppAltZeroOddBandProjection.actual_head_support_by_phase D hS hB f v hv hg x).2.2 hH hQ
    simp only [hp, Bool.false_eq_true, if_false] at hsupport
    have he := (LOppAltZeroShiftedDonor.reflected_donor_edge D hS hB f v hv hg hu x).2.2 hH hQ
    have ht := hR x hsupport.1 hsupport.2 he.1 he.2
    dsimp only [reflectedHeight]
    linarith only [ht.2.2]


/-- The actual phase traces are tied to the same head contact and the
same registered comparison constant as the first head. -/
theorem normalized_actual_phase_traces (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hB : PaperAltBdry D) (hAnc : PaperAltAnc D) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true
    let L := outer f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := physicalRow f v
    (tEP D f u)[4]? = some (rowOne f u v) ∧
      (aEP D f w)[0]? = some L ∧ (aEP D f w)[2]? = some P ∧
      ∃ contact : Site, ∃ C K CD CR : ℤ,
        contact ∈ (H 0).placed ∧ contact ∈ (H 1).placed ∧
        (∀ z ∈ Q.placed, (z ∈ (physicalStem f v).placed ∨ z ∈ (H 0).placed) →
          pieceVal L z - pieceVal P z = C) ∧
        (∀ z ∈ (H 0).placed, z ∈ Q.placed →
          pieceVal (H 0) z - pieceVal Q z -
            (pieceVal (H 0) contact - pieceVal (H 1) contact) = K) ∧
        (∀ x : Site, W1Odd v = true →
          let z := mulI x + oppositeOrigin u
          z ∈ (H 1).placed → z ∈ Q.placed →
            (pieceVal (H 1) z - pieceVal Q z = K ↔ directHeight D f v x + CD = C)) ∧
        (∀ x : Site, W1Odd v = false →
          let z := mulI x + oppositeOrigin u
          z ∈ (H 1).placed → z ∈ Q.placed →
            (pieceVal (H 1) z - pieceVal Q z = K ↔ reflectedHeight D f v x + 2 * CR = 2 * C)) := by
  let u := v ++ [Digit.one]
  obtain ⟨heL, heP, contact, C, K, hc₀, hc₁, hfirst, hnorm, hanchor⟩ :=
    LOppAltZeroAddedHeadNormalization.normalized_registered_reduction D f v hv hg
  obtain ⟨he4, _, _, CD, CR, hD, hR⟩ := actual_phase_traces D hS hA hB hAnc f v hv hg
  refine ⟨he4, heL, heP, contact, C, K, CD, CR, hc₀, hc₁, hfirst, hanchor, ?_, ?_⟩
  · intro x hp
    dsimp only
    intro hH hQ
    let z := mulI x + oppositeOrigin u
    have hn := hnorm z hH hQ
    have hf := LOppAltZeroAddedHeadNormalization.registered_added_head_difference D f v z
    dsimp only at hn hf
    rw [← hf] at hn
    have ht := hD x hp hH hQ
    constructor
    · intro hk
      have hC := hn.2 hk
      linarith only [hC, ht]
    · intro hscalar
      apply hn.1
      linarith only [hscalar, ht]
  · intro x hp
    dsimp only
    intro hH hQ
    let z := mulI x + oppositeOrigin u
    have hn := hnorm z hH hQ
    have hf := LOppAltZeroAddedHeadNormalization.registered_added_head_difference D f v z
    dsimp only at hn hf
    rw [← hf] at hn
    have ht := hR x hp hH hQ
    constructor
    · intro hk
      have hC := hn.2 hk
      linarith only [hC, ht]
    · intro hscalar
      apply hn.1
      linarith only [hscalar, ht]


/-- For an even chart displacement, the difference of two quadratic
height increments is a linear expression in their offset difference. -/
theorem height_difference_increment (x h d e : Site) (hh : EvenSite h) :
    (h0 ((x + h) + d) - h0 ((x + h) + e)) - (h0 (x + d) - h0 (x + e)) =
      -dotS (JointRot.hHalf h) (d - e) := by
  have hd := centeredQuarterTurnCorrection_add (x + d) hh
  have he := centeredQuarterTurnCorrection_add (x + e) hh
  have hxd : (x + h) + d = (x + d) + h := by abel
  have hxe : (x + h) + e = (x + e) + h := by abel
  simp only [h0, hxd, hxe, hd, he, dotS, JointRot.hHalf,
    Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
  ring

/-- The direct trace increment along any even chart displacement is the
explicit difference of its two height and affine factors. -/
theorem direct_height_increment (D : JointData) (f : Word → JSlice) (v : Word)
    (x h : Site) (hh : EvenSite h) :
    let u := v ++ [Digit.one]
    let H := head D f u true true 1
    let Q := physicalRow f v
    let d := headChartOffset D f v Digit.one 1
    let e := rowOneChartOffset u v
    let α : Site := ((fracOdd (swapW v)).num, -(fracOdd (swapW v)).den)
    directHeight D f v (x + h) - directHeight D f v x =
      -dotS (JointRot.hHalf h) (d - e) - dotS (altCf v true).2 h - dotS α h +
        dotS H.aff (mulI h) - dotS Q.aff (mulI h) := by
  let u := v ++ [Digit.one]
  let d := headChartOffset D f v Digit.one 1
  let e := rowOneChartOffset u v
  have hheight := height_difference_increment x h d e hh
  dsimp only [directHeight]
  simp only [dotS, mulI, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hheight ⊢
  nlinarith only [hheight]

/-- The reflected trace has the same height increment, with the
half-turn affine factor contributing its explicit extra term. -/
theorem reflected_height_increment (D : JointData) (f : Word → JSlice) (v : Word)
    (x h : Site) (hh : EvenSite h) :
    let u := v ++ [Digit.one]
    let H := head D f u true true 1
    let Q := physicalRow f v
    let d := headChartOffset D f v Digit.one 1
    let e := rowOneChartOffset u v
    reflectedHeight D f v (x + h) - reflectedHeight D f v x =
      2 * (-dotS (JointRot.hHalf h) (d - e) - dotS (altCf v true).2 h +
        dotS H.aff (mulI h) - dotS Q.aff (mulI h) + dotS (altE (swapW v)) h) := by
  let u := v ++ [Digit.one]
  let d := headChartOffset D f v Digit.one 1
  let e := rowOneChartOffset u v
  have hheight := height_difference_increment x h d e hh
  dsimp only [reflectedHeight]
  simp only [dotS, mulI, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hheight ⊢
  nlinarith only [hheight]


/-- The row-one chart offset has even coordinate sum. -/
theorem row_one_chart_even (v : Word) :
    EvenSite (rowOneChartOffset (v ++ [Digit.one]) v) := by
  let u := v ++ [Digit.one]
  have hp (w : Word) : EvenSite (texV1Even (fracEven w)) := by
    have h := SiteHullEven.curE_even w
    change ((fracEven w).num + (fracEven w).den) % 2 = 0 at h
    simp only [EvenSite, texV1Even]
    omega
  have hq : EvenSite (q0Off u .q1Plus) := by
    have ha := (LOppAltZeroAffine.period_vectors_even u).1
    cases ho : W1Odd u <;> simp [q0Off, offsetQ0, ho, evenSite_zero, ha]
  have hr : EvenSite (texV1Even (fracEven u) - q0Off u .q1Plus - texV1Even (fracEven v)) :=
    evenSite_sub (evenSite_sub (hp u) hq) (hp v)
  have he : (texV1Even (fracEven u) - ((0 : ℤ), (1 : ℤ))) - q0Off u .q1Plus -
      (texV1Even (fracEven v) - ((0 : ℤ), (1 : ℤ))) =
      texV1Even (fracEven u) - q0Off u .q1Plus - texV1Even (fracEven v) := by abel
  unfold rowOneChartOffset
  rw [he]
  unfold EvenSite at hr ⊢
  simp only [JointRot.rotR]
  omega

/-- When the two chart offsets have even difference, their quadratic
height difference has an affine increment for every displacement. -/
theorem height_difference_increment_of_offset (x h d e : Site) (he : EvenSite (d - e)) :
    (h0 ((x + h) + d) - h0 ((x + h) + e)) - (h0 (x + d) - h0 (x + e)) =
      -dotS (JointRot.hHalf (d - e)) h := by
  have h₀ := JointRot.h0_sub (x + d) (d - e) he
  have h₁ := JointRot.h0_sub ((x + h) + d) (d - e) he
  have e₀ : (x + d) - (d - e) = x + e := by abel
  have e₁ : ((x + h) + d) - (d - e) = (x + h) + e := by abel
  rw [e₀] at h₀
  rw [e₁] at h₁
  simp only [dotS, Prod.fst_add, Prod.snd_add] at h₀ h₁ ⊢
  linarith only [h₀, h₁]

/-- The two chart offsets used at the added-head row overlap have even
difference. -/
theorem head_row_chart_difference_even (D : JointData) (f : Word → JSlice) (v : Word) :
    EvenSite (headChartOffset D f v Digit.one 1 - rowOneChartOffset (v ++ [Digit.one]) v) :=
  evenSite_sub (LOppAltZeroAffine.head_chart_even D f v Digit.one 1) (row_one_chart_even v)

/-- The direct trace increment is affine for every displacement in the
common chart. -/
theorem direct_height_increment_all (D : JointData) (f : Word → JSlice) (v : Word)
    (x h : Site) :
    let u := v ++ [Digit.one]
    let H := head D f u true true 1
    let Q := physicalRow f v
    let d := headChartOffset D f v Digit.one 1
    let e := rowOneChartOffset u v
    let α : Site := ((fracOdd (swapW v)).num, -(fracOdd (swapW v)).den)
    directHeight D f v (x + h) - directHeight D f v x =
      -dotS (JointRot.hHalf (d - e)) h - dotS (altCf v true).2 h - dotS α h +
        dotS H.aff (mulI h) - dotS Q.aff (mulI h) := by
  let u := v ++ [Digit.one]
  let d := headChartOffset D f v Digit.one 1
  let e := rowOneChartOffset u v
  have hheight := height_difference_increment_of_offset x h d e (head_row_chart_difference_even D f v)
  dsimp only [directHeight]
  simp only [dotS, mulI, Prod.fst_add, Prod.snd_add] at hheight ⊢
  nlinarith only [hheight]

/-- The reflected trace increment is affine for every displacement in
the common chart. -/
theorem reflected_height_increment_all (D : JointData) (f : Word → JSlice) (v : Word)
    (x h : Site) :
    let u := v ++ [Digit.one]
    let H := head D f u true true 1
    let Q := physicalRow f v
    let d := headChartOffset D f v Digit.one 1
    let e := rowOneChartOffset u v
    reflectedHeight D f v (x + h) - reflectedHeight D f v x =
      2 * (-dotS (JointRot.hHalf (d - e)) h - dotS (altCf v true).2 h +
        dotS H.aff (mulI h) - dotS Q.aff (mulI h) + dotS (altE (swapW v)) h) := by
  let u := v ++ [Digit.one]
  let d := headChartOffset D f v Digit.one 1
  let e := rowOneChartOffset u v
  have hheight := height_difference_increment_of_offset x h d e (head_row_chart_difference_even D f v)
  dsimp only [reflectedHeight]
  simp only [dotS, mulI, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hheight ⊢
  nlinarith only [hheight]


/-- The direct trace's affine change under a chart displacement. -/
def directIncrement (D : JointData) (f : Word → JSlice) (v : Word) (h : Site) : ℤ :=
  let u := v ++ [Digit.one]
  let H := head D f u true true 1
  let Q := physicalRow f v
  let d := headChartOffset D f v Digit.one 1
  let e := rowOneChartOffset u v
  let α : Site := ((fracOdd (swapW v)).num, -(fracOdd (swapW v)).den)
  (-dotS (JointRot.hHalf (d - e)) h - dotS (altCf v true).2 h - dotS α h +
    dotS H.aff (mulI h) - dotS Q.aff (mulI h))

/-- The reflected trace's affine change under a chart displacement. -/
def reflectedIncrement (D : JointData) (f : Word → JSlice) (v : Word) (h : Site) : ℤ :=
  let u := v ++ [Digit.one]
  let H := head D f u true true 1
  let Q := physicalRow f v
  let d := headChartOffset D f v Digit.one 1
  let e := rowOneChartOffset u v
  2 * (-dotS (JointRot.hHalf (d - e)) h - dotS (altCf v true).2 h +
    dotS H.aff (mulI h) - dotS Q.aff (mulI h) + dotS (altE (swapW v)) h)

/-- The direct trace is its zero-chart value plus its affine increment. -/
theorem direct_height_from_zero (D : JointData) (f : Word → JSlice) (v : Word) (x : Site) :
    directHeight D f v x = directHeight D f v 0 + directIncrement D f v x := by
  have h := direct_height_increment_all D f v 0 x
  change directHeight D f v (0 + x) - directHeight D f v 0 = directIncrement D f v x at h
  simp only [zero_add] at h
  linarith only [h]

/-- The reflected trace is its zero-chart value plus its affine increment. -/
theorem reflected_height_from_zero (D : JointData) (f : Word → JSlice) (v : Word) (x : Site) :
    reflectedHeight D f v x = reflectedHeight D f v 0 + reflectedIncrement D f v x := by
  have h := reflected_height_increment_all D f v 0 x
  change reflectedHeight D f v (0 + x) - reflectedHeight D f v 0 = reflectedIncrement D f v x at h
  simp only [zero_add] at h
  linarith only [h]

/-- The added-head value tie is exactly the affine increment plus a
single scalar anchor, for the same contact and constants as the first-head
normalization. -/
theorem normalized_phase_anchor_reduction (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hB : PaperAltBdry D) (hAnc : PaperAltAnc D) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true
    let L := outer f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := physicalRow f v
    (tEP D f u)[4]? = some (rowOne f u v) ∧
      (aEP D f w)[0]? = some L ∧ (aEP D f w)[2]? = some P ∧
      ∃ contact : Site, ∃ C K CD CR : ℤ,
        contact ∈ (H 0).placed ∧ contact ∈ (H 1).placed ∧
        (∀ z ∈ Q.placed, (z ∈ (physicalStem f v).placed ∨ z ∈ (H 0).placed) →
          pieceVal L z - pieceVal P z = C) ∧
        (∀ z ∈ (H 0).placed, z ∈ Q.placed →
          pieceVal (H 0) z - pieceVal Q z -
            (pieceVal (H 0) contact - pieceVal (H 1) contact) = K) ∧
        (∀ x : Site, W1Odd v = true →
          let z := mulI x + oppositeOrigin u
          z ∈ (H 1).placed → z ∈ Q.placed →
            (pieceVal (H 1) z - pieceVal Q z = K ↔
              directIncrement D f v x + (directHeight D f v 0 + CD - C) = 0)) ∧
        (∀ x : Site, W1Odd v = false →
          let z := mulI x + oppositeOrigin u
          z ∈ (H 1).placed → z ∈ Q.placed →
            (pieceVal (H 1) z - pieceVal Q z = K ↔
              reflectedIncrement D f v x + (reflectedHeight D f v 0 + 2 * CR - 2 * C) = 0)) := by
  obtain ⟨he4, heL, heP, contact, C, K, CD, CR, hc₀, hc₁, hfirst, hanchor, hD, hR⟩ :=
    normalized_actual_phase_traces D hS hA hB hAnc f v hv hg
  refine ⟨he4, heL, heP, contact, C, K, CD, CR, hc₀, hc₁, hfirst, hanchor, ?_, ?_⟩
  · intro x hp
    dsimp only
    intro hH hQ
    have ht := hD x hp hH hQ
    have hi := direct_height_from_zero D f v x
    constructor
    · intro hk
      have hscalar := ht.1 hk
      linarith only [hscalar, hi]
    · intro hscalar
      apply ht.2
      linarith only [hscalar, hi]
  · intro x hp
    dsimp only
    intro hH hQ
    have ht := hR x hp hH hQ
    have hi := reflected_height_from_zero D f v x
    constructor
    · intro hk
      have hscalar := ht.1 hk
      linarith only [hscalar, hi]
    · intro hscalar
      apply ht.2
      linarith only [hscalar, hi]


/-- The direct trace increment vanishes identically exactly when its two
coordinate increments vanish. -/
theorem direct_increment_zero_iff_basis (D : JointData) (f : Word → JSlice) (v : Word) :
    (∀ h : Site, directIncrement D f v h = 0) ↔
      directIncrement D f v ((1 : ℤ), (0 : ℤ)) = 0 ∧
        directIncrement D f v ((0 : ℤ), (1 : ℤ)) = 0 := by
  constructor
  · intro h
    exact ⟨h (1, 0), h (0, 1)⟩
  · rintro ⟨h₁, h₂⟩ h
    have hm₁ := congrArg (fun t : ℤ => h.1 * t) h₁
    have hm₂ := congrArg (fun t : ℤ => h.2 * t) h₂
    simp only [directIncrement, dotS, mulI, neg_zero,
      mul_zero, mul_one, zero_add, add_zero] at hm₁ hm₂ ⊢
    nlinarith only [hm₁, hm₂]

/-- The reflected trace increment has the same two-coordinate
characterization. -/
theorem reflected_increment_zero_iff_basis (D : JointData) (f : Word → JSlice) (v : Word) :
    (∀ h : Site, reflectedIncrement D f v h = 0) ↔
      reflectedIncrement D f v ((1 : ℤ), (0 : ℤ)) = 0 ∧
        reflectedIncrement D f v ((0 : ℤ), (1 : ℤ)) = 0 := by
  constructor
  · intro h
    exact ⟨h (1, 0), h (0, 1)⟩
  · rintro ⟨h₁, h₂⟩ h
    have hm₁ := congrArg (fun t : ℤ => h.1 * t) h₁
    have hm₂ := congrArg (fun t : ℤ => h.2 * t) h₂
    simp only [reflectedIncrement, dotS, mulI, neg_zero,
      mul_zero, mul_one, zero_add, add_zero] at hm₁ hm₂ ⊢
    nlinarith only [hm₁, hm₂]


/-- The direct-phase chart, donor and physical affine coefficients cancel
when the rotated even fraction has the stated coordinates. -/
theorem direct_slope_coordinate_identity (n m k l rn rd : ℤ)
    (hn : 2 * rn = l - k) (hd : 2 * rd = l + k) :
    -JointRot.hHalf (JointRot.rotR (((l, k) : Site) - (n - m, n + m))) -
        ((rn, -rd) : Site) + ((-m, -n) : Site) = 0 := by
  apply Prod.ext <;>
    simp [JointRot.hHalf, JointRot.rotR] <;> omega

/-- The reflected-phase chart and half-turn coefficients have the
corresponding cancellation in parent coordinates. -/
theorem reflected_slope_coordinate_identity (p d q e : ℤ) :
    let W : Site := (2 * d + e, 2 * p + q)
    let B : Site := (p + q - (d + e), p + q + (d + e))
    let W₀ : Site := (e, q)
    let B₀ : Site := (p - d, p + d)
    let E : Site := (e - q + d - p, -e - q - d - p)
    (-JointRot.hHalf (JointRot.rotR (-W₀ - B₀ - W - B)) - ((d, p) : Site) +
      ((-d - e, -p - q) : Site) + E = 0) := by
  apply Prod.ext <;>
    simp [JointRot.hHalf, JointRot.rotR] <;> omega


/-- The difference of the two chart offsets is the quarter turn of the
difference between their actual physical frames. -/
theorem head_row_chart_rotated_difference (D : JointData) (f : Word → JSlice) (v : Word) :
    let u := v ++ [Digit.one]
    let H := head D f u true true 1
    let Q := physicalRow f v
    let d := headChartOffset D f v Digit.one 1
    let e := rowOneChartOffset u v
    mulI (d - e) = (texV1Even (fracEven v) - ((0 : ℤ), (1 : ℤ))) -
      (altCf v true).1 + Q.off - H.off := by
  let u := v ++ [Digit.one]
  let H := head D f u true true 1
  let Q := physicalRow f v
  let d := headChartOffset D f v Digit.one 1
  let e := rowOneChartOffset u v
  have hz : mulI (0 : Site) = 0 := rfl
  have hH : mulI d + (altCf v true).1 + H.off = oppositeOrigin u := by
    simpa only [zero_add, hz, d, H, u] using head_chart_site D f v Digit.one 1 (0 : Site)
  have hQ : mulI e + (texV1Even (fracEven v) - ((0 : ℤ), (1 : ℤ))) + Q.off = oppositeOrigin u := by
    change mulI e + (texV1Even (fracEven v) - ((0 : ℤ), (1 : ℤ))) +
      (q0Off u .q1Plus + CorrectedLQ.offQ (u ++ [Digit.three]) false) = oppositeOrigin u
    simpa only [zero_add, hz, add_assoc, e] using row_one_chart_site u v (0 : Site)
  change mulI (d - e) = (texV1Even (fracEven v) - ((0 : ℤ), (1 : ℤ))) -
    (altCf v true).1 + Q.off - H.off
  have hrot : mulI (d - e) = mulI d - mulI e := by
    apply Prod.ext <;> simp [mulI]
    all_goals ring
  rw [hrot]
  calc
    mulI d - mulI e =
        (mulI d + (altCf v true).1 + H.off) -
          (mulI e + (texV1Even (fracEven v) - ((0 : ℤ), (1 : ℤ))) + Q.off) +
          ((texV1Even (fracEven v) - ((0 : ℤ), (1 : ℤ))) - (altCf v true).1 + Q.off - H.off) := by abel
    _ = _ := by rw [hH, hQ, sub_self, zero_add]


/-- In the direct phase the head-row chart displacement is the reverse
quarter turn of `vQ1 - vP2`. -/
theorem direct_chart_difference (D : JointData) (f : Word → JSlice) (v : Word)
    (hphase : W1Odd v = true) :
    let u := v ++ [Digit.one]
    headChartOffset D f v Digit.one 1 - rowOneChartOffset u v =
      JointRot.rotR (vQ1 u - vP2 u) := by
  let u := v ++ [Digit.one]
  let H := head D f u true true 1
  let Q := physicalRow f v
  let d := headChartOffset D f v Digit.one 1
  let e := rowOneChartOffset u v
  have hu : W1Odd u = false := by
    simpa only [hphase, Bool.not_true] using ConnectedAltL.W1Odd_snoc_one v
  have hq : vQ1 u = texV1Even (fracEven v) := (LOppAltZeroUnshiftedHead.exit_even_axes v).1
  have hc : (altCf v true).1 = vQ1 u - ((0 : ℤ), (1 : ℤ)) := by
    rw [LOppAltZeroHeadSupport.direct_head_rotation_offset v hphase,
      LOppAltZeroUnshiftedHead.odd_even_first_period_relation v]
    abel
  have hoff : Q.off - H.off = vQ1 u - vP2 u := by
    have h := LOppAltZeroFirstPeriodBands.row_one_head_one_offset D f v
    change Q.off - H.off = if W1Odd u then -vQ1 u - vP2 u else vQ1 u - vP2 u at h
    simpa only [hu, Bool.false_eq_true, if_false] using h
  have hgap := head_row_chart_rotated_difference D f v
  change mulI (d - e) = (texV1Even (fracEven v) - ((0 : ℤ), (1 : ℤ))) -
    (altCf v true).1 + Q.off - H.off at hgap
  have haxis : mulI (d - e) = vQ1 u - vP2 u := by
    rw [← hq, hc] at hgap
    have he : (vQ1 u - ((0 : ℤ), (1 : ℤ))) -
        (vQ1 u - ((0 : ℤ), (1 : ℤ))) + Q.off - H.off = Q.off - H.off := by abel
    rw [he, hoff] at hgap
    exact hgap
  change d - e = JointRot.rotR (vQ1 u - vP2 u)
  have h := congrArg JointRot.rotR haxis
  change ((d - e).1, -(-(d - e).2)) = _ at h
  simpa only [neg_neg, Prod.eta] using h


/-- In the reflected phase the head-row chart displacement is the reverse
quarter turn of the four negative parent and child periods. -/
theorem reflected_chart_difference (D : JointData) (f : Word → JSlice) (v : Word)
    (hphase : W1Odd v = false) :
    let u := v ++ [Digit.one]
    headChartOffset D f v Digit.one 1 - rowOneChartOffset u v =
      JointRot.rotR (-vQ1 v - vP2 v - vQ1 u - vP2 u) := by
  let u := v ++ [Digit.one]
  let H := head D f u true true 1
  let Q := physicalRow f v
  let d := headChartOffset D f v Digit.one 1
  let e := rowOneChartOffset u v
  have hu : W1Odd u = true := by
    simpa only [hphase, Bool.not_false] using ConnectedAltL.W1Odd_snoc_one v
  have hq : vQ1 u = texV1Even (fracEven v) := (LOppAltZeroUnshiftedHead.exit_even_axes v).1
  have hc : (altCf v true).1 = vQ1 u + vQ1 v + vP2 v - ((0 : ℤ), (1 : ℤ)) := by
    simp only [altCf, hphase, Bool.false_eq_true, if_false]
    change texV1Odd (fracOdd v) + vP2 v - ((0 : ℤ), (1 : ℤ)) = _
    rw [LOppAltZeroHeadSupport.head_first_period,
      LOppAltZeroUnshiftedHead.odd_even_first_period_relation]
  have hoff : Q.off - H.off = -vQ1 u - vP2 u := by
    have h := LOppAltZeroFirstPeriodBands.row_one_head_one_offset D f v
    change Q.off - H.off = if W1Odd u then -vQ1 u - vP2 u else vQ1 u - vP2 u at h
    simpa only [hu, if_true] using h
  have hgap := head_row_chart_rotated_difference D f v
  change mulI (d - e) = (texV1Even (fracEven v) - ((0 : ℤ), (1 : ℤ))) -
    (altCf v true).1 + Q.off - H.off at hgap
  have haxis : mulI (d - e) = -vQ1 v - vP2 v - vQ1 u - vP2 u := by
    rw [← hq, hc] at hgap
    have he : (vQ1 u - ((0 : ℤ), (1 : ℤ))) -
        (vQ1 u + vQ1 v + vP2 v - ((0 : ℤ), (1 : ℤ))) + Q.off - H.off =
        -vQ1 v - vP2 v + (Q.off - H.off) := by abel
    rw [he, hoff] at hgap
    convert hgap using 1
    abel
  change d - e = JointRot.rotR (-vQ1 v - vP2 v - vQ1 u - vP2 u)
  have h := congrArg JointRot.rotR haxis
  change ((d - e).1, -(-(d - e).2)) = _ at h
  simpa only [neg_neg, Prod.eta] using h


/-- The affine-factor difference between the added head and row is the
current odd transverse factor. -/
theorem head_row_affine_difference (D : JointData) (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    (head D f u true true 1).aff - (physicalRow f v).aff = aP2 u := by
  let u := v ++ [Digit.one]
  let H := head D f u true true
  let Q := physicalRow f v
  have hc := LOppAltZeroRowOneValues.case_affines D f v
  change (H 0).aff = aP2 v + aQ2 v ∧
    q0Aff u .q1Plus + CorrectedLQ.affQ (u ++ [Digit.three]) false = aP2 v + aQ2 v at hc
  have hs := LOppAltZeroContact.child_transverse_affine v Digit.one (by decide)
  have hH₀ : (H 0).aff = aP2 u := by
    rw [hc.1]
    exact hs.symm
  have hQ : Q.aff = aP2 u := by
    change q0Aff u .q1Plus + CorrectedLQ.affQ (u ++ [Digit.three]) false = aP2 u
    rw [hc.2]
    exact hs.symm
  have hH₁ : (H 1).aff = (H 0).aff + aP2 u :=
    (LOppAltZeroHeadTrace.head_stride D f v Digit.one (by decide) hg).2.1
  change (H 1).aff - Q.aff = aP2 u
  rw [hH₁, hH₀, hQ]
  abel

/-- The direct-phase trace has zero affine increment at every chart
site. -/
theorem direct_increment_zero (D : JointData) (f : Word → JSlice) (v : Word)
    (hphase : W1Odd v = true)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (x : Site) :
    directIncrement D f v x = 0 := by
  let u := v ++ [Digit.one]
  let p := (parentsAt u).odd
  let q := (parentsAt u).even
  let H := head D f u true true 1
  let Q := physicalRow f v
  let d := headChartOffset D f v Digit.one 1
  let e := rowOneChartOffset u v
  let α : Site := ((fracOdd (swapW v)).num, -(fracOdd (swapW v)).den)
  have hrot := LOppAltZeroEntryFourDonorSupport.donor_period_rotation v
  have h₁ := congrArg Prod.fst hrot
  have h₂ := congrArg Prod.snd hrot
  change -((fracOdd (swapW v)).num + (fracOdd (swapW v)).den) = -q.den at h₁
  change (fracOdd (swapW v)).num - (fracOdd (swapW v)).den = -q.num at h₂
  have hn : 2 * (fracOdd (swapW v)).num = q.den - q.num := by omega
  have hd : 2 * (fracOdd (swapW v)).den = q.den + q.num := by omega
  have hcf : (altCf v true).2 = 0 := by simp [altCf, hphase]
  have hδ : d - e = JointRot.rotR (vQ1 u - vP2 u) := direct_chart_difference D f v hphase
  have haff : H.aff - Q.aff = aP2 u := head_row_affine_difference D f v hg
  have hzero : -JointRot.hHalf (d - e) - α + JointRot.rotR (aP2 u) = 0 := by
    rw [hδ]
    have hz := direct_slope_coordinate_identity p.num p.den q.num q.den
      (fracOdd (swapW v)).num (fracOdd (swapW v)).den hn hd
    simpa [α, vQ1, vP2, aP2, texV1Even, texV2, offsetA, JointRot.rotR] using hz
  have heq : directIncrement D f v x =
      dotS (-JointRot.hHalf (d - e) - α + JointRot.rotR (H.aff - Q.aff)) x := by
    dsimp only [directIncrement]
    rw [hcf]
    simp [dotS, mulI, JointRot.rotR]; ring
  rw [haff, hzero] at heq
  simpa [dotS] using heq


/-- The alternate half-turn factor in the swapped chart, in the original
parent coordinates. -/
theorem swapped_alternate_factor (v : Word) :
    let p := (parentsAt v).odd
    let q := (parentsAt v).even
    altE (swapW v) = ((q.den - q.num + p.den - p.num,
      -q.den - q.num - p.den - p.num) : Site) := by
  let p := (parentsAt v).odd
  let q := (parentsAt v).even
  have haxes := JointRot.vecs_swapW v
  have hp₁ := congrArg Prod.fst haxes.2.1
  have hp₂ := congrArg Prod.snd haxes.2.1
  have hq₁ := congrArg Prod.fst haxes.2.2.2.1
  have hq₂ := congrArg Prod.snd haxes.2.2.2.1
  simp only [vP2, vQ2, texV2] at hp₁ hp₂ hq₁ hq₂
  apply Prod.ext <;>
    simp [altE, aP2, aQ2, offsetA] <;> omega

/-- The reflected-phase trace has zero affine increment at every chart
site. -/
theorem reflected_increment_zero (D : JointData) (f : Word → JSlice) (v : Word)
    (hphase : W1Odd v = false)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (x : Site) :
    reflectedIncrement D f v x = 0 := by
  let u := v ++ [Digit.one]
  let p := (parentsAt v).odd
  let q := (parentsAt v).even
  let H := head D f u true true 1
  let Q := physicalRow f v
  let d := headChartOffset D f v Digit.one 1
  let e := rowOneChartOffset u v
  have hcf : (altCf v true).2 = mulI (aP2 v) := by simp [altCf, hphase]
  have hδ : d - e = JointRot.rotR (-vQ1 v - vP2 v - vQ1 u - vP2 u) :=
    reflected_chart_difference D f v hphase
  have haff : H.aff - Q.aff = aP2 u := head_row_affine_difference D f v hg
  have hE : altE (swapW v) = ((q.den - q.num + p.den - p.num,
      -q.den - q.num - p.den - p.num) : Site) := swapped_alternate_factor v
  have hzero : -JointRot.hHalf (d - e) - (altCf v true).2 +
      JointRot.rotR (aP2 u) + altE (swapW v) = 0 := by
    rw [hδ, hcf, hE]
    have hW : vQ1 u = ((2 * p.den + q.den, 2 * p.num + q.num) : Site) := by
      apply Prod.ext <;>
        simp [u, p, q, vQ1, parentsAt_append_singleton, Parents.step, Parents.current,
          Parents.combine, texV1Even]
    have hB : vP2 u = ((p.num + q.num - (p.den + q.den),
        p.num + q.num + (p.den + q.den)) : Site) := by
      apply Prod.ext <;>
        simp [u, p, q, vP2, parentsAt_append_singleton, Parents.step, Parents.current,
          Parents.combine, texV2]
    have hs : mulI (aP2 v) = ((p.den, p.num) : Site) := by
      simp [mulI, aP2, p, offsetA]
    have hrot : JointRot.rotR (aP2 u) = ((-p.den - q.den, -p.num - q.num) : Site) := by
      apply Prod.ext <;>
        simp [u, p, q, aP2, parentsAt_append_singleton, Parents.step, Parents.current,
          Parents.combine, offsetA, JointRot.rotR] <;> ring
    have hW₀ : vQ1 v = ((q.den, q.num) : Site) := rfl
    have hB₀ : vP2 v = ((p.num - p.den, p.num + p.den) : Site) := rfl
    rw [hW, hB, hs, hrot, hW₀, hB₀]
    exact reflected_slope_coordinate_identity p.num p.den q.num q.den
  have heq : reflectedIncrement D f v x =
      2 * dotS (-JointRot.hHalf (d - e) - (altCf v true).2 +
        JointRot.rotR (H.aff - Q.aff) + altE (swapW v)) x := by
    dsimp only [reflectedIncrement]
    simp [dotS, mulI, JointRot.rotR]; ring
  rw [haff, hzero] at heq
  simpa [dotS] using heq


/-- In both phases, the actual added-head value tie is equivalent to one
scalar anchor equation for the original contact and comparison constant. -/
theorem normalized_constant_anchor_reduction (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hB : PaperAltBdry D) (hAnc : PaperAltAnc D) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true
    let L := outer f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := physicalRow f v
    (tEP D f u)[4]? = some (rowOne f u v) ∧
      (aEP D f w)[0]? = some L ∧ (aEP D f w)[2]? = some P ∧
      ∃ contact : Site, ∃ C K CD CR : ℤ,
        contact ∈ (H 0).placed ∧ contact ∈ (H 1).placed ∧
        (∀ z ∈ Q.placed, (z ∈ (physicalStem f v).placed ∨ z ∈ (H 0).placed) →
          pieceVal L z - pieceVal P z = C) ∧
        (∀ z ∈ (H 0).placed, z ∈ Q.placed →
          pieceVal (H 0) z - pieceVal Q z -
            (pieceVal (H 0) contact - pieceVal (H 1) contact) = K) ∧
        (∀ x : Site, W1Odd v = true →
          let z := mulI x + oppositeOrigin u
          z ∈ (H 1).placed → z ∈ Q.placed →
            (pieceVal (H 1) z - pieceVal Q z = K ↔ directHeight D f v 0 + CD = C)) ∧
        (∀ x : Site, W1Odd v = false →
          let z := mulI x + oppositeOrigin u
          z ∈ (H 1).placed → z ∈ Q.placed →
            (pieceVal (H 1) z - pieceVal Q z = K ↔ reflectedHeight D f v 0 + 2 * CR = 2 * C)) := by
  obtain ⟨he4, heL, heP, contact, C, K, CD, CR, hc₀, hc₁, hfirst, hanchor, hD, hR⟩ :=
    normalized_phase_anchor_reduction D hS hA hB hAnc f v hv hg
  refine ⟨he4, heL, heP, contact, C, K, CD, CR, hc₀, hc₁, hfirst, hanchor, ?_, ?_⟩
  · intro x hp
    dsimp only
    intro hH hQ
    have h := hD x hp hH hQ
    rw [direct_increment_zero D f v hp hg x] at h
    simpa only [zero_add, sub_eq_zero] using h
  · intro x hp
    dsimp only
    intro hH hQ
    have h := hR x hp hH hQ
    rw [reflected_increment_zero D f v hp hg x] at h
    simpa only [zero_add, sub_eq_zero] using h

end FLatticePaper.Tiles.LOppAltZeroActualPhaseTrace
