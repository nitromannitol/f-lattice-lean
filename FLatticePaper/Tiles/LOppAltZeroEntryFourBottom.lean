import FLatticePaper.Tiles.LOppAltZeroAddedHeadTrace

/-! # The bottom donor branch at the added head

The rotated standard donor also has a bottom-edge reading. This supplies
the branch not covered by its top-edge trace. -/

namespace FLatticePaper.Tiles.LOppAltZeroEntryFourBottom

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly LCorrecProps SiteStrings CorrectedHeadColumn CorrectedHeadHeights
open MixedCompatEdges CorrectedCellsBands LOppAltZeroStemHeadFrame LOppAltZeroHeadTrace LOppAltZeroRegister

/-- The rotated odd standard donor has one constant on its bottom edge. -/
theorem odd_bottom_trace (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice)
    (w : Word) (n : ℕ) (hg : GoodBelow D f n) (hw : w.length < n) :
    ∃ K : ℤ, ∀ x ∈ (f w).tOdd.dom,
      edge (hWordOf w false) (hWordOf (swapW w) true)
        (texV1Odd (fracOdd w)) (texV2 (fracOdd w)) .hPlus x →
      (f w).tOdd.val x = K := by
  have hr : (swapW w).length < n := by rwa [JointRot.length_swapW]
  have sl (k : Word) (hk : k.length < n) :=
    JointRot.family_slopes D f k.length (fun l hl => (hg l (lt_of_le_of_lt hl hk)).1)
      (JointRot.baseSlopes_paper D hS hA) k le_rfl
  have res (k : Word) (hk : k.length < n) := WeakStepAssembly.slice_respects D f k (hg k hk).1
  obtain ⟨K, hK⟩ := four_edges _ _ _ _ _ _ _ _ _
    (hWordOf_head_last w false).1 (hWordOf_head_last w false).2
    (hWordOf_head_last (swapW w) true).1 (hWordOf_head_last (swapW w) true).2
    (res w hw).1 (res (swapW w) hr).2 (sl w hw).1 (sl (swapW w) hr).2.1
    (hg w hw).2.2.1.2.2.1 (hg w hw).2.2.2.1.1 .hPlus
  refine ⟨K, fun x hx he => ?_⟩
  have h := hK x hx he
  simpa only [edgeHeight, sub_zero] using h


/-- Entry 4 of the even standard decomposition has its bottom-donor trace
in the physical chart of the enclosing entry 2. -/
theorem row_one_bottom_trace (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice)
    (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := physicalRow f v
    (tEP D f u)[4]? = some (rowOne f u v) ∧ (aEP D f w)[2]? = some P ∧
      ∃ C : ℤ, ∀ x : Site,
        let y := x + rowOneChartOffset u v
        let z := mulI x + oppositeOrigin u
        y ∈ (f (swapW v)).tOdd.dom →
        edge (hWordOf (swapW v) false) (hWordOf (swapW (swapW v)) true)
          (texV1Odd (fracOdd (swapW v))) (texV2 (fracOdd (swapW v))) .hPlus y →
        z ∈ Q.placed ∧ pieceVal P z - h0 x =
          h0 y - h0 x + dotS Q.aff z + C := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let Q := physicalRow f v
  let cq := texV1Even (fracEven v) - ((0 : ℤ), (1 : ℤ))
  have hvlen : v.length < w.length := by simp [u, w]
  have hvr : (swapW v).length < w.length := by rwa [JointRot.length_swapW]
  have sl (k : Word) (hk : k.length < w.length) :=
    JointRot.family_slopes D f k.length (fun l hl => (hg l (lt_of_le_of_lt hl hk)).1)
      (JointRot.baseSlopes_paper D hS hA) k le_rfl
  have hrot := JointRot.rawRot_of_tileRotation_slopes (f v).tEven (f (swapW v)).tOdd
    (texV1Even (fracEven v)) (hg v hvlen).2.2.2.1.2.1 (sl v hvlen).2.1 (sl (swapW v) hvr).1
  obtain ⟨R, hR⟩ := hrot
  obtain ⟨K, hK⟩ := odd_bottom_trace D hS hA f (swapW v) w.length hg hvr
  have hr : (regsAt u).2 = some v := (even_register_exits v).1
  obtain ⟨he, T, hT⟩ := row_one_placed D f v Digit.one (by decide) hv v hr hg
  have he4 := (register_entries D f v Digit.one (by decide) v hr).1
  refine ⟨he4, he, K - R + T, fun x => ?_⟩
  dsimp only
  intro hy hedge
  let y := x + rowOneChartOffset u v
  let z := mulI x + oppositeOrigin u
  obtain ⟨hm, hr⟩ := hR y hy
  have ht := hK y hy hedge
  have hc : mulI y + cq + q0Off u .q1Plus + P.off = z := row_one_chart_site u v x
  have hsub : z - Q.off = mulI y + cq := by
    change z - (q0Off u .q1Plus + P.off) = mulI y + cq
    rw [← hc]
    abel
  have hz : z ∈ Q.placed := by
    rw [JointRot.mem_placed]
    change z - Q.off ∈ (f v).tEven.dom
    rw [hsub]
    exact hm
  refine ⟨hz, ?_⟩
  have hp := hT z hz
  change pieceVal P z = (f v).tEven.val (z - Q.off) + dotS Q.aff z + T at hp
  rw [hsub] at hp
  simp only [dotS, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero] at hr
  linarith only [hp, hr, ht]

/-- The reflected added-head trace on the bottom donor support. -/
theorem added_head_reflected_bottom_trace (D : JointData)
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
    let δH := headChartOffset D f v Digit.one 1
    let δQ := rowOneChartOffset u v
    let origin := oppositeOrigin u
    (aEP D f w)[0]? = some L ∧ (aEP D f w)[2]? = some P ∧
      ∃ C : ℤ, ∀ x : Site,
        let yH := x + δH
        let yQ := x + δQ
        let t := altD (swapW v) false - yH
        let z := mulI x + origin
        t ∈ evenTile (swapW v) →
        t + texV2 (fracEven (swapW v)) ∈ evenTile (swapW v) →
        yQ ∈ (f (swapW v)).tOdd.dom →
        MixedCompatEdges.edge (hWordOf (swapW v) false) (hWordOf (swapW (swapW v)) true)
          (texV1Odd (fracOdd (swapW v))) (texV2 (fracOdd (swapW v))) .hPlus yQ →
        z ∈ H.placed ∧ z ∈ Q.placed ∧
          2 * (pieceVal L z - pieceVal P z) =
            2 * (h0 yH - h0 yQ - dotS (altCf v true).2 yH +
              dotS H.aff z - dotS Q.aff z + C) +
              dotS (altE (swapW v)) (altD (swapW v) false) - 2 * dotS (altE (swapW v)) t := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let H := head D f u true true 1
  let L := outer f u true true
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let Q := physicalRow f v
  let δH := headChartOffset D f v Digit.one 1
  let δQ := rowOneChartOffset u v
  let origin := oppositeOrigin u
  have hu : u.length < w.length := by simp [w]
  have hdef : EvenLDefined u := ⟨v, Digit.one, 0, by decide, by simp [u]⟩
  have hstrip : stripTrailing Digit.three u = u := by simp [u, JointRot.stripTrailing_snoc]
  have hpre : ¬ IsBase (stripTrailing Digit.three u) := by
    rw [hstrip]
    exact CorrectedLDisjoint.not_base_snoc v Digit.one hv
  obtain ⟨heL, heP, _, _⟩ := stem_head_row_comparison D f v hv hg
  obtain ⟨_, _, CP, hP⟩ := row_one_bottom_trace D hS hA f v hv hg
  obtain ⟨CH, hH⟩ := LOppAltZeroAffine.reflected_head_traces D hS hA hB hAnc f v Digit.one (by decide) hg
  have hi : 1 < 2 * (trailingCount Digit.three u + 1) - if true then 0 else 1 := by
    simp [u, JointRot.trailingCount_snoc]
  obtain ⟨bH, hbH⟩ := CorrectedBaseHeads.on_head D f u true true 1 hdef hpre (hg u hu).1 hi
  refine ⟨heL, heP, CH - CP + bH, ?_⟩
  intro x
  dsimp only
  intro ht ht' hyQ hedge
  let yH := x + δH
  let yQ := x + δQ
  let t := altD (swapW v) false - yH
  let z := mulI x + origin
  have hh := hH (⟨1, by decide⟩ : Fin 2) x ht ht'
  have hp := hP x hyQ hedge
  have hzH : z ∈ H.placed := hh.1
  have hzQ : z ∈ Q.placed := hp.1
  have hrL := hbH z hzH
  refine ⟨hzH, hzQ, ?_⟩
  have hhval : 2 * (pieceVal H z - h0 x) =
      2 * (h0 yH - h0 x - dotS (altCf v true).2 yH + dotS H.aff z + CH) +
        dotS (altE (swapW v)) (altD (swapW v) false) - 2 * dotS (altE (swapW v)) t := hh.2
  have hpval : pieceVal P z - h0 x =
      h0 yQ - h0 x + dotS Q.aff z + CP := hp.2
  linarith only [hhval, hpval, hrL]

set_option maxHeartbeats 400000 in
/-- At the second word, an actual added-head overlap site is on the
reflected head support and the bottom donor edge, but not on the donor top
edge. -/
theorem second_word_bottom_counterexample (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (f : Word → JSlice)
    (hg : GoodBelow D f ((([Digit.one, Digit.one] ++ [Digit.one]) ++ [Digit.three]).length)) :
    let v : Word := [Digit.one, Digit.one]
    let u := v ++ [Digit.one]
    let H := head D f u true true 1
    let Q := physicalRow f v
    let x : Site := (24, 9)
    let yH := x + headChartOffset D f v Digit.one 1
    let yQ := x + rowOneChartOffset u v
    let t := altD (swapW v) false - yH
    let z := mulI x + oppositeOrigin u
    W1Odd u = true ∧ z ∈ H.placed ∧ z ∈ Q.placed ∧
      yQ ∈ (f (swapW v)).tOdd.dom ∧
      edge (hWordOf (swapW v) false) (hWordOf (swapW (swapW v)) true)
        (texV1Odd (fracOdd (swapW v))) (texV2 (fracOdd (swapW v))) .hPlus yQ ∧
      ¬ edge (hWordOf (swapW v) false) (hWordOf (swapW (swapW v)) true)
        (texV1Odd (fracOdd (swapW v))) (texV2 (fracOdd (swapW v))) .hMinus yQ ∧
      yH ∉ evenTile (swapW v) ∧ t ∈ evenTile (swapW v) ∧
      t + texV2 (fracEven (swapW v)) ∈ evenTile (swapW v) := by
  let v : Word := [Digit.one, Digit.one]
  let u := v ++ [Digit.one]
  let x : Site := (24, 9)
  have hvlen : v.length < (((v ++ [Digit.one]) ++ [Digit.three]).length) := by simp [v]
  have hswap : swapW v = v := by decide
  have hOdd : (f (swapW v)).tOdd.dom = oddTile v := by
    rw [hswap, (WeakStepAssembly.slice_domains D f v (hg v hvlen).1).1, hS]
    rfl
  have hoff : (head D f u true true 1).off = ((27 : ℤ), (51 : ℤ)) := by
    rw [(LOppAltZeroActualInterface.interface_frames D f v).1]
    decide
  have hδH : headChartOffset D f v Digit.one 1 = ((-34 : ℤ), (14 : ℤ)) := by
    unfold headChartOffset
    rw [hoff]
    decide
  have hδQ : rowOneChartOffset u v = 0 := by decide
  have hz : mulI x + oppositeOrigin u = ((25 : ℤ), (57 : ℤ)) := by decide
  have hyH : x + headChartOffset D f v Digit.one 1 = ((-10 : ℤ), (23 : ℤ)) := by
    rw [hδH]
    decide
  have hyQ : x + rowOneChartOffset u v = ((24 : ℤ), (9 : ℤ)) := by rw [hδQ]; simp [x]
  have ht : altD (swapW v) false - (x + headChartOffset D f v Digit.one 1) =
      ((11 : ℤ), (4 : ℤ)) := by rw [hswap, hyH]; decide
  have ht' : ((11 : ℤ), (4 : ℤ)) + texV2 (fracEven (swapW v)) =
      ((1 : ℤ), (28 : ℤ)) := by rw [hswap]; decide
  have hOA : texV1Odd (SiteInduction.curO v) = ((24, 10) : Site) := by decide
  have hOB : texV2 (SiteInduction.curO v) = ((-7, 17) : Site) := by decide
  have hEA : texV1Even (SiteInduction.curE v) = ((17, 7) : Site) := by decide
  have hEB : texV2 (SiteInduction.curE v) = ((-10, 24) : Site) := by decide
  have hod : ((24 : ℤ), (9 : ℤ)) ∈ oddTile v := by
    rw [CorrectedCellsBands.odd_band, hOA, hOB]
    norm_num [Band, allowances, oddSite, probe, CorrectedCellsBands.cross, mulI]
  have hbottom : edge (hWordOf (swapW v) false) (hWordOf (swapW (swapW v)) true)
      (texV1Odd (fracOdd (swapW v))) (texV2 (fracOdd (swapW v))) .hPlus (24, 9) := by
    unfold edge
    decide
  have htop : ¬ edge (hWordOf (swapW v) false) (hWordOf (swapW (swapW v)) true)
      (texV1Odd (fracOdd (swapW v))) (texV2 (fracOdd (swapW v))) .hMinus (24, 9) := by
    unfold edge
    decide
  have hnot : ((-10 : ℤ), (23 : ℤ)) ∉ evenTile v := by
    rw [CorrectedCellsBands.even_band, hEA, hEB]
    norm_num [Band, allowances, oddSite, probe, CorrectedCellsBands.cross, mulI]
  have htmem : ((11 : ℤ), (4 : ℤ)) ∈ evenTile v := by
    rw [CorrectedCellsBands.even_band, hEA, hEB]
    norm_num [Band, allowances, oddSite, probe, CorrectedCellsBands.cross, mulI]
  have htmem' : ((1 : ℤ), (28 : ℤ)) ∈ evenTile v := by
    rw [CorrectedCellsBands.even_band, hEA, hEB]
    norm_num [Band, allowances, oddSite, probe, CorrectedCellsBands.cross, mulI]
  obtain ⟨_, _, hH, hQ, _⟩ :=
    LOppAltZeroPeriodCover.even_period_cover_counterexample D hS hB f hg
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hz]
    exact hH
  · rw [hz]
    exact hQ
  · rw [hyQ, hOdd]
    exact hod
  · rw [hyQ]
    exact hbottom
  · rw [hyQ]
    exact htop
  · rw [hyH, hswap]
    exact hnot
  · rw [ht, hswap]
    exact htmem
  · rw [ht, ht', hswap]
    exact htmem'

/-- On the reflected bottom-donor support, equality with the stem and
first-head constant is equivalent to an equality of registered values. -/
theorem normalized_reflected_bottom_reduction (D : JointData)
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
    let δH := headChartOffset D f v Digit.one 1
    let δQ := rowOneChartOffset u v
    let origin := oppositeOrigin u
    (tEP D f u)[4]? = some (rowOne f u v) ∧
      (aEP D f w)[0]? = some L ∧ (aEP D f w)[2]? = some P ∧
      ∃ contact : Site, ∃ C K : ℤ,
        contact ∈ (H 0).placed ∧ contact ∈ (H 1).placed ∧
        (∀ z ∈ Q.placed, (z ∈ (physicalStem f v).placed ∨ z ∈ (H 0).placed) →
          pieceVal L z - pieceVal P z = C) ∧
        (∀ z ∈ (H 0).placed, z ∈ Q.placed →
          pieceVal (H 0) z - pieceVal Q z -
            (pieceVal (H 0) contact - pieceVal (H 1) contact) = K) ∧
        (∀ x : Site,
          let yH := x + δH
          let yQ := x + δQ
          let t := altD (swapW v) false - yH
          let z := mulI x + origin
          t ∈ evenTile (swapW v) →
          t + texV2 (fracEven (swapW v)) ∈ evenTile (swapW v) →
          yQ ∈ (f (swapW v)).tOdd.dom →
          edge (hWordOf (swapW v) false) (hWordOf (swapW (swapW v)) true)
            (texV1Odd (fracOdd (swapW v))) (texV2 (fracOdd (swapW v))) .hPlus yQ →
          z ∈ (H 1).placed ∧ z ∈ Q.placed ∧
            (pieceVal L z - pieceVal P z = C ↔ pieceVal (H 1) z - pieceVal Q z = K)) := by
  let u := v ++ [Digit.one]
  have hr : (regsAt u).2 = some v := (even_register_exits v).1
  have he4 := (register_entries D f v Digit.one (by decide) v hr).1
  obtain ⟨heL, heP, contact, C, K, hc₀, hc₁, hfirst, hnorm, hanchor⟩ :=
    LOppAltZeroAddedHeadNormalization.normalized_added_head_reduction D f v hv hg
  obtain ⟨_, _, _, htrace⟩ := added_head_reflected_bottom_trace D hS hA hB hAnc f v hv hg
  refine ⟨he4, heL, heP, contact, C, K, hc₀, hc₁, hfirst, hanchor, ?_⟩
  intro x
  dsimp only
  intro ht ht' hyQ hedge
  have h := htrace x ht ht' hyQ hedge
  exact ⟨h.1, h.2.1, hnorm _ h.1 h.2.1⟩

set_option maxHeartbeats 400000 in
/-- At the first word an actual added-head overlap site uses the direct
head support and top donor edge, but not their reflected and bottom
counterparts. -/
theorem first_word_top_counterexample (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (f : Word → JSlice)
    (hg : GoodBelow D f ((([Digit.one] ++ [Digit.one]) ++ [Digit.three]).length)) :
    let v : Word := [Digit.one]
    let u := v ++ [Digit.one]
    let H := head D f u true true 1
    let Q := physicalRow f v
    let x : Site := (2, 20)
    let yH := x + headChartOffset D f v Digit.one 1
    let yQ := x + rowOneChartOffset u v
    let t := altD (swapW v) false - yH
    let z := mulI x + oppositeOrigin u
    W1Odd u = false ∧ z ∈ H.placed ∧ z ∈ Q.placed ∧
      yQ ∈ (f (swapW v)).tOdd.dom ∧
      edge (hWordOf (swapW v) false) (hWordOf (swapW (swapW v)) true)
        (texV1Odd (fracOdd (swapW v))) (texV2 (fracOdd (swapW v))) .hMinus yQ ∧
      ¬ edge (hWordOf (swapW v) false) (hWordOf (swapW (swapW v)) true)
        (texV1Odd (fracOdd (swapW v))) (texV2 (fracOdd (swapW v))) .hPlus yQ ∧
      t ∉ evenTile (swapW v) ∧ yH ∈ evenTile (swapW v) ∧
      yH + texV2 (fracEven (swapW v)) ∈ evenTile (swapW v) := by
  let v : Word := [Digit.one]
  let u := v ++ [Digit.one]
  let x : Site := (2, 20)
  have hvlen : v.length < (((v ++ [Digit.one]) ++ [Digit.three]).length) := by simp [v]
  have hswap : swapW v = v := by decide
  have hOdd : (f (swapW v)).tOdd.dom = oddTile v := by
    rw [hswap, (WeakStepAssembly.slice_domains D f v (hg v hvlen).1).1, hS]
    rfl
  have hoff : (head D f u true true 1).off = ((-3 : ℤ), (15 : ℤ)) := by
    rw [(LOppAltZeroActualInterface.interface_frames D f v).1]
    decide
  have hδH : headChartOffset D f v Digit.one 1 = ((0 : ℤ), (-20 : ℤ)) := by
    unfold headChartOffset
    rw [hoff]
    decide
  have hδQ : rowOneChartOffset u v = ((4 : ℤ), (-10 : ℤ)) := by decide
  have hz : mulI x + oppositeOrigin u = ((4 : ℤ), (19 : ℤ)) := by decide
  have hyH : x + headChartOffset D f v Digit.one 1 = ((2 : ℤ), (0 : ℤ)) := by rw [hδH]; decide
  have hyQ : x + rowOneChartOffset u v = ((6 : ℤ), (10 : ℤ)) := by rw [hδQ]; decide
  have ht : altD (swapW v) false - (x + headChartOffset D f v Digit.one 1) =
      ((5 : ℤ), (13 : ℤ)) := by rw [hswap, hyH]; decide
  have hyH' : ((2 : ℤ), (0 : ℤ)) + texV2 (fracEven (swapW v)) =
      ((-2 : ℤ), (10 : ℤ)) := by rw [hswap]; decide
  have hOA : texV1Odd (SiteInduction.curO v) = ((10, 4) : Site) := by decide
  have hOB : texV2 (SiteInduction.curO v) = ((-3, 7) : Site) := by decide
  have hEA : texV1Even (SiteInduction.curE v) = ((7, 3) : Site) := by decide
  have hEB : texV2 (SiteInduction.curE v) = ((-4, 10) : Site) := by decide
  have hod : ((6 : ℤ), (10 : ℤ)) ∈ oddTile v := by
    rw [CorrectedCellsBands.odd_band, hOA, hOB]
    norm_num [Band, allowances, oddSite, probe, CorrectedCellsBands.cross, mulI]
  have htop : edge (hWordOf (swapW v) false) (hWordOf (swapW (swapW v)) true)
      (texV1Odd (fracOdd (swapW v))) (texV2 (fracOdd (swapW v))) .hMinus (6, 10) := by
    unfold edge
    decide
  have hbottom : ¬ edge (hWordOf (swapW v) false) (hWordOf (swapW (swapW v)) true)
      (texV1Odd (fracOdd (swapW v))) (texV2 (fracOdd (swapW v))) .hPlus (6, 10) := by
    unfold edge
    decide
  have hnot : ((5 : ℤ), (13 : ℤ)) ∉ evenTile v := by
    rw [CorrectedCellsBands.even_band, hEA, hEB]
    norm_num [Band, allowances, oddSite, probe, CorrectedCellsBands.cross, mulI]
  have hmem : ((2 : ℤ), (0 : ℤ)) ∈ evenTile v := by
    rw [CorrectedCellsBands.even_band, hEA, hEB]
    norm_num [Band, allowances, oddSite, probe, CorrectedCellsBands.cross, mulI]
  have hmem' : ((-2 : ℤ), (10 : ℤ)) ∈ evenTile v := by
    rw [CorrectedCellsBands.even_band, hEA, hEB]
    norm_num [Band, allowances, oddSite, probe, CorrectedCellsBands.cross, mulI]
  obtain ⟨_, _, hH, hQ, _⟩ :=
    LOppAltZeroPeriodCover.period_cover_counterexample D hS hB f hg
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hz]
    exact hH
  · rw [hz]
    exact hQ
  · rw [hyQ, hOdd]
    exact hod
  · rw [hyQ]
    exact htop
  · rw [hyQ]
    exact hbottom
  · rw [ht, hswap]
    exact hnot
  · rw [hyH, hswap]
    exact hmem
  · rw [hyH, hyH', hswap]
    exact hmem'

end FLatticePaper.Tiles.LOppAltZeroEntryFourBottom
