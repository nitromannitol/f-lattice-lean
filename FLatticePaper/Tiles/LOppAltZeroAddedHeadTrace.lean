import FLatticePaper.Tiles.LOppAltZeroAddedHeadNormalization

/-! # A placed trace for the added exit-one head

On the named alternate-bottom and registered-top supports, the actual
added-head comparison has an explicit common-chart value formula. -/

namespace FLatticePaper.Tiles.LOppAltZeroAddedHeadTrace

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly LCorrecProps SiteStrings CorrectedHeadColumn CorrectedHeadHeights
open LOppAltZeroStemHeadFrame LOppAltZeroHeadTrace LOppAltZeroRegister

/-- On the actual alternate-bottom and registered-top supports, the
added-head and opposite entries have this common-chart difference. -/
theorem added_head_registered_trace (D : JointData)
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
    let α := ((fracOdd (swapW v)).num, -(fracOdd (swapW v)).den)
    (aEP D f w)[0]? = some L ∧ (aEP D f w)[2]? = some P ∧
      ∃ C : ℤ, ∀ x : Site,
        let yH := x + δH
        let yQ := x + δQ
        let z := mulI x + origin
        yH ∈ evenTile (swapW v) →
        yH + texV2 (fracEven (swapW v)) ∈ evenTile (swapW v) →
        yQ ∈ (f (swapW v)).tOdd.dom →
        MixedCompatEdges.edge (hWordOf (swapW v) false) (hWordOf (swapW (swapW v)) true)
          (texV1Odd (fracOdd (swapW v))) (texV2 (fracOdd (swapW v))) .hMinus yQ →
        z ∈ H.placed ∧ z ∈ Q.placed ∧
          pieceVal L z - pieceVal P z = h0 yH - h0 yQ - dotS (altCf v true).2 yH -
            dotS α yQ + dotS H.aff z - dotS Q.aff z + C := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let H := head D f u true true 1
  let L := outer f u true true
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let Q := physicalRow f v
  let δH := headChartOffset D f v Digit.one 1
  let δQ := rowOneChartOffset u v
  let origin := oppositeOrigin u
  let α : Site := ((fracOdd (swapW v)).num, -(fracOdd (swapW v)).den)
  have hu : u.length < w.length := by simp [w]
  have hdef : EvenLDefined u := ⟨v, Digit.one, 0, by decide, by simp [u]⟩
  have hstrip : stripTrailing Digit.three u = u := by simp [u, JointRot.stripTrailing_snoc]
  have hpre : ¬ IsBase (stripTrailing Digit.three u) := by
    rw [hstrip]
    exact CorrectedLDisjoint.not_base_snoc v Digit.one hv
  obtain ⟨heL, heP, _, _⟩ := stem_head_row_comparison D f v hv hg
  have hr : (regsAt u).2 = some v := (LOppAltZeroRegister.even_register_exits v).1
  obtain ⟨_, CP, hP⟩ := row_one_top_trace D hS hA f v Digit.one (by decide) hv v hr hg
  obtain ⟨CH, hH⟩ := placed_bottom_traces D hS hA hB hAnc f v Digit.one (by decide) hg
  have hi : 1 < 2 * (trailingCount Digit.three u + 1) - if true then 0 else 1 := by
    simp [u, JointRot.trailingCount_snoc]
  obtain ⟨bH, hbH⟩ := CorrectedBaseHeads.on_head D f u true true 1 hdef hpre (hg u hu).1 hi
  refine ⟨heL, heP, CH - CP + bH, ?_⟩
  intro x
  dsimp only
  intro hyH hyH' hyQ hedge
  let yH := x + δH
  let yQ := x + δQ
  let z := mulI x + origin
  have hh := hH (⟨1, by decide⟩ : Fin 2) x hyH hyH'
  have hp := hP x hyQ hedge
  have hzH : z ∈ H.placed := hh.1
  have hzQ : z ∈ Q.placed := hp.1
  have hrL := hbH z hzH
  refine ⟨hzH, hzQ, ?_⟩
  have hhval : pieceVal H z - h0 x =
      h0 yH - h0 x - dotS (altCf v true).2 yH + dotS H.aff z + CH := hh.2.1
  have hpval : pieceVal P z - h0 x =
      dotS α yQ + h0 yQ - h0 x + dotS Q.aff z + CP := hp.2
  linarith only [hhval, hpval, hrL]

/-- The reflected alternate-bottom support gives the corresponding exact
placed comparison, with its half-turn correction retained. -/
theorem added_head_reflected_registered_trace (D : JointData)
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
    let α := ((fracOdd (swapW v)).num, -(fracOdd (swapW v)).den)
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
          (texV1Odd (fracOdd (swapW v))) (texV2 (fracOdd (swapW v))) .hMinus yQ →
        z ∈ H.placed ∧ z ∈ Q.placed ∧
          2 * (pieceVal L z - pieceVal P z) =
            2 * (h0 yH - h0 yQ - dotS (altCf v true).2 yH - dotS α yQ +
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
  let α : Site := ((fracOdd (swapW v)).num, -(fracOdd (swapW v)).den)
  have hu : u.length < w.length := by simp [w]
  have hdef : EvenLDefined u := ⟨v, Digit.one, 0, by decide, by simp [u]⟩
  have hstrip : stripTrailing Digit.three u = u := by simp [u, JointRot.stripTrailing_snoc]
  have hpre : ¬ IsBase (stripTrailing Digit.three u) := by
    rw [hstrip]
    exact CorrectedLDisjoint.not_base_snoc v Digit.one hv
  obtain ⟨heL, heP, _, _⟩ := stem_head_row_comparison D f v hv hg
  have hr : (regsAt u).2 = some v := (LOppAltZeroRegister.even_register_exits v).1
  obtain ⟨_, CP, hP⟩ := row_one_top_trace D hS hA f v Digit.one (by decide) hv v hr hg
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
      dotS α yQ + h0 yQ - h0 x + dotS Q.aff z + CP := hp.2
  linarith only [hhval, hpval, hrL]

end FLatticePaper.Tiles.LOppAltZeroAddedHeadTrace
