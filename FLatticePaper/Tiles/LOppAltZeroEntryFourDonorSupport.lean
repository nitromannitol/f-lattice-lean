import FLatticePaper.Tiles.LOppAltZeroEntryFourCharts
import FLatticePaper.Tiles.OverlapSides

/-! # The signed donor overlap at the added head

The first-period overlap of the selected even copy is the signed
second-period overlap of its rotated odd donor. The latter lies on the
corresponding horizontal donor edge. -/

namespace FLatticePaper.Tiles.LOppAltZeroEntryFourDonorSupport

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction SurgicalWeak SurgicalDict
open TileStepAssembly LCorrecProps SiteStrings StandardBoundary HBottom MixedCompatEdges
open LOppAltZeroHeadTrace LOppAltZeroRegister LOppAltZeroStemHeadFrame

/-- The signed second-period overlaps of an odd standard tile lie on its
bottom and top boundary walks, respectively. -/
theorem odd_horizontal_edges_of_overlap (w : Word) (y : Site) (hy : y ∈ oddTile w) :
    (y + texV2 (fracOdd w) ∈ oddTile w →
      edge (hWordOf w false) (hWordOf (swapW w) true)
        (texV1Odd (fracOdd w)) (texV2 (fracOdd w)) .hPlus y) ∧
    (y - texV2 (fracOdd w) ∈ oddTile w →
      edge (hWordOf w false) (hWordOf (swapW w) true)
        (texV1Odd (fracOdd w)) (texV2 (fracOdd w)) .hMinus y) := by
  have hword : oddBottom w = gH (hWordOf w false) := RegisterLink.oddBottom_eq_gH w
  have hX : F2Word.sum (oddBottom w) + ((0 : ℤ), (1 : ℤ)) = texV1Odd (fracOdd w) := by
    simpa [almostV₁, gI] using StandardBoundary.sum_oddBottom w
  have hY : F2Word.sum (oddRight w) - ((1 : ℤ), (0 : ℤ)) = texV2 (fracOdd w) := by
    simpa [almostV₂, gOne] using StandardBoundary.sum_oddRight w
  have hcenter : F2Word.sum (oddBottom w) + F2Word.sum (oddRight w) =
      texV1Odd (fracOdd w) + texV2 (fracOdd w) + ((1 : ℤ), (-1 : ℤ)) := by
    rw [← hX, ← hY]
    apply Prod.ext <;> simp <;> omega
  constructor
  · intro hs
    have h := OverlapSides.odd_bottom_of_overlap w y hy (by simpa only [sub_neg_eq_add] using hs)
    rw [hword] at h
    change y ∈ F2Word.walk 0 (gH (hWordOf w false))
    exact h
  · intro hs
    have h := OverlapSides.odd_top_of_overlap w y hy (by simpa only [sub_eq_add_neg] using hs)
    rw [hcenter, hword] at h
    change texV1Odd (fracOdd w) + texV2 (fracOdd w) + ((1 : ℤ), (-1 : ℤ)) - y ∈
      F2Word.walk 0 (gH (hWordOf w false))
    exact h

/-- The donor's rotated second period is the negative first period of the
selected even register. -/
theorem donor_period_rotation (v : Word) :
    mulI (texV2 (fracOdd (swapW v))) = -vQ1 (v ++ [Digit.one]) := by
  have haxes := JointRot.vecs_swapW v
  have hsum : texV2 (fracOdd (swapW v)) = vP2 (swapW v) + vQ2 (swapW v) := by
    apply Prod.ext <;> simp [fracOdd, vP2, vQ2, Parents.current, Parents.combine, texV2] <;> ring
  rw [hsum, haxes.2.1, haxes.2.2.2.1]
  apply Prod.ext <;>
    simp [mulI, vQ1, parentsAt_append_singleton, Parents.step, Parents.current,
      Parents.combine, texV1Even]
  all_goals ring

/-- The forward second-period membership of the rotated odd donor is
exactly the backward first-period membership of the physical row. -/
theorem donor_plus_period_iff (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (x : Site) :
    let u := v ++ [Digit.one]
    let y := x + rowOneChartOffset u v
    let z := mulI x + oppositeOrigin u
    y + texV2 (fracOdd (swapW v)) ∈ (f (swapW v)).tOdd.dom ↔
      z - vQ1 u ∈ (physicalRow f v).placed := by
  let u := v ++ [Digit.one]
  let t := texV2 (fracOdd (swapW v))
  let y := x + rowOneChartOffset u v
  let z := mulI x + oppositeOrigin u
  have h := LOppAltZeroEntryFourCharts.row_one_chart_domain_iff D hS f v hg (x + t)
  change mulI (x + t) + oppositeOrigin u ∈ (physicalRow f v).placed ↔
    (x + t) + rowOneChartOffset u v ∈ (f (swapW v)).tOdd.dom at h
  have ey : (x + t) + rowOneChartOffset u v = y + t := by dsimp [y]; abel
  have ez : mulI (x + t) + oppositeOrigin u = z - vQ1 u := by
    have hp := donor_period_rotation v
    dsimp [z]
    rw [show mulI (x + t) = mulI x + mulI t by
      apply Prod.ext <;> simp [mulI]
      all_goals ring]
    rw [hp]
    abel
  rw [ey, ez] at h
  exact h.symm

/-- The backward second-period membership of the rotated odd donor is
exactly the forward first-period membership of the physical row. -/
theorem donor_minus_period_iff (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (x : Site) :
    let u := v ++ [Digit.one]
    let y := x + rowOneChartOffset u v
    let z := mulI x + oppositeOrigin u
    y - texV2 (fracOdd (swapW v)) ∈ (f (swapW v)).tOdd.dom ↔
      z + vQ1 u ∈ (physicalRow f v).placed := by
  let u := v ++ [Digit.one]
  let t := texV2 (fracOdd (swapW v))
  let y := x + rowOneChartOffset u v
  let z := mulI x + oppositeOrigin u
  have h := LOppAltZeroEntryFourCharts.row_one_chart_domain_iff D hS f v hg (x - t)
  change mulI (x - t) + oppositeOrigin u ∈ (physicalRow f v).placed ↔
    (x - t) + rowOneChartOffset u v ∈ (f (swapW v)).tOdd.dom at h
  have ey : (x - t) + rowOneChartOffset u v = y - t := by dsimp [y]; abel
  have ez : mulI (x - t) + oppositeOrigin u = z + vQ1 u := by
    have hp := donor_period_rotation v
    dsimp [z]
    rw [show mulI (x - t) = mulI x - mulI t by
      apply Prod.ext <;> simp [mulI]
      all_goals ring]
    rw [hp]
    abel
  rw [ey, ez] at h
  exact h.symm

/-- The phase-selected donor period overlap is equivalent to the
corresponding physical first-period overlap of entry 4. -/
theorem signed_donor_period_iff (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (x : Site) :
    let u := v ++ [Digit.one]
    let y := x + rowOneChartOffset u v
    let z := mulI x + oppositeOrigin u
    (if W1Odd u then y + texV2 (fracOdd (swapW v)) ∈ (f (swapW v)).tOdd.dom
      else y - texV2 (fracOdd (swapW v)) ∈ (f (swapW v)).tOdd.dom) ↔
      (if W1Odd u then z - vQ1 u ∈ (physicalRow f v).placed
      else z + vQ1 u ∈ (physicalRow f v).placed) := by
  cases h : W1Odd (v ++ [Digit.one])
  · simpa only [h, Bool.false_eq_true, if_false] using donor_minus_period_iff D hS f v hg x
  · simpa only [h, if_true] using donor_plus_period_iff D hS f v hg x

/-- The phase-selected physical first-period overlap supplies the exact
rotated donor membership and the appropriate horizontal edge. -/
theorem signed_row_overlap_donor_edge (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (x : Site) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let y := x + rowOneChartOffset u v
    let z := mulI x + oppositeOrigin u
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    (tEP D f u)[4]? = some (rowOne f u v) ∧ (aEP D f w)[2]? = some P ∧
      (z ∈ (physicalRow f v).placed →
        (if W1Odd u then z - vQ1 u ∈ (physicalRow f v).placed
          else z + vQ1 u ∈ (physicalRow f v).placed) →
        y ∈ (f (swapW v)).tOdd.dom ∧
          edge (hWordOf (swapW v) false) (hWordOf (swapW (swapW v)) true)
            (texV1Odd (fracOdd (swapW v))) (texV2 (fracOdd (swapW v)))
            (if W1Odd u then .hPlus else .hMinus) y) := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let y := x + rowOneChartOffset u v
  let z := mulI x + oppositeOrigin u
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  have hrlen : (swapW v).length < w.length := by
    rw [JointRot.length_swapW]
    simp [u, w]
  have ho : (f (swapW v)).tOdd.dom = oddTile (swapW v) := by
    rw [(WeakStepAssembly.slice_domains D f (swapW v) (hg (swapW v) hrlen).1).1, hS]
    rfl
  have hr : (regsAt u).2 = some v := (even_register_exits v).1
  have he4 := (register_entries D f v Digit.one (by decide) v hr).1
  obtain ⟨he2, _, _⟩ := row_one_placed D f v Digit.one (by decide) hv v hr hg
  refine ⟨he4, he2, ?_⟩
  intro hz hperiod
  have hy : y ∈ (f (swapW v)).tOdd.dom :=
    (LOppAltZeroEntryFourCharts.row_one_chart_domain_iff D hS f v hg x).1 hz
  have hy' : y ∈ oddTile (swapW v) := by rwa [← ho]
  have hs := (signed_donor_period_iff D hS f v hg x).2 hperiod
  change (if W1Odd u then y + texV2 (fracOdd (swapW v)) ∈ (f (swapW v)).tOdd.dom
    else y - texV2 (fracOdd (swapW v)) ∈ (f (swapW v)).tOdd.dom) at hs
  refine ⟨hy, ?_⟩
  cases h : W1Odd u
  · have hyshift : y - texV2 (fracOdd (swapW v)) ∈ oddTile (swapW v) := by
      simp only [h, Bool.false_eq_true, if_false] at hs
      rwa [← ho]
    simpa only [h, Bool.false_eq_true, if_false] using
      (odd_horizontal_edges_of_overlap (swapW v) y hy').2 hyshift
  · have hyshift : y + texV2 (fracOdd (swapW v)) ∈ oddTile (swapW v) := by
      simp only [h, if_true] at hs
      rwa [← ho]
    simpa only [h, if_true] using (odd_horizontal_edges_of_overlap (swapW v) y hy').1 hyshift

end FLatticePaper.Tiles.LOppAltZeroEntryFourDonorSupport
