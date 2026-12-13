import FLatticePaper.Tiles.LOppAltZeroStemHeadFrame
import FLatticePaper.Tiles.CorrectedCellRotation

/-! # The added-head and row charts

The actual placed intersection is expressed in the two rotated charts used
for the alternate head and the standard donor. -/

namespace FLatticePaper.Tiles.LOppAltZeroEntryFourCharts

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt
open TileStepAssembly LCorrecProps CorrectedHeadHeights
open LOppAltZeroStemHeadFrame LOppAltZeroHeadTrace LOppAltZeroRegister

/-- Membership in the placed added head is exactly membership in the rotated
alternate even tile at its head-chart coordinate. -/
theorem head_one_chart_domain_iff (D : JointData) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (x : Site) :
    let u := v ++ [Digit.one]
    let H := head D f u true true 1
    let y := x + headChartOffset D f v Digit.one 1
    let z := mulI x + oppositeOrigin u
    z ∈ H.placed ↔ y ∈ altEvenT (swapW v) := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let H := head D f u true true 1
  let y := x + headChartOffset D f v Digit.one 1
  let z := mulI x + oppositeOrigin u
  have hv : v.length < w.length := by simp [u, w]
  obtain ⟨_, _, tile, _⟩ := (hg v hv).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, had, _⟩ := tile
  have hAlt : (f v).aOdd.dom = altOddT v := had.trans (hB v).1
  have hodo : H.odo = (f v).aOdd := head_odo D f v Digit.one (by decide) 1
  have hc : mulI y + (altCf v true).1 + H.off = z :=
    head_chart_site D f v Digit.one 1 x
  have hcoord : z - H.off = mulI y + (altCf v true).1 := by
    rw [← hc]
    abel
  change z ∈ H.placed ↔ y ∈ altEvenT (swapW v)
  rw [JointRot.mem_placed]
  rw [hodo, hAlt, hcoord]
  exact ((CorrectedCellRotation.alt_odd v) y).symm

/-- Membership in the physical row-one piece is exactly membership in the
rotated odd donor at its common-chart coordinate. -/
theorem row_one_chart_domain_iff (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (x : Site) :
    let u := v ++ [Digit.one]
    let y := x + rowOneChartOffset u v
    let z := mulI x + oppositeOrigin u
    z ∈ (physicalRow f v).placed ↔ y ∈ (f (swapW v)).tOdd.dom := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let Q := physicalRow f v
  let y := x + rowOneChartOffset u v
  let z := mulI x + oppositeOrigin u
  let c := texV1Even (fracEven v) - ((0 : ℤ), (1 : ℤ))
  have hvlen : v.length < w.length := by simp [u, w]
  have hrlen : (swapW v).length < w.length := by rwa [JointRot.length_swapW]
  have he : (f v).tEven.dom = evenTile v := CorrectedLQFam.tEven_dom D hS f v (hg v hvlen).1
  have ho : (f (swapW v)).tOdd.dom = oddTile (swapW v) := by
    rw [(WeakStepAssembly.slice_domains D f (swapW v) (hg (swapW v) hrlen).1).1, hS]
    rfl
  have hc : mulI y + c + q0Off u .q1Plus + CorrectedLQ.offQ w false = z :=
    row_one_chart_site u v x
  have hcoord : z - Q.off = mulI y + c := by
    dsimp only [Q, physicalRow, stdPiece]
    rw [← hc]
    abel
  change z ∈ Q.placed ↔ y ∈ (f (swapW v)).tOdd.dom
  rw [JointRot.mem_placed]
  change z - Q.off ∈ (f v).tEven.dom ↔ y ∈ (f (swapW v)).tOdd.dom
  rw [he, ho, hcoord]
  exact ((CorrectedCellRotation.even v) y).symm

/-- The head and row retain their separate coordinates in the common
quarter-turn frame. -/
theorem actual_intersection_chart_domains_iff (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (x : Site) :
    let u := v ++ [Digit.one]
    let H := head D f u true true 1
    let Q := physicalRow f v
    let yH := x + headChartOffset D f v Digit.one 1
    let yQ := x + rowOneChartOffset u v
    let z := mulI x + oppositeOrigin u
    z ∈ H.placed ∧ z ∈ Q.placed ↔
      yH ∈ altEvenT (swapW v) ∧ yQ ∈ (f (swapW v)).tOdd.dom := by
  exact and_congr (head_one_chart_domain_iff D hB f v hg x)
    (row_one_chart_domain_iff D hS f v hg x)

end FLatticePaper.Tiles.LOppAltZeroEntryFourCharts
