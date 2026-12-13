import FLatticePaper.Tiles.AlternateBoundaryExteriorSmall
import FLatticePaper.Tiles.CellRealizationRowHull

/-! A literal obstruction to row filling the even alternate boundary piece at word 12. -/
namespace FLatticePaper.Tiles.EvenTwelveRowFillObstruction
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open AlternateBoundaryIntersection CellRealizationRowHull

def domain : Finset GInt :=
  JointFamilyPaper.paperJointData.altBdry (some [Digit.one,Digit.two]) false
def required : Finset GInt := evenBoundaryPiece [Digit.one,Digit.two]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The two required endpoints and the excluded middle site at the actual word 12. -/
theorem literal_vertices :
    ((-4,10) : GInt) ∈ required ∧ ((6,10) : GInt) ∈ required ∧
    ((0,10) : GInt) ∈ domain \ required := by
  decide +kernel

private theorem vertex_cell {T : CellTile} (x y : ℤ) (h : (x,y) ∈ T.vertices) :
    ∃ a b : ℤ, (a,b) ∈ T ∧ x - 1 ≤ a ∧ a ≤ x ∧ y - 1 ≤ b ∧ b ≤ y := by
  obtain ⟨⟨a,b⟩,ha,hcorn⟩ := Finset.mem_biUnion.mp h
  refine ⟨a,b,ha,?_,?_,?_,?_⟩ <;>
    simp [cellCorners,gOne,gI,Prod.ext_iff] at hcorn <;> omega

/-- Overlap of the two cell rows makes every vertex between these endpoints unavoidable. -/
theorem row_chain_forces_middle {T : CellTile} (hchain : CellRowChain T)
    (hl : ((-4,10) : GInt) ∈ T.vertices) (hr : ((6,10) : GInt) ∈ T.vertices) :
    ((0,10) : GInt) ∈ T.vertices := by
  obtain ⟨a,ya,ha,haL,haR,haY,haY'⟩ := vertex_cell (-4) 10 hl
  obtain ⟨b,yb,hb,hbL,hbR,hbY,hbY'⟩ := vertex_cell 6 10 hr
  have a0 : a ≤ 0 := by omega
  have b0 : 0 ≤ b := by omega
  have ya' : ya = 9 ∨ ya = 10 := by omega
  have yb' : yb = 9 ∨ yb = 10 := by omega
  have put9 : ((0,9) : GInt) ∈ T → ((0,10) : GInt) ∈ T.vertices := by
    intro h
    refine Finset.mem_biUnion.mpr ⟨(0,9),h,?_⟩
    simp [cellCorners,gOne,gI]
  have put10 : ((0,10) : GInt) ∈ T → ((0,10) : GInt) ∈ T.vertices := by
    intro h
    exact Finset.mem_biUnion.mpr ⟨(0,10),h,by simp [cellCorners]⟩
  rcases ya' with rfl | rfl <;> rcases yb' with rfl | rfl
  · exact put9 (hchain.1 9 a 0 b ha hb a0 b0)
  · obtain ⟨t,ht9,ht10⟩ := hchain.2.1 9 ⟨a,ha⟩ ⟨b,hb⟩
    by_cases ht : 0 ≤ t
    · exact put9 (hchain.1 9 a 0 t ha ht9 a0 ht)
    · exact put10 (hchain.1 10 t 0 b ht10 hb (by omega) b0)
  · obtain ⟨t,ht9,ht10⟩ := hchain.2.1 9 ⟨b,hb⟩ ⟨a,ha⟩
    by_cases ht : 0 ≤ t
    · exact put10 (hchain.1 10 a 0 t ha ht10 a0 ht)
    · exact put9 (hchain.1 9 t 0 b ht9 hb (by omega) b0)
  · exact put10 (hchain.1 10 a 0 b ha hb a0 b0)

/-- No connected exact cover at word 12 satisfies the row-fill added-cell premise. -/
theorem no_allowed_row_fill (C : CellTile) (hconn : EdgeConnected C)
    (hC : C.vertices ∩ domain = required) :
    ¬ (∀ c ∈ rowHull C, c ∉ C → Disjoint (cellCorners c) (domain \ required)) := by
  intro hfill
  have hlC : ((-4,10) : GInt) ∈ C.vertices :=
    (Finset.mem_inter.mp (hC.symm ▸ literal_vertices.1)).1
  obtain ⟨c,hc,_⟩ := Finset.mem_biUnion.mp hlC
  have heq := (simple_realization_of_row_fill ⟨c,hc⟩ hconn hC hfill).2
  have hl : ((-4,10) : GInt) ∈ (rowHull C).vertices :=
    (Finset.mem_inter.mp (heq.symm ▸ literal_vertices.1)).1
  have hr : ((6,10) : GInt) ∈ (rowHull C).vertices :=
    (Finset.mem_inter.mp (heq.symm ▸ literal_vertices.2.1)).1
  have hm := row_chain_forces_middle (rowHull_rowChain hconn) hl hr
  have hx := Finset.mem_sdiff.mp literal_vertices.2.2
  exact hx.2 (heq ▸ Finset.mem_inter.mpr ⟨hm,hx.1⟩)

/-- The published simple exterior witness exists, but no connected cover has safe row fill. -/
theorem witness_and_obstruction :
    (∃ C : CellTile, IsSimpleTile C ∧ C.vertices ∩ domain = required) ∧
    (∀ C : CellTile, EdgeConnected C → C.vertices ∩ domain = required →
      ¬ (∀ c ∈ rowHull C, c ∉ C → Disjoint (cellCorners c) (domain \ required))) := by
  exact ⟨AlternateBoundaryExteriorSmall.even_twelve,no_allowed_row_fill⟩

end FLatticePaper.Tiles.EvenTwelveRowFillObstruction
