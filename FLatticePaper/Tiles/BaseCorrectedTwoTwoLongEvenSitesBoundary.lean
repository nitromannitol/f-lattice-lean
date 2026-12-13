import FLatticePaper.Tiles.CorrectedBaseProjection
import FLatticePaper.Tiles.CorrectedBaseHeadPlacement
import FLatticePaper.Tiles.CorrectedBridgeGrid

/-! The exceptional end tests in the same integral coordinates as the corrected polygons. -/

namespace FLatticePaper.Tiles.BaseCorrectedTwoTwoLongEvenSitesBoundary

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open CorrectedRegisterDiagram CorrectedEvenPlacement CorrectedBaseProjection CorrectedBaseHeadPlacement

theorem strip10 (r : Register) (g : Periods) (N : ℕ) (hn : 0<N) (z : Site) (h : Reading r g (1) N z false) (num : r.n=r.d-1) (size : r.M=2*r.d^2-1) :
    CorrectedBaseEnds.strip r.d (copies N true) (z-(start g false+g.b)) ↔ 0 ≤ (r.X-1) ∧ 0 ≤ (r.d-r.X) ∧ 0 ≤ (-r.M-2*r.T+r.Y) ∧ 0 ≤ (2*r.M+2*r.T+2*r.S-r.Y-1) := by
  have read (u : Site) : CorrectedBaseEnds.coords ⟨r.d-1,r.d⟩ u=project ⟨r.n,r.d⟩ u := by simp [project,num]
  have last := (projected_end h hn true).2
  change (((copies N true):ℤ)+1)*r.M=_ at last
  simp only [CorrectedBaseEnds.strip,read,start,Bool.false_eq_true,if_false,map_sub,map_add,h.site,h.v,h.b,←size,last]
  norm_num [ref,twice,project,CorrectedBaseEnds.coords]
  omega

theorem strip11 (r : Register) (g : Periods) (N : ℕ) (hn : 0<N) (z : Site) (h : Reading r g (1) N z false) (num : r.n=r.d-1) (size : r.M=2*r.d^2-1) :
    CorrectedBaseEnds.strip r.d (copies N true) (z-(start g false+g.a+((0,-2):Site))) ↔ 0 ≤ (-r.M+r.d-r.n+r.X-1) ∧ 0 ≤ (r.M+r.n-r.X) ∧ 0 ≤ (-2*r.T+2*r.d+r.Y) ∧ 0 ≤ (r.M+2*r.T+2*r.S-2*r.d-r.Y-1) := by
  have read (u : Site) : CorrectedBaseEnds.coords ⟨r.d-1,r.d⟩ u=project ⟨r.n,r.d⟩ u := by simp [project,num]
  have last := (projected_end h hn true).2
  change (((copies N true):ℤ)+1)*r.M=_ at last
  simp only [CorrectedBaseEnds.strip,read,start,Bool.false_eq_true,if_false,map_sub,map_add,h.site,h.v,h.a,←size,last]
  norm_num [ref,twice,project,CorrectedBaseEnds.coords]
  omega

theorem grids (r : Register) (g : Periods) (N : ℕ) (z : Site) (h : Reading r g (1) N z false)
    (parity : CorrectedCellsBands.oddSite z=false) (pos : 0<CorrectedDomainLattice.scale ⟨r.n,r.d⟩)
    (num : r.n=r.d-1) (turn : r.T=r.d)
    (even : CorrectedPhysicalFaces.EvenPoint (g.bridge false false true)) :
    (z∈CorrectedPureBridges.grid ↔ (0 ≤ (r.X) ∧ 0 ≤ (-r.X) ∧ 0 ≤ (r.Y) ∧ 0 ≤ (-r.Y)) ∨ (0 ≤ (-r.d+r.n+r.X) ∧ 0 ≤ (r.d-r.n-r.X) ∧ 0 ≤ (-2*r.d+r.Y) ∧ 0 ≤ (2*r.d-r.Y)) ∨ (0 ≤ (-r.d+r.X) ∧ 0 ≤ (r.d-r.X) ∧ 0 ≤ (-r.d+r.n+r.Y) ∧ 0 ≤ (r.d-r.n-r.Y)) ∨ (0 ≤ (-r.d-r.n+r.X) ∧ 0 ≤ (r.d+r.n-r.X) ∧ 0 ≤ (2*r.n+r.Y) ∧ 0 ≤ (-2*r.n-r.Y)) ∨ (0 ≤ (-2*r.d+r.X) ∧ 0 ≤ (2*r.d-r.X) ∧ 0 ≤ (-2*r.d+2*r.n+r.Y) ∧ 0 ≤ (2*r.d-2*r.n-r.Y))) ∧
    (z∈shift CorrectedPureBridges.grid (g.bridge false false true) ↔ (0 ≤ (-r.M+2*r.d-r.n+r.X-1) ∧ 0 ≤ (r.M-2*r.d+r.n-r.X+1) ∧ 0 ≤ (-2*r.M-2*r.T-2*r.S+3*r.d-r.n+r.Y) ∧ 0 ≤ (2*r.M+2*r.T+2*r.S-3*r.d+r.n-r.Y)) ∨ (0 ≤ (-r.M+r.d+r.X-1) ∧ 0 ≤ (r.M-r.d-r.X+1) ∧ 0 ≤ (-2*r.M-2*r.T-2*r.S+r.d-r.n+r.Y) ∧ 0 ≤ (2*r.M+2*r.T+2*r.S-r.d+r.n-r.Y)) ∨ (0 ≤ (-r.M+r.d-r.n+r.X-1) ∧ 0 ≤ (r.M-r.d+r.n-r.X+1) ∧ 0 ≤ (-2*r.M-2*r.T-2*r.S+2*r.d+r.Y) ∧ 0 ≤ (2*r.M+2*r.T+2*r.S-2*r.d-r.Y)) ∨ (0 ≤ (-r.M+r.d-2*r.n+r.X-1) ∧ 0 ≤ (r.M-r.d+2*r.n-r.X+1) ∧ 0 ≤ (-2*r.M-2*r.T-2*r.S+3*r.d+r.n+r.Y) ∧ 0 ≤ (2*r.M+2*r.T+2*r.S-3*r.d-r.n-r.Y)) ∨ (0 ≤ (-r.M-r.n+r.X-1) ∧ 0 ≤ (r.M+r.n-r.X+1) ∧ 0 ≤ (-2*r.M-2*r.T-2*r.S+r.d+r.n+r.Y) ∧ 0 ≤ (2*r.M+2*r.T+2*r.S-r.d-r.n-r.Y))) := by
  have inj (t : Site) : z=t ↔ project ⟨r.n,r.d⟩ z=project ⟨r.n,r.d⟩ t := (faithful pos).eq_iff.symm
  have low := CorrectedBridgeGrid.even_sites z 0 parity (by decide)
  simp only [AltRotStep.shift_zero,zero_add] at low
  have high := CorrectedBridgeGrid.even_sites z (g.bridge false false true) parity even
  constructor
  · rw [low]
    simp only [inj,h.site]
    repeat' apply or_congr
    all_goals norm_num [ref,twice,project,CorrectedBaseEnds.coords,Prod.ext_iff]; omega
  · rw [high]
    simp only [inj,h.site,Periods.bridge,Periods.center,Bool.false_eq_true,if_false,if_true,add_zero,
      sub_zero,map_add,map_sub,h.a,h.b,h.fullV,h.u,h.v]
    repeat' apply or_congr
    all_goals norm_num [ref,twice,project,CorrectedBaseEnds.coords,Prod.ext_iff]; omega

end FLatticePaper.Tiles.BaseCorrectedTwoTwoLongEvenSitesBoundary
