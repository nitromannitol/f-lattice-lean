import FLatticePaper.Tiles.CorrectedBaseProjection
import FLatticePaper.Tiles.CorrectedBaseHeadPlacement
import FLatticePaper.Tiles.CorrectedPureBridges

/-! The exceptional end tests in the same integral coordinates as the corrected polygons. -/

namespace FLatticePaper.Tiles.BaseCorrectedThreeTwoLongOddSitesBoundary

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open CorrectedRegisterDiagram CorrectedEvenPlacement CorrectedBaseProjection CorrectedBaseHeadPlacement

theorem ends (r : Register) (g : Periods) (N : ℕ) (hn : 0<N) (z : Site) (h : Reading r g (1) N z true) (pos : 0<CorrectedDomainLattice.scale ⟨r.n,r.d⟩) :
    holes g false (copies N true) z ↔ (0 ≤ (r.T+r.n-r.X) ∨ 0 ≤ (-r.T-r.n+r.X-2) ∨ 0 ≤ (2*r.T-r.d-r.n-r.Y) ∨ 0 ≤ (-2*r.T+r.d+r.n+r.Y-2)) ∧ (0 ≤ (2*r.T+r.d+r.n-2*r.X+1) ∨ 0 ≤ (-2*r.T-r.d-r.n+2*r.X-3) ∨ 0 ≤ (2*r.T-r.n-r.Y) ∨ 0 ≤ (-2*r.T+r.n+r.Y-2)) ∧ (0 ≤ (2*r.T-r.d-r.n-2*r.X+1) ∨ 0 ≤ (-2*r.T+r.d+r.n+2*r.X-3) ∨ 0 ≤ (r.M+2*r.T+2*r.S+r.n-r.Y) ∨ 0 ≤ (-r.M-2*r.T-2*r.S-r.n+r.Y-2)) ∧ (0 ≤ (r.T-r.n-r.X) ∨ 0 ≤ (-r.T+r.n+r.X-2) ∨ 0 ≤ (r.M+2*r.T+2*r.S+r.d+r.n-r.Y) ∨ 0 ≤ (-r.M-2*r.T-2*r.S-r.d-r.n+r.Y-2)) := by
  have different (u : Site) : z≠u ↔ project ⟨r.n,r.d⟩ z≠project ⟨r.n,r.d⟩ u := not_congr (faithful pos).eq_iff.symm
  have last := (projected_end h hn true).1
  change project ⟨r.n,r.d⟩ (((copies N true):ℤ) • g.b)=_ at last
  unfold holes
  simp only [different]
  simp only [lower,upper,start,Bool.false_eq_true,if_false,map_add,last,h.site,h.b,h.u,h.v]
  norm_num [ref,twice,project,CorrectedBaseEnds.coords,Prod.ext_iff]
  omega

end FLatticePaper.Tiles.BaseCorrectedThreeTwoLongOddSitesBoundary
