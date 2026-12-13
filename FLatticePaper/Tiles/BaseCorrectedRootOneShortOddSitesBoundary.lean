import FLatticePaper.Tiles.CorrectedBaseProjection
import FLatticePaper.Tiles.CorrectedBaseHeadPlacement
import FLatticePaper.Tiles.CorrectedPureBridges

/-! The exceptional end tests in the same integral coordinates as the corrected polygons. -/

namespace FLatticePaper.Tiles.BaseCorrectedRootOneShortOddSitesBoundary

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open CorrectedRegisterDiagram CorrectedEvenPlacement CorrectedBaseProjection CorrectedBaseHeadPlacement

theorem strip10 (r : Register) (g : Periods) (N : ℕ) (hn : 0<N) (z : Site) (h : Reading r g (-1) N z true) (num : r.n=r.d-1) (size : r.M=2*r.d^2-1) :
    CorrectedBaseEnds.strip r.d (copies N false) (z-(start g true+g.b)) ↔ 0 ≤ (-2*r.T+r.d+r.n+2*r.X) ∧ 0 ≤ (2*r.T+r.d-r.n-2*r.X-2) ∧ 0 ≤ (-2*r.M-r.n+r.Y+1) ∧ 0 ≤ (2*r.M+2*r.S+r.n-r.Y-2) := by
  have read (u : Site) : CorrectedBaseEnds.coords ⟨r.d-1,r.d⟩ u=project ⟨r.n,r.d⟩ u := by simp [project,num]
  have last := (projected_end h hn false).2
  change (((copies N false):ℤ)+1)*r.M=_ at last
  simp only [CorrectedBaseEnds.strip,read,start,if_true,map_sub,map_add,h.site,h.b,h.u,←size,last]
  norm_num [ref,twice,project,CorrectedBaseEnds.coords]
  omega

theorem strip11 (r : Register) (g : Periods) (N : ℕ) (hn : 0<N) (z : Site) (h : Reading r g (-1) N z true) (num : r.n=r.d-1) (size : r.M=2*r.d^2-1) :
    CorrectedBaseEnds.strip r.d (copies N false) (z-(start g true+g.a+((0,-2):Site))) ↔ 0 ≤ (-2*r.M-2*r.T+3*r.d-r.n+2*r.X) ∧ 0 ≤ (2*r.M+2*r.T-r.d+r.n-2*r.X-2) ∧ 0 ≤ (-r.M+2*r.d-r.n+r.Y+1) ∧ 0 ≤ (r.M+2*r.S-2*r.d+r.n-r.Y-2) := by
  have read (u : Site) : CorrectedBaseEnds.coords ⟨r.d-1,r.d⟩ u=project ⟨r.n,r.d⟩ u := by simp [project,num]
  have last := (projected_end h hn false).2
  change (((copies N false):ℤ)+1)*r.M=_ at last
  simp only [CorrectedBaseEnds.strip,read,start,if_true,map_sub,map_add,h.site,h.b,h.u,h.a,←size,last]
  norm_num [ref,twice,project,CorrectedBaseEnds.coords]
  omega

end FLatticePaper.Tiles.BaseCorrectedRootOneShortOddSitesBoundary
