import FLatticePaper.Tiles.BaseCorrectedTwoTwoLongEvenSites
import FLatticePaper.Tiles.CorrectedBaseArithmetic
import FLatticePaper.Tiles.CorrectedBoundaryPoints

/-! Realization of every scale, lattice-gap and corner hypothesis of the base comparison. -/

namespace FLatticePaper.Tiles.BaseCorrectedTwoTwoLongEvenSitesFrame

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open CorrectedRegisterDiagram CorrectedDomainLattice CorrectedRegisterWords CorrectedBaseArithmetic
open CorrectedBoundaryLattice CorrectedBoundaryPoints
private abbrev Hypotheses := FLatticePaper.Tiles.BaseCorrectedTwoTwoLongEvenSites.Frame

private theorem corner_coordinates (r : Register) :
    ((r.X,r.Y)-nearCorner r true 0 : Site).1=(r.X) ∧
    ((r.X,r.Y)-nearCorner r true 0 : Site).2=(r.Y) ∧
    ((r.X,r.Y)-nearCorner r true 1 : Site).1=(-r.M+r.X-1) ∧
    ((r.X,r.Y)-nearCorner r true 1 : Site).2=(-2*r.M-2*r.T-2*r.S+r.Y) ∧
    ((r.X,r.Y)-nearCorner r true 6 : Site).1=(r.X-1) ∧
    ((r.X,r.Y)-nearCorner r true 6 : Site).2=(-2*r.M-2*r.T-2*r.S+r.Y) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [nearCorner,center,top,a,b,u,v,run,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  all_goals omega

private theorem frame (r : Register) (base : Two r false)
    (physical : Data r (1))
    : Hypotheses r := by
  obtain ⟨size,num,nextDen,nextNum,turn,width,period,odd,scale⟩ := base
  change r.f=1 at nextDen
  change r.g=1 at nextNum
  change r.T=r.d at turn
  have hm : 0≤r.M := by omega
  obtain ⟨x0,y0,x1,y1,x6,y6⟩ := corner_coordinates r
  constructor
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · have H := local_points physical size scale turn true 0
    change allowed r.d ((r.X,r.Y)-nearCorner r true 0 : Site).1 ((r.X,r.Y)-nearCorner r true 0 : Site).2 at H
    rwa [x0,y0] at H
  · have H := local_points physical size scale turn true 1
    change allowed r.d ((r.X,r.Y)-nearCorner r true 1 : Site).1 ((r.X,r.Y)-nearCorner r true 1 : Site).2 at H
    rwa [x1,y1] at H
  · have H := local_points physical size scale turn true 6
    change allowed r.d ((r.X,r.Y)-nearCorner r true 6 : Site).1 ((r.X,r.Y)-nearCorner r true 6 : Site).2 at H
    rwa [x6,y6] at H

/-- All the stated arithmetic hypotheses hold at every physical even representative of this run. -/
theorem at_word (j N : ℕ) (hn : 0<N) (z : Site) (hz : (z.1+z.2)%2=0) :
    let w := List.replicate j Digit.two
    let P := parentsAt w
    Hypotheses (register P false N (chart (P.current .odd) z)) := by
  intro w P
  let Z := chart (P.current .odd) z
  let r := register P false N Z
  have prev : -P.odd.det P.even=1 := by
    simp [P,w,BaseTileProps.parents_two,Fraction.det]
  have D := CorrectedBoundaryLattice.word w false N z hz
  change Data r (orientation false (-P.odd.det P.even)) at D
  rw [prev] at D

  obtain ⟨base,d⟩ := two j N hn false Z
  exact frame r base  D

end FLatticePaper.Tiles.BaseCorrectedTwoTwoLongEvenSitesFrame
