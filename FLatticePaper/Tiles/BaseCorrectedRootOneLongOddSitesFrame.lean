import FLatticePaper.Tiles.BaseCorrectedRootOneLongOddSites
import FLatticePaper.Tiles.CorrectedBaseArithmetic
import FLatticePaper.Tiles.CorrectedBoundaryPoints

/-! Realization of every scale, lattice-gap and corner hypothesis of the base comparison. -/

namespace FLatticePaper.Tiles.BaseCorrectedRootOneLongOddSitesFrame

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open CorrectedRegisterDiagram CorrectedDomainLattice CorrectedRegisterWords CorrectedBaseArithmetic
open CorrectedBoundaryLattice CorrectedBoundaryPoints
private abbrev Hypotheses := FLatticePaper.Tiles.BaseCorrectedRootOneLongOddSites.Frame

private theorem frame (r : Register) (base : Two r true) (root : r.d=2)
    : Hypotheses r := by
  obtain ⟨size,num,nextDen,nextNum,turn,width,period,odd,scale⟩ := base
  change r.f=2*r.d-1 at nextDen
  change r.g=2*r.d-3 at nextNum
  change r.T=r.M-r.d at turn
  have rootScale : r.M=7 := by norm_num [scale,root]
  have hm : 0≤r.M := by omega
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
  · omega
  · omega
  · omega
  · omega

/-- All the stated arithmetic hypotheses hold at every physical even representative of this run. -/
theorem at_word (N : ℕ) (hn : 0<N) (z : Site) (_hz : (z.1+z.2)%2=0) :
    let w := List.replicate 0 Digit.two
    let P := parentsAt w
    Hypotheses (register P true N (chart (P.current .odd) z)) := by
  intro w P
  let Z := chart (P.current .odd) z
  let r := register P true N Z

  obtain ⟨base,d⟩ := two 0 N hn true Z
  change r.d=_ at d
  exact frame r base  (by omega)

end FLatticePaper.Tiles.BaseCorrectedRootOneLongOddSitesFrame
