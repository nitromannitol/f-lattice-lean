import FLatticePaper.Tiles.BaseCorrectedThreeOneLongOddSites
import FLatticePaper.Tiles.CorrectedBaseArithmetic
import FLatticePaper.Tiles.CorrectedBoundaryPoints

/-! Realization of every scale, lattice-gap and corner hypothesis of the base comparison. -/

namespace FLatticePaper.Tiles.BaseCorrectedThreeOneLongOddSitesFrame

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open CorrectedRegisterDiagram CorrectedDomainLattice CorrectedRegisterWords CorrectedBaseArithmetic
open CorrectedBoundaryLattice CorrectedBoundaryPoints
private abbrev Hypotheses := FLatticePaper.Tiles.BaseCorrectedThreeOneLongOddSites.Frame

private theorem frame (r : Register) (base : Three r true)
    : Hypotheses r := by
  obtain ⟨size,denEven,num,nextDen,nextNum,turn,width,period,odd⟩ := base
  change r.f=r.d+1 at nextDen
  change 2*r.T=r.M+1*(r.d+1) at turn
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

/-- All the stated arithmetic hypotheses hold at every physical even representative of this run. -/
theorem at_word (j N : ℕ) (hn : 0<N) (z : Site) (_hz : (z.1+z.2)%2=0) :
    let w := List.replicate (j+1) Digit.three
    let P := parentsAt w
    Hypotheses (register P true N (chart (P.current .odd) z)) := by
  intro w P
  let Z := chart (P.current .odd) z
  let r := register P true N Z

  exact frame r (three j N hn true Z)

end FLatticePaper.Tiles.BaseCorrectedThreeOneLongOddSitesFrame
