import FLatticePaper.Tiles.BaseCorrectedTwoTwoShortEvenSites
import FLatticePaper.Tiles.CorrectedBaseArithmetic
import FLatticePaper.Tiles.CorrectedBoundaryPoints

/-! Realization of every scale, lattice-gap and corner hypothesis of the base comparison. -/

namespace FLatticePaper.Tiles.BaseCorrectedTwoTwoShortEvenSitesFrame

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open CorrectedRegisterDiagram CorrectedDomainLattice CorrectedRegisterWords CorrectedBaseArithmetic
open CorrectedBoundaryLattice CorrectedBoundaryPoints
private abbrev Hypotheses := FLatticePaper.Tiles.BaseCorrectedTwoTwoShortEvenSites.Frame

private theorem frame (r : Register) (base : Two r false)
    (div : r.M ∣ r.S) (physical : Data r (1))
    (lat : ∀ i : ℕ, (corrected r false 1 false i).lattice r (1) false 2) : Hypotheses r := by
  obtain ⟨size,num,nextDen,nextNum,turn,width,period,odd,scale⟩ := base
  change r.f=1 at nextDen
  change r.g=1 at nextNum
  change r.T=r.d at turn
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
  · let t : Site := ((r.X,r.Y)-gridStart r (1) false false-displacement r (2,0) : Site)
    have L := grid_point physical false false (2,0) (by decide)
    have h : r.M ∣ t.1-(1)*t.2*r.T := L.1
    have H := probe_gap r.M r.S r.T (1) t.2 t.1 hm div h (0) (-1) (0)
    norm_num [t,stripStart,gridStart,center,top,a,b,u,v,run,displacement] at H
    omega
  · let t : Site := ((r.X,r.Y)-gridStart r (1) false false-displacement r (2,0) : Site)
    have L := grid_point physical false false (2,0) (by decide)
    have h : r.M ∣ t.1-(1)*t.2*r.T := L.1
    have H := probe_gap r.M r.S r.T (1) t.2 t.1 hm div h (0) (0) (0)
    norm_num [t,stripStart,gridStart,center,top,a,b,u,v,run,displacement] at H
    omega
  · have H := Shape.gap (lat 1) hm div 1 (0) (-1) (0)
    norm_num [corrected,Shape.probe,bias,displacement,FLatticePaper.Farey.mulI,orientation,Prod.smul_mk,Fin.ext_iff] at H
    omega
  · have H := Shape.gap (lat 1) hm div 1 (0) (0) (0)
    norm_num [corrected,Shape.probe,bias,displacement,FLatticePaper.Farey.mulI,orientation,Prod.smul_mk,Fin.ext_iff] at H
    omega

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
  have L (i : ℕ) := CorrectedRegisterLattice.word w false false false 2 N z hz i
  change ∀ i, (corrected r false (-P.odd.det P.even) false i).lattice r (orientation false (-P.odd.det P.even)) false 2 at L
  rw [prev] at L
  have div : r.M ∣ r.S := dvd_mul_left _ _

  obtain ⟨base,d⟩ := two j N hn false Z
  exact frame r base  div D L

end FLatticePaper.Tiles.BaseCorrectedTwoTwoShortEvenSitesFrame
