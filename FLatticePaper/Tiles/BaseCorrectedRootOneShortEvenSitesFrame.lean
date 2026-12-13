import FLatticePaper.Tiles.BaseCorrectedRootOneShortEvenSites
import FLatticePaper.Tiles.CorrectedBaseArithmetic
import FLatticePaper.Tiles.CorrectedBoundaryPoints

/-! Realization of every scale, lattice-gap and corner hypothesis of the base comparison. -/

namespace FLatticePaper.Tiles.BaseCorrectedRootOneShortEvenSitesFrame

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open CorrectedRegisterDiagram CorrectedDomainLattice CorrectedRegisterWords CorrectedBaseArithmetic
open CorrectedBoundaryLattice CorrectedBoundaryPoints
private abbrev Hypotheses := FLatticePaper.Tiles.BaseCorrectedRootOneShortEvenSites.Frame

private theorem frame (r : Register) (base : Two r true) (root : r.d=2)
    (div : r.M ∣ r.S)
    (lat : ∀ i : ℕ, (corrected r true 1 false i).lattice r (-1) false 1) : Hypotheses r := by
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
  · have H := Shape.gap (lat 0) hm div 0 (0) (-1) (0)
    norm_num [corrected,Shape.probe,bias,displacement,FLatticePaper.Farey.mulI,orientation,Prod.smul_mk,Fin.ext_iff] at H
    omega
  · have H := Shape.gap (lat 0) hm div 0 (0) (0) (1)
    norm_num [corrected,Shape.probe,bias,displacement,FLatticePaper.Farey.mulI,orientation,Prod.smul_mk,Fin.ext_iff] at H
    omega
  · have H := Shape.gap (lat 0) hm div 2 (0) (-1) (0)
    norm_num [corrected,Shape.probe,bias,displacement,FLatticePaper.Farey.mulI,orientation,Prod.smul_mk,Fin.ext_iff] at H
    omega
  · have H := Shape.gap (lat 2) hm div 0 (0) (-1) (0)
    norm_num [corrected,Shape.probe,bias,displacement,FLatticePaper.Farey.mulI,orientation,Prod.smul_mk,Fin.ext_iff] at H
    omega
  · have H := Shape.gap (lat 4) hm div 1 (0) (0) (0)
    norm_num [corrected,Shape.probe,bias,displacement,FLatticePaper.Farey.mulI,orientation,Prod.smul_mk,Fin.ext_iff] at H
    omega
  · have H := Shape.gap (lat 4) hm div 1 (0) (1) (1)
    norm_num [corrected,Shape.probe,bias,displacement,FLatticePaper.Farey.mulI,orientation,Prod.smul_mk,Fin.ext_iff] at H
    omega
  · have H := Shape.gap (lat 4) hm div 3 (0) (1) (0)
    norm_num [corrected,Shape.probe,bias,displacement,FLatticePaper.Farey.mulI,orientation,Prod.smul_mk,Fin.ext_iff] at H
    omega
  · have H := Shape.gap (lat 6) hm div 1 (0) (0) (0)
    norm_num [corrected,Shape.probe,bias,displacement,FLatticePaper.Farey.mulI,orientation,Prod.smul_mk,Fin.ext_iff] at H
    omega

/-- All the stated arithmetic hypotheses hold at every physical even representative of this run. -/
theorem at_word (N : ℕ) (hn : 0<N) (z : Site) (hz : (z.1+z.2)%2=0) :
    let w := List.replicate 0 Digit.two
    let P := parentsAt w
    Hypotheses (register P true N (chart (P.current .odd) z)) := by
  intro w P
  let Z := chart (P.current .odd) z
  let r := register P true N Z
  have prev : -P.odd.det P.even=1 := by
    simp [P,w,BaseTileProps.parents_two,Fraction.det]
  have L (i : ℕ) := CorrectedRegisterLattice.word w true false false 1 N z hz i
  change ∀ i, (corrected r true (-P.odd.det P.even) false i).lattice r (orientation true (-P.odd.det P.even)) false 1 at L
  rw [prev] at L
  have div : r.M ∣ r.S := dvd_mul_left _ _

  obtain ⟨base,d⟩ := two 0 N hn true Z
  change r.d=_ at d
  exact frame r base  (by omega) div L

end FLatticePaper.Tiles.BaseCorrectedRootOneShortEvenSitesFrame
