import FLatticePaper.Tiles.BaseMixedThreeTwoOddEvenSitesPolygons
import FLatticePaper.Tiles.CorrectedMixedBasePlacement

/-! The alternate child at actual sites of its first exit from a positive pure run. -/

namespace FLatticePaper.Tiles.BaseMixedThreeTwoOddEvenSitesChild

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard LCorrecProps PaperAltBase CorrectedFiniteFaces
open CorrectedMixedBasePlacement CorrectedMixedSources CorrectedCellsBands
open FLatticePaper.Tiles.BaseMixedThreeTwoOddEvenSites (Register Frame test contains)
open FLatticePaper.Tiles.BaseMixedThreeTwoOddEvenSitesPolygons (shape physicalSite)

private theorem placed_fin (d : ℤ) (i : Fin 10) (used : i.val≠7 ∧ i.val≠8) :
    entry true false false d i.val=shape d i.val := by
  fin_cases i
  all_goals first | (exfalso; exact used.1 rfl) | (exfalso; exact used.2 rfl) | skip
  all_goals simp [entry,CorrectedMixedPlacement.layout,CorrectedRegisterDiagram.orientation,axisA,axisB,axisU,axisV,shape]
  all_goals norm_num [Prod.ext_iff]; omega

private theorem placed (d : ℤ) (i : ℕ) (valid : i<10 ∧ i≠7 ∧ i≠8) :
    entry true false false d i=shape d i := placed_fin d ⟨i,valid.1⟩ valid.2

private theorem boundary (r : Register) (_h : Frame r) :
    physicalSite r∈extra true false false r.d ↔ False :=
  iff_false_intro (Finset.notMem_empty _)

private theorem comparison (r : Register) (h : Frame r) :
    (six (fun i => (entry true false false r.d i).mem (physicalSite r)) ∨ physicalSite r∈extra true false false r.d) ↔
      (entry true false false r.d 0).mem (physicalSite r) ∨ (entry true false false r.d 9).mem (physicalSite r) := by
  have agree (i : ℕ) (used : i<10 ∧ i≠7 ∧ i≠8)
      (poly : (shape r.d i).mem (physicalSite r) ↔ contains r i) :
      (entry true false false r.d i).mem (physicalSite r) ↔ contains r i := by
    rw [placed r.d i used]; exact poly
  have e0 := agree 0 (by decide) (BaseMixedThreeTwoOddEvenSitesPolygons.polygon0 r h)
  have e9 := agree 9 (by decide) (BaseMixedThreeTwoOddEvenSitesPolygons.polygon9 r h)
  have e1 := agree 1 (by decide) (BaseMixedThreeTwoOddEvenSitesPolygons.polygon1 r h)
  have e2 := agree 2 (by decide) (BaseMixedThreeTwoOddEvenSitesPolygons.polygon2 r h)
  have e3 := agree 3 (by decide) (BaseMixedThreeTwoOddEvenSitesPolygons.polygon3 r h)
  have e4 := agree 4 (by decide) (BaseMixedThreeTwoOddEvenSitesPolygons.polygon4 r h)
  have e5 := agree 5 (by decide) (BaseMixedThreeTwoOddEvenSitesPolygons.polygon5 r h)
  have e6 := agree 6 (by decide) (BaseMixedThreeTwoOddEvenSitesPolygons.polygon6 r h)
  have rows := or_congr e1 (or_congr e2 (or_congr e3 (or_congr e4 (or_congr e5 e6))))
  refine (or_congr rows (boundary r h)).trans ((Iff.trans ?_ (or_congr e0.symm e9.symm)))
  simpa only [or_false] using (BaseMixedThreeTwoOddEvenSites.coverage r h).symm

/-- The actual two-polygon membership equivalence on this parity of physical sites. -/
theorem at_word (k : ℕ) (z : Site) (p : oddSite z=false) :
    let t := child true false k
    let e := -(parentsAt t).odd.det (parentsAt t).even
    let A := JointFamily.vP1 t+JointFamily.vQ1 t
    let B := JointFamily.vP2 t+JointFamily.vQ2 t
    z∈(if false then altEvenT t else altOddT t) ↔ Band A B 0 0 z ∨
      Band A B 0 0 (z-(JointFamily.vP2 t+(if false then -e else e) • JointFamily.vQ1 t)) := by
  let r : Register := ⟨size true k,z.1+z.2,z.2⟩
  have F : Frame r := by
    have pp := p
    simp [oddSite] at pp
    constructor <;> dsimp [r,size] <;> omega
  have site : physicalSite r=z := by ext <;> dsimp [physicalSite,r]; ring
  apply CorrectedMixedBasePlacement.at_site true false false k (by decide) z
  have C := comparison r F
  simpa only [site] using C

end FLatticePaper.Tiles.BaseMixedThreeTwoOddEvenSitesChild
