import FLatticePaper.Tiles.BaseCorrectedTwoTwoShortEvenSitesFrame
import FLatticePaper.Tiles.BaseCorrectedTwoTwoShortEvenSitesPolygons
import FLatticePaper.Tiles.BaseCorrectedTwoTwoShortEvenSitesBoundary
import FLatticePaper.Tiles.CorrectedBaseTransport
import FLatticePaper.Tiles.CorrectedBaseSourceForms
import FLatticePaper.Tiles.CorrectedMixedBasePlacement

/-! The native source union and both of its inclusions at physical sites of this base exit. -/

namespace FLatticePaper.Tiles.BaseCorrectedTwoTwoShortEvenSitesChild

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily LCorrecProps LCorrecRecursion CorrectedEvenPlacement CorrectedPlacementFrames
open CorrectedRegisterWords CorrectedRegisterDiagram CorrectedDomainLattice CorrectedWordCoverage
open CorrectedPlacedDiagram CorrectedChildColumns CorrectedColumnRuns CorrectedBaseHeadPlacement
open CorrectedBasePieces

private theorem gridPieces (r : Register) (g : Periods) (N : ℕ) (z : Site)
    (read : CorrectedBaseProjection.Reading r g 1 N z false)
    (parity : CorrectedCellsBands.oddSite z=false) (pos : 0<scale ⟨r.n,r.d⟩)
    (num : r.n=r.d-1) (turn : r.T=r.d)
    (even : CorrectedPhysicalFaces.EvenPoint (g.bridge false false false)) :
    (z∈CorrectedPureBridges.grid ↔ BaseCorrectedTwoTwoShortEvenSites.contains r 12 ∨ BaseCorrectedTwoTwoShortEvenSites.contains r 13 ∨ BaseCorrectedTwoTwoShortEvenSites.contains r 14 ∨ BaseCorrectedTwoTwoShortEvenSites.contains r 15 ∨ BaseCorrectedTwoTwoShortEvenSites.contains r 16) ∧
    (z∈shift CorrectedPureBridges.grid (g.bridge false false false) ↔ BaseCorrectedTwoTwoShortEvenSites.contains r 17 ∨ BaseCorrectedTwoTwoShortEvenSites.contains r 18 ∨ BaseCorrectedTwoTwoShortEvenSites.contains r 19 ∨ BaseCorrectedTwoTwoShortEvenSites.contains r 20 ∨ BaseCorrectedTwoTwoShortEvenSites.contains r 21) := by
  have G := BaseCorrectedTwoTwoShortEvenSitesBoundary.grids r g N z read parity pos num turn even
  exact ⟨G.1.trans (or_congr (BaseCorrectedTwoTwoShortEvenSitesPolygons.part12 r).symm (or_congr (BaseCorrectedTwoTwoShortEvenSitesPolygons.part13 r).symm (or_congr (BaseCorrectedTwoTwoShortEvenSitesPolygons.part14 r).symm (or_congr (BaseCorrectedTwoTwoShortEvenSitesPolygons.part15 r).symm ((BaseCorrectedTwoTwoShortEvenSitesPolygons.part16 r).symm))))), G.2.trans (or_congr (BaseCorrectedTwoTwoShortEvenSitesPolygons.part17 r).symm (or_congr (BaseCorrectedTwoTwoShortEvenSitesPolygons.part18 r).symm (or_congr (BaseCorrectedTwoTwoShortEvenSitesPolygons.part19 r).symm (or_congr (BaseCorrectedTwoTwoShortEvenSitesPolygons.part20 r).symm ((BaseCorrectedTwoTwoShortEvenSitesPolygons.part21 r).symm)))))⟩

private theorem assemble (C D : ℕ → Prop) (A B L H : Prop)
    (covered : (C 0) ↔ C 1 ∨ C 2 ∨ C 3 ∨ C 4 ∨ C 7 ∨ C 8 ∨ C 10 ∨ C 11 ∨ C 12 ∨ C 13 ∨ C 14 ∨ C 15 ∨ C 16 ∨ C 17 ∨ C 18 ∨ C 19 ∨ C 20 ∨ C 21)
    (c0 : C 0 ↔ D 0)
    (c1 : C 1 ↔ D 1)
    (c2 : C 2 ↔ D 2)
    (c3 : C 3 ↔ D 3)
    (c4 : C 4 ↔ D 4)
    (c7 : C 7 ↔ D 7)
    (c8 : C 8 ↔ D 8)
    (c10 : C 10 ↔ A) (c11 : C 11 ↔ B)
    (lo : L ↔ C 12 ∨ C 13 ∨ C 14 ∨ C 15 ∨ C 16) (hi : H ↔ C 17 ∨ C 18 ∨ C 19 ∨ C 20 ∨ C 21) :
    (four D ∨ L ∨ H ∨ (D 7 ∨ D 8) ∨ (A ∨ B)) ↔ (D 0) := by
  rw [c0, c1, c2, c3, c4, c7, c8, c10, c11] at covered
  rw [lo,hi]
  unfold four
  simpa only [or_assoc,or_left_comm,or_comm] using covered.symm

theorem at_word (v : Word) (j : ℕ) (pre : stemPrefix v=List.replicate j Digit.two++[exit false]) (z : Site) (parity : CorrectedCellsBands.oddSite z=false) :
    CorrectedBaseTransport.Shows v false false z := by
  let w : Word := List.replicate j Digit.two
  let P := parentsAt w
  let p := P.current .odd
  let N := length v
  let g := periods v
  let r := register P false N (chart p (representative z))
  let D := fun i => (diagram g N false 1 false i).mem z
  let Q := fun i => CorrectedRegisterFaces.exact ((corrected r false 1 false i).probe r false 2)
  have hn : 0<N := Nat.succ_pos _
  have prev : -(parentsAt w).odd.det (parentsAt w).even=1 := by simp [w,BaseTileProps.parents_two,Fraction.det]
  have F : BaseCorrectedTwoTwoShortEvenSites.Frame r := BaseCorrectedTwoTwoShortEvenSitesFrame.at_word j N hn (representative z) (representative_even z)
  have positive : 0<r.M := by have h0 := F.f0; have h1 := F.f9; omega
  have orient (i : Fin 10) : let bb := diagram g N false 1 false i.val
      CorrectedPhysicalFaces.Aligned bb.a bb.b 2 := by
    cases j with
    | zero => exact CorrectedBaseTransport.root_sector v _ _ pre i
    | succ k =>
      have pre' : stemPrefix v=(Digit.two::List.replicate k .two)++[exit false] := by simpa only [List.replicate_succ] using pre
      exact CorrectedPlacedSectors.word .two _ v false false 1 pre' i
  have poly (i : Fin 10) : D i.val ↔ Q i.val := by
    have H := CorrectedBaseTransport.polygon v w false false 2 pre prev z i (orient i) positive
    dsimp only at H
    rw [parity] at H; exact H
  have read := CorrectedBaseProjection.word v w false pre z
  change CorrectedBaseProjection.Reading r g (orientation false (-(parentsAt w).odd.det (parentsAt w).even)) N z (CorrectedCellsBands.oddSite z) at read
  rw [prev,parity] at read
  obtain ⟨arith,den⟩ := CorrectedBaseArithmetic.two j N hn false (chart p (representative z))
  have st10 := BaseCorrectedTwoTwoShortEvenSitesBoundary.strip10 r g N hn z read arith.numerator arith.scale
  have st11 := BaseCorrectedTwoTwoShortEvenSitesBoundary.strip11 r g N hn z read arith.numerator arith.scale
  have S := CorrectedBaseSourceForms.enlarged v j false pre z
  have col := CorrectedBaseHeadPlacement.two v j false false pre z
  dsimp only at S col
  have c0 : BaseCorrectedTwoTwoShortEvenSites.contains r 0 ↔ D 0 :=
    (BaseCorrectedTwoTwoShortEvenSitesPolygons.part0 r F).trans (poly 0).symm
  have c1 : BaseCorrectedTwoTwoShortEvenSites.contains r 1 ↔ D 1 :=
    (BaseCorrectedTwoTwoShortEvenSitesPolygons.part1 r F).trans (poly 1).symm
  have c2 : BaseCorrectedTwoTwoShortEvenSites.contains r 2 ↔ D 2 :=
    (BaseCorrectedTwoTwoShortEvenSitesPolygons.part2 r F).trans (poly 2).symm
  have c3 : BaseCorrectedTwoTwoShortEvenSites.contains r 3 ↔ D 3 :=
    (BaseCorrectedTwoTwoShortEvenSitesPolygons.part3 r F).trans (poly 3).symm
  have c4 : BaseCorrectedTwoTwoShortEvenSites.contains r 4 ↔ D 4 :=
    (BaseCorrectedTwoTwoShortEvenSitesPolygons.part4 r F).trans (poly 4).symm
  have c7 : BaseCorrectedTwoTwoShortEvenSites.contains r 7 ↔ D 7 :=
    (BaseCorrectedTwoTwoShortEvenSitesPolygons.part7 r F).trans (poly 7).symm
  have c8 : BaseCorrectedTwoTwoShortEvenSites.contains r 8 ↔ D 8 :=
    (BaseCorrectedTwoTwoShortEvenSitesPolygons.part8 r F).trans (poly 8).symm
  have c10 : BaseCorrectedTwoTwoShortEvenSites.contains r 10 ↔ CorrectedBaseEnds.strip r.d (copies N false) (z-(start g false+g.b)) :=
    (BaseCorrectedTwoTwoShortEvenSitesPolygons.part10 r).trans st10.symm
  have c11 : BaseCorrectedTwoTwoShortEvenSites.contains r 11 ↔ CorrectedBaseEnds.strip r.d (copies N false) (z-(start g false+g.a+((0,-2):Site))) :=
    (BaseCorrectedTwoTwoShortEvenSitesPolygons.part11 r).trans st11.symm
  change r.d=((j : ℕ):ℤ)+2 at den
  rw [den] at c10 c11
  have chartFrame := CorrectedPlacementFrames.word v w false pre (chart p (representative z))
  have even := CorrectedBaseSourceForms.bridge_even (long := false) chartFrame
  have G := gridPieces r g N z read parity positive arith.numerator arith.turn even
  change z∈shift _ _ ↔ D 0
  refine S.trans ?_
  exact (or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl col))).trans
    (assemble (BaseCorrectedTwoTwoShortEvenSites.contains r) D _ _ _ _ (BaseCorrectedTwoTwoShortEvenSites.coverage r F)
      c0 c1 c2 c3 c4 c7 c8 c10 c11 G.1 G.2)

end FLatticePaper.Tiles.BaseCorrectedTwoTwoShortEvenSitesChild
