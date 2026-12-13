import FLatticePaper.Tiles.BaseCorrectedRootOneLongOddSitesFrame
import FLatticePaper.Tiles.BaseCorrectedRootOneLongOddSitesPolygons
import FLatticePaper.Tiles.BaseCorrectedRootOneLongOddSitesBoundary
import FLatticePaper.Tiles.CorrectedBaseTransport
import FLatticePaper.Tiles.CorrectedBaseSourceForms
import FLatticePaper.Tiles.CorrectedMixedBasePlacement

/-! The native source union and both of its inclusions at physical sites of this base exit. -/

namespace FLatticePaper.Tiles.BaseCorrectedRootOneLongOddSitesChild

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily LCorrecProps LCorrecRecursion CorrectedEvenPlacement CorrectedPlacementFrames
open CorrectedRegisterWords CorrectedRegisterDiagram CorrectedDomainLattice CorrectedWordCoverage
open CorrectedPlacedDiagram CorrectedChildColumns CorrectedColumnRuns CorrectedBaseHeadPlacement
open CorrectedBasePieces

theorem at_word (v : Word) (pre : stemPrefix v=List.replicate 0 Digit.two++[exit true]) (z : Site) (parity : CorrectedCellsBands.oddSite z=true) :
    CorrectedBaseTransport.Shows v true true z := by
  let w : Word := List.replicate 0 Digit.two
  let P := parentsAt w
  let p := P.current .odd
  let N := length v
  let g := periods v
  let r := register P true N (chart p (representative z))
  let D := fun i => (diagram g N true 1 true i).mem z
  let Q := fun i => CorrectedRegisterFaces.exact ((corrected r true 1 true i).probe r true 1)
  have hn : 0<N := Nat.succ_pos _
  have prev : -(parentsAt w).odd.det (parentsAt w).even=1 := (by decide : -(parentsAt ([]:Word)).odd.det (parentsAt []).even=1)
  have F : BaseCorrectedRootOneLongOddSites.Frame r := BaseCorrectedRootOneLongOddSitesFrame.at_word N hn (representative z) (representative_even z)
  have positive : 0<r.M := by have h0 := F.f0; have h1 := F.f9; omega
  have orient (i : Fin 10) : let bb := diagram g N true 1 true i.val
      CorrectedPhysicalFaces.Aligned bb.a bb.b 1 := by
    exact CorrectedBaseTransport.root_sector v _ _ pre i
  have poly (i : Fin 10) : D i.val ↔ Q i.val := by
    have H := CorrectedBaseTransport.polygon v w true true 1 pre prev z i (orient i) positive
    dsimp only at H
    rw [parity] at H; exact H
  have read := CorrectedBaseProjection.word v w true pre z
  change CorrectedBaseProjection.Reading r g (orientation true (-(parentsAt w).odd.det (parentsAt w).even)) N z (CorrectedCellsBands.oddSite z) at read
  rw [prev,parity] at read
  obtain ⟨arith,den⟩ := CorrectedBaseArithmetic.two 0 N hn true (chart p (representative z))
  have st10 := BaseCorrectedRootOneLongOddSitesBoundary.strip10 r g N hn z read arith.numerator arith.scale
  have st11 := BaseCorrectedRootOneLongOddSitesBoundary.strip11 r g N hn z read arith.numerator arith.scale
  have nonbase : ¬IsBase (stemPrefix v) := by
    rw [pre]; simp [IsBase,exit]
  have S := CorrectedBaseSourceForms.regular v w true true pre nonbase prev z
  have col := CorrectedBaseHeadPlacement.two v 0 true true pre z
  dsimp only at S col
  have c0 : BaseCorrectedRootOneLongOddSites.contains r 0 ↔ D 0 :=
    (BaseCorrectedRootOneLongOddSitesPolygons.part0 r F).trans (poly 0).symm
  have c9 : BaseCorrectedRootOneLongOddSites.contains r 9 ↔ D 9 :=
    (BaseCorrectedRootOneLongOddSitesPolygons.part9 r F).trans (poly 9).symm
  have c1 : BaseCorrectedRootOneLongOddSites.contains r 1 ↔ D 1 :=
    (BaseCorrectedRootOneLongOddSitesPolygons.part1 r F).trans (poly 1).symm
  have c2 : BaseCorrectedRootOneLongOddSites.contains r 2 ↔ D 2 :=
    (BaseCorrectedRootOneLongOddSitesPolygons.part2 r F).trans (poly 2).symm
  have c3 : BaseCorrectedRootOneLongOddSites.contains r 3 ↔ D 3 :=
    (BaseCorrectedRootOneLongOddSitesPolygons.part3 r F).trans (poly 3).symm
  have c4 : BaseCorrectedRootOneLongOddSites.contains r 4 ↔ D 4 :=
    (BaseCorrectedRootOneLongOddSitesPolygons.part4 r F).trans (poly 4).symm
  have c5 : BaseCorrectedRootOneLongOddSites.contains r 5 ↔ D 5 :=
    (BaseCorrectedRootOneLongOddSitesPolygons.part5 r F).trans (poly 5).symm
  have c6 : BaseCorrectedRootOneLongOddSites.contains r 6 ↔ D 6 :=
    (BaseCorrectedRootOneLongOddSitesPolygons.part6 r F).trans (poly 6).symm
  have c7 : BaseCorrectedRootOneLongOddSites.contains r 7 ↔ D 7 :=
    (BaseCorrectedRootOneLongOddSitesPolygons.part7 r F).trans (poly 7).symm
  have c8 : BaseCorrectedRootOneLongOddSites.contains r 8 ↔ D 8 :=
    (BaseCorrectedRootOneLongOddSitesPolygons.part8 r F).trans (poly 8).symm
  have c10 : BaseCorrectedRootOneLongOddSites.contains r 10 ↔ CorrectedBaseEnds.strip r.d (copies N true) (z-(start g true+g.b)) :=
    (BaseCorrectedRootOneLongOddSitesPolygons.part10 r).trans st10.symm
  have c11 : BaseCorrectedRootOneLongOddSites.contains r 11 ↔ CorrectedBaseEnds.strip r.d (copies N true) (z-(start g true+g.a+((0,-2):Site))) :=
    (BaseCorrectedRootOneLongOddSitesPolygons.part11 r).trans st11.symm
  change r.d=((0 : ℕ):ℤ)+2 at den
  rw [den] at c10 c11
  have covered := BaseCorrectedRootOneLongOddSites.coverage r F
  rw [c0, c9, c1, c2, c3, c4, c5, c6, c7, c8, c10, c11] at covered
  change z∈shift _ _ ↔ D 0 ∨ D 9
  rw [S,col]
  change (CorrectedBasePieces.four D ∨ _ ∨ _ ∨ _) ↔ _
  unfold CorrectedBasePieces.four
  unfold strips
  simpa only [or_assoc,or_left_comm,or_comm] using covered.symm

end FLatticePaper.Tiles.BaseCorrectedRootOneLongOddSitesChild
