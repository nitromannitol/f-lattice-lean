import FLatticePaper.Tiles.BaseCorrectedRootOneShortEvenSitesFrame
import FLatticePaper.Tiles.BaseCorrectedRootOneShortEvenSitesPolygons
import FLatticePaper.Tiles.BaseCorrectedRootOneShortEvenSitesBoundary
import FLatticePaper.Tiles.CorrectedBaseTransport
import FLatticePaper.Tiles.CorrectedBaseSourceForms
import FLatticePaper.Tiles.CorrectedMixedBasePlacement

/-! The native source union and both of its inclusions at physical sites of this base exit. -/

namespace FLatticePaper.Tiles.BaseCorrectedRootOneShortEvenSitesChild

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily LCorrecProps LCorrecRecursion CorrectedEvenPlacement CorrectedPlacementFrames
open CorrectedRegisterWords CorrectedRegisterDiagram CorrectedDomainLattice CorrectedWordCoverage
open CorrectedPlacedDiagram CorrectedChildColumns CorrectedColumnRuns CorrectedBaseHeadPlacement
open CorrectedBasePieces

theorem at_word (v : Word) (pre : stemPrefix v=List.replicate 0 Digit.two++[exit true]) (z : Site) (parity : CorrectedCellsBands.oddSite z=false) :
    CorrectedBaseTransport.Shows v true false z := by
  let w : Word := List.replicate 0 Digit.two
  let P := parentsAt w
  let p := P.current .odd
  let N := length v
  let g := periods v
  let r := register P true N (chart p (representative z))
  let D := fun i => (diagram g N true 1 false i).mem z
  let Q := fun i => CorrectedRegisterFaces.exact ((corrected r true 1 false i).probe r false 1)
  have hn : 0<N := Nat.succ_pos _
  have prev : -(parentsAt w).odd.det (parentsAt w).even=1 := (by decide : -(parentsAt ([]:Word)).odd.det (parentsAt []).even=1)
  have F : BaseCorrectedRootOneShortEvenSites.Frame r := BaseCorrectedRootOneShortEvenSitesFrame.at_word N hn (representative z) (representative_even z)
  have positive : 0<r.M := by have h0 := F.f0; have h1 := F.f9; omega
  have orient (i : Fin 10) : let bb := diagram g N true 1 false i.val
      CorrectedPhysicalFaces.Aligned bb.a bb.b 1 := by
    exact CorrectedBaseTransport.root_sector v _ _ pre i
  have poly (i : Fin 10) : D i.val ↔ Q i.val := by
    have H := CorrectedBaseTransport.polygon v w true false 1 pre prev z i (orient i) positive
    dsimp only at H
    rw [parity] at H; exact H
  have read := CorrectedBaseProjection.word v w true pre z
  change CorrectedBaseProjection.Reading r g (orientation true (-(parentsAt w).odd.det (parentsAt w).even)) N z (CorrectedCellsBands.oddSite z) at read
  rw [prev,parity] at read
  obtain ⟨arith,den⟩ := CorrectedBaseArithmetic.two 0 N hn true (chart p (representative z))
  have st10 := BaseCorrectedRootOneShortEvenSitesBoundary.strip10 r g N hn z read arith.numerator arith.scale
  have st11 := BaseCorrectedRootOneShortEvenSitesBoundary.strip11 r g N hn z read arith.numerator arith.scale
  have nonbase : ¬IsBase (stemPrefix v) := by
    rw [pre]; simp [IsBase,exit]
  have S := CorrectedBaseSourceForms.regular v w true false pre nonbase prev z
  have col := CorrectedBaseHeadPlacement.two v 0 true false pre z
  dsimp only at S col
  have c0 : BaseCorrectedRootOneShortEvenSites.contains r 0 ↔ D 0 :=
    (BaseCorrectedRootOneShortEvenSitesPolygons.part0 r F).trans (poly 0).symm
  have c1 : BaseCorrectedRootOneShortEvenSites.contains r 1 ↔ D 1 :=
    (BaseCorrectedRootOneShortEvenSitesPolygons.part1 r F).trans (poly 1).symm
  have c2 : BaseCorrectedRootOneShortEvenSites.contains r 2 ↔ D 2 :=
    (BaseCorrectedRootOneShortEvenSitesPolygons.part2 r F).trans (poly 2).symm
  have c3 : BaseCorrectedRootOneShortEvenSites.contains r 3 ↔ D 3 :=
    (BaseCorrectedRootOneShortEvenSitesPolygons.part3 r F).trans (poly 3).symm
  have c4 : BaseCorrectedRootOneShortEvenSites.contains r 4 ↔ D 4 :=
    (BaseCorrectedRootOneShortEvenSitesPolygons.part4 r F).trans (poly 4).symm
  have c5 : BaseCorrectedRootOneShortEvenSites.contains r 5 ↔ D 5 :=
    (BaseCorrectedRootOneShortEvenSitesPolygons.part5 r F).trans (poly 5).symm
  have c6 : BaseCorrectedRootOneShortEvenSites.contains r 6 ↔ D 6 :=
    (BaseCorrectedRootOneShortEvenSitesPolygons.part6 r F).trans (poly 6).symm
  have c7 : BaseCorrectedRootOneShortEvenSites.contains r 7 ↔ D 7 :=
    (BaseCorrectedRootOneShortEvenSitesPolygons.part7 r F).trans (poly 7).symm
  have c8 : BaseCorrectedRootOneShortEvenSites.contains r 8 ↔ D 8 :=
    (BaseCorrectedRootOneShortEvenSitesPolygons.part8 r F).trans (poly 8).symm
  have c10 : BaseCorrectedRootOneShortEvenSites.contains r 10 ↔ CorrectedBaseEnds.strip r.d (copies N false) (z-(start g true+g.b)) :=
    (BaseCorrectedRootOneShortEvenSitesPolygons.part10 r).trans st10.symm
  have c11 : BaseCorrectedRootOneShortEvenSites.contains r 11 ↔ CorrectedBaseEnds.strip r.d (copies N false) (z-(start g true+g.a+((0,-2):Site))) :=
    (BaseCorrectedRootOneShortEvenSitesPolygons.part11 r).trans st11.symm
  change r.d=((0 : ℕ):ℤ)+2 at den
  rw [den] at c10 c11
  have covered := BaseCorrectedRootOneShortEvenSites.coverage r F
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c10, c11] at covered
  change z∈shift _ _ ↔ D 0
  rw [S,col]
  change (CorrectedBasePieces.four D ∨ _ ∨ _ ∨ _) ↔ _
  unfold CorrectedBasePieces.four
  unfold strips
  simpa only [or_assoc,or_left_comm,or_comm] using covered.symm

end FLatticePaper.Tiles.BaseCorrectedRootOneShortEvenSitesChild
