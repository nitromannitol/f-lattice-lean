import FLatticePaper.Tiles.BaseCorrectedTwoOneShortEvenSitesFrame
import FLatticePaper.Tiles.BaseCorrectedTwoOneShortEvenSitesPolygons
import FLatticePaper.Tiles.BaseCorrectedTwoOneShortEvenSitesBoundary
import FLatticePaper.Tiles.CorrectedBaseTransport
import FLatticePaper.Tiles.CorrectedBaseSourceForms
import FLatticePaper.Tiles.CorrectedMixedBasePlacement

/-! The native source union and both of its inclusions at physical sites of this base exit. -/

namespace FLatticePaper.Tiles.BaseCorrectedTwoOneShortEvenSitesChild

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily LCorrecProps LCorrecRecursion CorrectedEvenPlacement CorrectedPlacementFrames
open CorrectedRegisterWords CorrectedRegisterDiagram CorrectedDomainLattice CorrectedWordCoverage
open CorrectedPlacedDiagram CorrectedChildColumns CorrectedColumnRuns CorrectedBaseHeadPlacement
open CorrectedBasePieces

theorem at_word (v : Word) (j : ℕ) (pre : stemPrefix v=List.replicate (j+1) Digit.two++[exit true]) (z : Site) (parity : CorrectedCellsBands.oddSite z=false) :
    CorrectedBaseTransport.Shows v true false z := by
  let w : Word := List.replicate (j+1) Digit.two
  let P := parentsAt w
  let p := P.current .odd
  let N := length v
  let g := periods v
  let r := register P true N (chart p (representative z))
  let D := fun i => (diagram g N true 1 false i).mem z
  let Q := fun i => CorrectedRegisterFaces.exact ((corrected r true 1 false i).probe r false 2)
  have hn : 0<N := Nat.succ_pos _
  have prev : -(parentsAt w).odd.det (parentsAt w).even=1 := by simp [w,BaseTileProps.parents_two,Fraction.det]
  have F : BaseCorrectedTwoOneShortEvenSites.Frame r := BaseCorrectedTwoOneShortEvenSitesFrame.at_word j N hn (representative z) (representative_even z)
  have positive : 0<r.M := by have h0 := F.f0; have h1 := F.f9; omega
  have orient (i : Fin 10) : let bb := diagram g N true 1 false i.val
      CorrectedPhysicalFaces.Aligned bb.a bb.b 2 := by
    have pre' : stemPrefix v=(Digit.two::List.replicate j .two)++[exit true] := by simpa only [List.replicate_succ] using pre
    exact CorrectedPlacedSectors.word .two _ v true false 1 pre' i
  have poly (i : Fin 10) : D i.val ↔ Q i.val := by
    have H := CorrectedBaseTransport.polygon v w true false 2 pre prev z i (orient i) positive
    dsimp only at H
    rw [parity] at H; exact H
  have read := CorrectedBaseProjection.word v w true pre z
  change CorrectedBaseProjection.Reading r g (orientation true (-(parentsAt w).odd.det (parentsAt w).even)) N z (CorrectedCellsBands.oddSite z) at read
  rw [prev,parity] at read
  obtain ⟨arith,den⟩ := CorrectedBaseArithmetic.two (j+1) N hn true (chart p (representative z))
  have st10 := BaseCorrectedTwoOneShortEvenSitesBoundary.strip10 r g N hn z read arith.numerator arith.scale
  have st11 := BaseCorrectedTwoOneShortEvenSitesBoundary.strip11 r g N hn z read arith.numerator arith.scale
  have nonbase : ¬IsBase (stemPrefix v) := by
    rw [pre]; exact CorrectedMixedBasePlacement.nonbase false true j (by decide)
  have S := CorrectedBaseSourceForms.regular v w true false pre nonbase prev z
  have col := CorrectedBaseHeadPlacement.two v (j+1) true false pre z
  dsimp only at S col
  have c0 : BaseCorrectedTwoOneShortEvenSites.contains r 0 ↔ D 0 :=
    (BaseCorrectedTwoOneShortEvenSitesPolygons.part0 r F).trans (poly 0).symm
  have c1 : BaseCorrectedTwoOneShortEvenSites.contains r 1 ↔ D 1 :=
    (BaseCorrectedTwoOneShortEvenSitesPolygons.part1 r F).trans (poly 1).symm
  have c2 : BaseCorrectedTwoOneShortEvenSites.contains r 2 ↔ D 2 :=
    (BaseCorrectedTwoOneShortEvenSitesPolygons.part2 r F).trans (poly 2).symm
  have c3 : BaseCorrectedTwoOneShortEvenSites.contains r 3 ↔ D 3 :=
    (BaseCorrectedTwoOneShortEvenSitesPolygons.part3 r F).trans (poly 3).symm
  have c4 : BaseCorrectedTwoOneShortEvenSites.contains r 4 ↔ D 4 :=
    (BaseCorrectedTwoOneShortEvenSitesPolygons.part4 r F).trans (poly 4).symm
  have c5 : BaseCorrectedTwoOneShortEvenSites.contains r 5 ↔ D 5 :=
    (BaseCorrectedTwoOneShortEvenSitesPolygons.part5 r F).trans (poly 5).symm
  have c6 : BaseCorrectedTwoOneShortEvenSites.contains r 6 ↔ D 6 :=
    (BaseCorrectedTwoOneShortEvenSitesPolygons.part6 r F).trans (poly 6).symm
  have c7 : BaseCorrectedTwoOneShortEvenSites.contains r 7 ↔ D 7 :=
    (BaseCorrectedTwoOneShortEvenSitesPolygons.part7 r F).trans (poly 7).symm
  have c8 : BaseCorrectedTwoOneShortEvenSites.contains r 8 ↔ D 8 :=
    (BaseCorrectedTwoOneShortEvenSitesPolygons.part8 r F).trans (poly 8).symm
  have c10 : BaseCorrectedTwoOneShortEvenSites.contains r 10 ↔ CorrectedBaseEnds.strip r.d (copies N false) (z-(start g true+g.b)) :=
    (BaseCorrectedTwoOneShortEvenSitesPolygons.part10 r).trans st10.symm
  have c11 : BaseCorrectedTwoOneShortEvenSites.contains r 11 ↔ CorrectedBaseEnds.strip r.d (copies N false) (z-(start g true+g.a+((0,-2):Site))) :=
    (BaseCorrectedTwoOneShortEvenSitesPolygons.part11 r).trans st11.symm
  change r.d=(((j+1) : ℕ):ℤ)+2 at den
  rw [den] at c10 c11
  have covered := BaseCorrectedTwoOneShortEvenSites.coverage r F
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c10, c11] at covered
  change z∈shift _ _ ↔ D 0
  rw [S,col]
  change (CorrectedBasePieces.four D ∨ _ ∨ _ ∨ _) ↔ _
  unfold CorrectedBasePieces.four
  unfold strips
  simpa only [or_assoc,or_left_comm,or_comm] using covered.symm

end FLatticePaper.Tiles.BaseCorrectedTwoOneShortEvenSitesChild
