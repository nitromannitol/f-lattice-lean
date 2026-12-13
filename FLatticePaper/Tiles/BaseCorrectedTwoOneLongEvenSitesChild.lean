import FLatticePaper.Tiles.BaseCorrectedTwoOneLongEvenSitesFrame
import FLatticePaper.Tiles.BaseCorrectedTwoOneLongEvenSitesPolygons
import FLatticePaper.Tiles.BaseCorrectedTwoOneLongEvenSitesBoundary
import FLatticePaper.Tiles.CorrectedBaseTransport
import FLatticePaper.Tiles.CorrectedBaseSourceForms
import FLatticePaper.Tiles.CorrectedMixedBasePlacement

/-! The native source union and both of its inclusions at physical sites of this base exit. -/

namespace FLatticePaper.Tiles.BaseCorrectedTwoOneLongEvenSitesChild

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily LCorrecProps LCorrecRecursion CorrectedEvenPlacement CorrectedPlacementFrames
open CorrectedRegisterWords CorrectedRegisterDiagram CorrectedDomainLattice CorrectedWordCoverage
open CorrectedPlacedDiagram CorrectedChildColumns CorrectedColumnRuns CorrectedBaseHeadPlacement
open CorrectedBasePieces

theorem at_word (v : Word) (j : ℕ) (pre : stemPrefix v=List.replicate (j+1) Digit.two++[exit true]) (z : Site) (parity : CorrectedCellsBands.oddSite z=false) :
    CorrectedBaseTransport.Shows v true true z := by
  let w : Word := List.replicate (j+1) Digit.two
  let P := parentsAt w
  let p := P.current .odd
  let N := length v
  let g := periods v
  let r := register P true N (chart p (representative z))
  let D := fun i => (diagram g N true 1 true i).mem z
  let Q := fun i => CorrectedRegisterFaces.exact ((corrected r true 1 true i).probe r false 2)
  have hn : 0<N := Nat.succ_pos _
  have prev : -(parentsAt w).odd.det (parentsAt w).even=1 := by simp [w,BaseTileProps.parents_two,Fraction.det]
  have F : BaseCorrectedTwoOneLongEvenSites.Frame r := BaseCorrectedTwoOneLongEvenSitesFrame.at_word j N hn (representative z) (representative_even z)
  have positive : 0<r.M := by have h0 := F.f0; have h1 := F.f9; omega
  have orient (i : Fin 10) : let bb := diagram g N true 1 true i.val
      CorrectedPhysicalFaces.Aligned bb.a bb.b 2 := by
    have pre' : stemPrefix v=(Digit.two::List.replicate j .two)++[exit true] := by simpa only [List.replicate_succ] using pre
    exact CorrectedPlacedSectors.word .two _ v true true 1 pre' i
  have poly (i : Fin 10) : D i.val ↔ Q i.val := by
    have H := CorrectedBaseTransport.polygon v w true true 2 pre prev z i (orient i) positive
    dsimp only at H
    rw [parity] at H; exact H
  have read := CorrectedBaseProjection.word v w true pre z
  change CorrectedBaseProjection.Reading r g (orientation true (-(parentsAt w).odd.det (parentsAt w).even)) N z (CorrectedCellsBands.oddSite z) at read
  rw [prev,parity] at read
  obtain ⟨arith,den⟩ := CorrectedBaseArithmetic.two (j+1) N hn true (chart p (representative z))
  have st10 := BaseCorrectedTwoOneLongEvenSitesBoundary.strip10 r g N hn z read arith.numerator arith.scale
  have st11 := BaseCorrectedTwoOneLongEvenSitesBoundary.strip11 r g N hn z read arith.numerator arith.scale
  have nonbase : ¬IsBase (stemPrefix v) := by
    rw [pre]; exact CorrectedMixedBasePlacement.nonbase false true j (by decide)
  have S := CorrectedBaseSourceForms.regular v w true true pre nonbase prev z
  have col := CorrectedBaseHeadPlacement.two v (j+1) true true pre z
  dsimp only at S col
  have c0 : BaseCorrectedTwoOneLongEvenSites.contains r 0 ↔ D 0 :=
    (BaseCorrectedTwoOneLongEvenSitesPolygons.part0 r F).trans (poly 0).symm
  have c9 : BaseCorrectedTwoOneLongEvenSites.contains r 9 ↔ D 9 :=
    (BaseCorrectedTwoOneLongEvenSitesPolygons.part9 r F).trans (poly 9).symm
  have c1 : BaseCorrectedTwoOneLongEvenSites.contains r 1 ↔ D 1 :=
    (BaseCorrectedTwoOneLongEvenSitesPolygons.part1 r F).trans (poly 1).symm
  have c2 : BaseCorrectedTwoOneLongEvenSites.contains r 2 ↔ D 2 :=
    (BaseCorrectedTwoOneLongEvenSitesPolygons.part2 r F).trans (poly 2).symm
  have c3 : BaseCorrectedTwoOneLongEvenSites.contains r 3 ↔ D 3 :=
    (BaseCorrectedTwoOneLongEvenSitesPolygons.part3 r F).trans (poly 3).symm
  have c4 : BaseCorrectedTwoOneLongEvenSites.contains r 4 ↔ D 4 :=
    (BaseCorrectedTwoOneLongEvenSitesPolygons.part4 r F).trans (poly 4).symm
  have c5 : BaseCorrectedTwoOneLongEvenSites.contains r 5 ↔ D 5 :=
    (BaseCorrectedTwoOneLongEvenSitesPolygons.part5 r F).trans (poly 5).symm
  have c6 : BaseCorrectedTwoOneLongEvenSites.contains r 6 ↔ D 6 :=
    (BaseCorrectedTwoOneLongEvenSitesPolygons.part6 r F).trans (poly 6).symm
  have c7 : BaseCorrectedTwoOneLongEvenSites.contains r 7 ↔ D 7 :=
    (BaseCorrectedTwoOneLongEvenSitesPolygons.part7 r F).trans (poly 7).symm
  have c8 : BaseCorrectedTwoOneLongEvenSites.contains r 8 ↔ D 8 :=
    (BaseCorrectedTwoOneLongEvenSitesPolygons.part8 r F).trans (poly 8).symm
  have c10 : BaseCorrectedTwoOneLongEvenSites.contains r 10 ↔ CorrectedBaseEnds.strip r.d (copies N true) (z-(start g true+g.b)) :=
    (BaseCorrectedTwoOneLongEvenSitesPolygons.part10 r).trans st10.symm
  have c11 : BaseCorrectedTwoOneLongEvenSites.contains r 11 ↔ CorrectedBaseEnds.strip r.d (copies N true) (z-(start g true+g.a+((0,-2):Site))) :=
    (BaseCorrectedTwoOneLongEvenSitesPolygons.part11 r).trans st11.symm
  change r.d=(((j+1) : ℕ):ℤ)+2 at den
  rw [den] at c10 c11
  have covered := BaseCorrectedTwoOneLongEvenSites.coverage r F
  rw [c0, c9, c1, c2, c3, c4, c5, c6, c7, c8, c10, c11] at covered
  change z∈shift _ _ ↔ D 0 ∨ D 9
  rw [S,col]
  change (CorrectedBasePieces.four D ∨ _ ∨ _ ∨ _) ↔ _
  unfold CorrectedBasePieces.four
  unfold strips
  simpa only [or_assoc,or_left_comm,or_comm] using covered.symm

end FLatticePaper.Tiles.BaseCorrectedTwoOneLongEvenSitesChild
