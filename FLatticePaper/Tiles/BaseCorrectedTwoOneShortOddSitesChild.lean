import FLatticePaper.Tiles.BaseCorrectedTwoOneShortOddSitesFrame
import FLatticePaper.Tiles.BaseCorrectedTwoOneShortOddSitesPolygons
import FLatticePaper.Tiles.BaseCorrectedTwoOneShortOddSitesBoundary
import FLatticePaper.Tiles.CorrectedBaseTransport
import FLatticePaper.Tiles.CorrectedBaseSourceForms
import FLatticePaper.Tiles.CorrectedMixedBasePlacement

/-! The native source union and both of its inclusions at physical sites of this base exit. -/

namespace FLatticePaper.Tiles.BaseCorrectedTwoOneShortOddSitesChild

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily LCorrecProps LCorrecRecursion CorrectedEvenPlacement CorrectedPlacementFrames
open CorrectedRegisterWords CorrectedRegisterDiagram CorrectedDomainLattice CorrectedWordCoverage
open CorrectedPlacedDiagram CorrectedChildColumns CorrectedColumnRuns CorrectedBaseHeadPlacement
open CorrectedBasePieces

theorem at_word (v : Word) (j : ℕ) (pre : stemPrefix v=List.replicate (j+1) Digit.two++[exit true]) (z : Site) (parity : CorrectedCellsBands.oddSite z=true) :
    CorrectedBaseTransport.Shows v true false z := by
  let w : Word := List.replicate (j+1) Digit.two
  let P := parentsAt w
  let p := P.current .odd
  let N := length v
  let g := periods v
  let r := register P true N (chart p (representative z))
  let D := fun i => (diagram g N true 1 false i).mem z
  let Q := fun i => CorrectedRegisterFaces.exact ((corrected r true 1 false i).probe r true 2)
  have hn : 0<N := Nat.succ_pos _
  have prev : -(parentsAt w).odd.det (parentsAt w).even=1 := by simp [w,BaseTileProps.parents_two,Fraction.det]
  have F : BaseCorrectedTwoOneShortOddSites.Frame r := BaseCorrectedTwoOneShortOddSitesFrame.at_word j N hn (representative z) (representative_even z)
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
  have st10 := BaseCorrectedTwoOneShortOddSitesBoundary.strip10 r g N hn z read arith.numerator arith.scale
  have st11 := BaseCorrectedTwoOneShortOddSitesBoundary.strip11 r g N hn z read arith.numerator arith.scale
  have nonbase : ¬IsBase (stemPrefix v) := by
    rw [pre]; exact CorrectedMixedBasePlacement.nonbase false true j (by decide)
  have S := CorrectedBaseSourceForms.regular v w true false pre nonbase prev z
  have col := CorrectedBaseHeadPlacement.two v (j+1) true false pre z
  dsimp only at S col
  have c0 : BaseCorrectedTwoOneShortOddSites.contains r 0 ↔ D 0 :=
    (BaseCorrectedTwoOneShortOddSitesPolygons.part0 r F).trans (poly 0).symm
  have c1 : BaseCorrectedTwoOneShortOddSites.contains r 1 ↔ D 1 :=
    (BaseCorrectedTwoOneShortOddSitesPolygons.part1 r F).trans (poly 1).symm
  have c2 : BaseCorrectedTwoOneShortOddSites.contains r 2 ↔ D 2 :=
    (BaseCorrectedTwoOneShortOddSitesPolygons.part2 r F).trans (poly 2).symm
  have c3 : BaseCorrectedTwoOneShortOddSites.contains r 3 ↔ D 3 :=
    (BaseCorrectedTwoOneShortOddSitesPolygons.part3 r F).trans (poly 3).symm
  have c4 : BaseCorrectedTwoOneShortOddSites.contains r 4 ↔ D 4 :=
    (BaseCorrectedTwoOneShortOddSitesPolygons.part4 r F).trans (poly 4).symm
  have c5 : BaseCorrectedTwoOneShortOddSites.contains r 5 ↔ D 5 :=
    (BaseCorrectedTwoOneShortOddSitesPolygons.part5 r F).trans (poly 5).symm
  have c6 : BaseCorrectedTwoOneShortOddSites.contains r 6 ↔ D 6 :=
    (BaseCorrectedTwoOneShortOddSitesPolygons.part6 r F).trans (poly 6).symm
  have c7 : BaseCorrectedTwoOneShortOddSites.contains r 7 ↔ D 7 :=
    (BaseCorrectedTwoOneShortOddSitesPolygons.part7 r F).trans (poly 7).symm
  have c8 : BaseCorrectedTwoOneShortOddSites.contains r 8 ↔ D 8 :=
    (BaseCorrectedTwoOneShortOddSitesPolygons.part8 r F).trans (poly 8).symm
  have c10 : BaseCorrectedTwoOneShortOddSites.contains r 10 ↔ CorrectedBaseEnds.strip r.d (copies N false) (z-(start g true+g.b)) :=
    (BaseCorrectedTwoOneShortOddSitesPolygons.part10 r).trans st10.symm
  have c11 : BaseCorrectedTwoOneShortOddSites.contains r 11 ↔ CorrectedBaseEnds.strip r.d (copies N false) (z-(start g true+g.a+((0,-2):Site))) :=
    (BaseCorrectedTwoOneShortOddSitesPolygons.part11 r).trans st11.symm
  change r.d=(((j+1) : ℕ):ℤ)+2 at den
  rw [den] at c10 c11
  have covered := BaseCorrectedTwoOneShortOddSites.coverage r F
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c10, c11] at covered
  change z∈shift _ _ ↔ D 0
  rw [S,col]
  change (CorrectedBasePieces.four D ∨ _ ∨ _ ∨ _) ↔ _
  unfold CorrectedBasePieces.four
  unfold strips
  simpa only [or_assoc,or_left_comm,or_comm] using covered.symm

end FLatticePaper.Tiles.BaseCorrectedTwoOneShortOddSitesChild
