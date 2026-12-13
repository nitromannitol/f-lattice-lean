import FLatticePaper.Tiles.BaseCorrectedThreeTwoShortOddSitesFrame
import FLatticePaper.Tiles.BaseCorrectedThreeTwoShortOddSitesPolygons
import FLatticePaper.Tiles.BaseCorrectedThreeTwoShortOddSitesBoundary
import FLatticePaper.Tiles.CorrectedBaseTransport
import FLatticePaper.Tiles.CorrectedBaseSourceForms
import FLatticePaper.Tiles.CorrectedMixedBasePlacement

/-! The native source union and both of its inclusions at physical sites of this base exit. -/

namespace FLatticePaper.Tiles.BaseCorrectedThreeTwoShortOddSitesChild

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily LCorrecProps LCorrecRecursion CorrectedEvenPlacement CorrectedPlacementFrames
open CorrectedRegisterWords CorrectedRegisterDiagram CorrectedDomainLattice CorrectedWordCoverage
open CorrectedPlacedDiagram CorrectedChildColumns CorrectedColumnRuns CorrectedBaseHeadPlacement
open CorrectedBasePieces

theorem at_word (v : Word) (j : ℕ) (pre : stemPrefix v=List.replicate (j+1) Digit.three++[exit false]) (z : Site) (parity : CorrectedCellsBands.oddSite z=true) :
    CorrectedBaseTransport.Shows v false false z := by
  let w : Word := List.replicate (j+1) Digit.three
  let P := parentsAt w
  let p := P.current .odd
  let N := length v
  let g := periods v
  let r := register P false N (chart p (representative z))
  let D := fun i => (diagram g N false 1 false i).mem z
  let Q := fun i => CorrectedRegisterFaces.exact ((corrected r false 1 false i).probe r true 0)
  have hn : 0<N := Nat.succ_pos _
  have prev : -(parentsAt w).odd.det (parentsAt w).even=1 := by simp [w,BaseTileProps.parents_three,Fraction.det]
  have F : BaseCorrectedThreeTwoShortOddSites.Frame r := BaseCorrectedThreeTwoShortOddSitesFrame.at_word j N hn (representative z) (representative_even z)
  have positive : 0<r.M := by have h0 := F.f0; have h1 := F.f10; omega
  have orient (i : Fin 10) : let bb := diagram g N false 1 false i.val
      CorrectedPhysicalFaces.Aligned bb.a bb.b 0 := by
    have pre' : stemPrefix v=(Digit.three::List.replicate j .three)++[exit false] := by simpa only [List.replicate_succ] using pre
    exact CorrectedPlacedSectors.word .three _ v false false 1 pre' i
  have poly (i : Fin 10) : D i.val ↔ Q i.val := by
    have H := CorrectedBaseTransport.polygon v w false false 0 pre prev z i (orient i) positive
    dsimp only at H
    rw [parity] at H; exact H
  have read := CorrectedBaseProjection.word v w false pre z
  change CorrectedBaseProjection.Reading r g (orientation false (-(parentsAt w).odd.det (parentsAt w).even)) N z (CorrectedCellsBands.oddSite z) at read
  rw [prev,parity] at read
  have ends := BaseCorrectedThreeTwoShortOddSitesBoundary.ends r g N hn z read positive
  have nonbase : ¬IsBase (stemPrefix v) := by
    rw [pre]; exact CorrectedMixedBasePlacement.nonbase true false j (by decide)
  have S := CorrectedBaseSourceForms.regular v w false false pre nonbase prev z
  have col := CorrectedBaseHeadPlacement.three v j false false pre z
  dsimp only at S col
  have c0 : BaseCorrectedThreeTwoShortOddSites.contains r 0 ↔ D 0 :=
    (BaseCorrectedThreeTwoShortOddSitesPolygons.part0 r F).trans (poly 0).symm
  have c1 : BaseCorrectedThreeTwoShortOddSites.contains r 1 ↔ D 1 :=
    (BaseCorrectedThreeTwoShortOddSitesPolygons.part1 r F).trans (poly 1).symm
  have c2 : BaseCorrectedThreeTwoShortOddSites.contains r 2 ↔ D 2 :=
    (BaseCorrectedThreeTwoShortOddSitesPolygons.part2 r F).trans (poly 2).symm
  have c3 : BaseCorrectedThreeTwoShortOddSites.contains r 3 ↔ D 3 :=
    (BaseCorrectedThreeTwoShortOddSitesPolygons.part3 r F).trans (poly 3).symm
  have c4 : BaseCorrectedThreeTwoShortOddSites.contains r 4 ↔ D 4 :=
    (BaseCorrectedThreeTwoShortOddSitesPolygons.part4 r F).trans (poly 4).symm
  have c5 : BaseCorrectedThreeTwoShortOddSites.contains r 5 ↔ D 5 :=
    (BaseCorrectedThreeTwoShortOddSitesPolygons.part5 r F).trans (poly 5).symm
  have c6 : BaseCorrectedThreeTwoShortOddSites.contains r 6 ↔ D 6 :=
    (BaseCorrectedThreeTwoShortOddSitesPolygons.part6 r F).trans (poly 6).symm
  have c7 : BaseCorrectedThreeTwoShortOddSites.contains r 7 ↔ D 7 ∧ holes g false (copies N false) z :=
    (BaseCorrectedThreeTwoShortOddSitesPolygons.part7 r F).trans (and_congr (poly 7).symm ends.symm)
  have c8 : BaseCorrectedThreeTwoShortOddSites.contains r 8 ↔ D 8 ∧ holes g false (copies N false) z :=
    (BaseCorrectedThreeTwoShortOddSitesPolygons.part8 r F).trans (and_congr (poly 8).symm ends.symm)
  have covered := BaseCorrectedThreeTwoShortOddSites.coverage r F
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8] at covered
  change z∈shift _ _ ↔ D 0
  rw [S,col]
  change (CorrectedBasePieces.four D ∨ _ ∨ _ ∨ _) ↔ _
  unfold CorrectedBasePieces.four
  simpa only [or_and_right,or_assoc,or_left_comm,or_comm] using covered.symm

end FLatticePaper.Tiles.BaseCorrectedThreeTwoShortOddSitesChild
