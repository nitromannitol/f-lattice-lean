import FLatticePaper.Tiles.AlternateBoundaryIntersection
import FLatticePaper.Tiles.CellRealizationReduction
import FLatticePaper.Tiles.SimpleCellConnectedComplement

/-! Exact remaining connected-complement condition for an even [two,one,one] candidate. -/
namespace FLatticePaper.Tiles.AlternateEvenTwoOneOneCoverCondition
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open StandardClause AlternateBoundaryIntersection

def required : Finset GInt := evenBoundaryPiece [Digit.two,Digit.one,Digit.one]
def domain : Finset GInt :=
  JointFamilyPaper.paperJointData.altBdry (some [Digit.two,Digit.one,Digit.one]) false
def aperture : Finset GInt := {(-4,12),(-4,13),(-4,14),(-4,15),(-4,16),(-4,17)}
def candidate : CellTile := cellTileOf required \ aperture

/-- These exact properties of the compact candidate imply the literal simple realization. -/
theorem realization_if_candidate_certified
    (hn : candidate.Nonempty) (hcheck : ∀ v, ¬ CheckerboardAt candidate v)
    (hconn : EdgeConnected candidate)
    (hext : ∀ x ∉ candidate, ∀ y ∉ candidate, Relation.ReflTransGen
      (fun a b : GInt => a ∉ candidate ∧ b ∉ candidate ∧ CellAdj a b) x y)
    (hintersection : candidate.vertices ∩ domain = required) :
    ∃ T : CellTile, IsSimpleTile T ∧
      T.vertices ∩ JointFamilyPaper.paperJointData.altBdry (some [Digit.two,Digit.one,Digit.one]) false =
        evenBoundaryPiece [Digit.two,Digit.one,Digit.one] := by
  exact ⟨candidate,SimpleCellConnectedComplement.simple_of_edgeConnected_complement hn hcheck hconn hext,
    hintersection⟩

end FLatticePaper.Tiles.AlternateEvenTwoOneOneCoverCondition
