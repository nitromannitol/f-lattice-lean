import FLatticePaper.Tiles.LiteralOneTwo.Terra1OddOneTwoOrderedDispatcher
import FLatticePaper.Tiles.FixedInterfaceExact

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace FLatticePaper.Tiles.Terra1OddOneTwoP1Q3Sites
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause StandardBoundary BoundaryWalks SurgicalWeak SiteStrings SiteInduction
open ChildGlue MixedOverlapStrings MixedCompatWalks FixedNonbase FixedInterfaceExact

abbrev node : Word := [Digit.one, Digit.two]
abbrev a : Site := (oddP node).getD 1 0
abbrev b : Site := (oddQ node).getD 3 0

/-- The literal row checks every site of the odd parent, not only boundary vertices. -/
private def row : Prop :=
  ∀ x ∈ oddTile [Digit.one], x + a - b ∈ evenTile [] →
    x ∈ oddStr [Digit.one] 1 ∧ x + a - b ∈ evenStr [] 3

private instance : Decidable row := by
  unfold row
  change Decidable (∀ x ∈ oddTile [Digit.one], x + a - b ∈ evenTile [] →
    x ∈ strPart (oddTile [Digit.one]) (hWordOf [Digit.one] false) (vWordOf [Digit.one] false) 1 ∧
    x + a - b ∈ strPart (evenTile []) (hWordOf [] true) (vWordOf [] true) 3)
  infer_instance

private theorem literal_row : row := by decide +kernel

theorem placement_and_strands : a = (4,6) ∧ b = (0,8) ∧
    opposite (stringSide 1) = stringSide 3 ∧
    a + F2Word.sum (oddRight [Digit.one]) = (2,13) ∧
    b + F2Word.sum (evenBottom []) = (3,8) :=
  ⟨Terra1OddOneTwoRemainingPhysical.p1, Terra1OddOneTwoRemainingPhysical.q3, rfl,
    Terra1OddOneTwoOrderedDispatcher.literal_anchors.2.2.2.2.2.2.2.2.1,
    Terra1OddOneTwoOrderedDispatcher.literal_anchors.2.2.2.2.2.2.2.2.2⟩

/-- Every common placed site lies on the actual left/right opposite strands. -/
theorem on_sites : OnSites [Digit.one] [] a b 1 3 := by
  intro z hp hq
  rw [AltItem5.mem_shiftS_iff'] at hp hq
  change z - b ∈ evenTile [] at hq
  have hs := literal_row (z - a) hp (by simpa only [sub_add_cancel] using hq)
  simpa only [sub_add_cancel] using hs

/-- The full site intersection, independently of which sites are edge endpoints. -/
theorem full_sites :
    shiftS (tOddSet [Digit.one]) a ∩ shiftS (tEvenSet []) b =
      shiftS (oddStr [Digit.one] 1) a ∩ shiftS (evenStr [] 3) b :=
  FixedInterfaceExact.sites_eq on_sites

/-- The physical shared edges are exactly the matched strand-endpoint edges. -/
theorem full_edges :
    sharedEdges (shift (cellTileOf (oddTile [Digit.one])) a)
      (shift (cellTileOf (evenTile [])) b) =
    endpointEdges (shift (cellTileOf (oddTile [Digit.one])) a) (shiftS (oddStr [Digit.one] 1) a) ∩
      (fun e : Site × Site => (e.2,e.1)) ⁻¹'
        endpointEdges (shift (cellTileOf (evenTile [])) b) (shiftS (evenStr [] 3) b) :=
  FixedInterfaceExact.edges_eq on_sites

/-- The separate checked physical list follows both actual placed boundary paths. -/
theorem directed_order :
    (Terra1OddOneTwoPhysicalDispatcher.oddBlock 1 3).Sublist
      (Terra1OddOneTwoOrderedDispatcher.oddPath 1 3) ∧
    (Terra1OddOneTwoPhysicalDispatcher.evenBlock 1 3).Sublist
      (Terra1OddOneTwoOrderedDispatcher.evenPath 1 3) :=
  Terra1OddOneTwoOrderedDispatcher.row13
end FLatticePaper.Tiles.Terra1OddOneTwoP1Q3Sites
