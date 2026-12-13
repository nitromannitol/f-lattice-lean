import FLatticePaper.Tiles.LiteralOneTwo.Terra1OddOneTwoOrderedDispatcher
import FLatticePaper.Tiles.FixedInterfaceExact

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace FLatticePaper.Tiles.Terra1OddOneTwoP0Q3Sites
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause StandardBoundary BoundaryWalks SurgicalWeak SiteStrings SiteInduction
open ChildGlue MixedOverlapStrings MixedCompatWalks FixedNonbase FixedInterfaceExact

abbrev node : Word := [Digit.one, Digit.two]
abbrev a : Site := (oddP node).getD 0 0
abbrev b : Site := (oddQ node).getD 3 0

/-- The literal row checks every site of the odd parent, not only boundary vertices. -/
private def row : Prop :=
  ∀ x ∈ oddTile [Digit.one], x + a - b ∈ evenTile [] →
    x ∈ oddStr [Digit.one] 2 ∧ x + a - b ∈ evenStr [] 0

private instance : Decidable row := by
  unfold row
  change Decidable (∀ x ∈ oddTile [Digit.one], x + a - b ∈ evenTile [] →
    x ∈ strPart (oddTile [Digit.one]) (hWordOf [Digit.one] false) (vWordOf [Digit.one] false) 2 ∧
    x + a - b ∈ strPart (evenTile []) (hWordOf [] true) (vWordOf [] true) 0)
  infer_instance

private theorem literal_row : row := by decide +kernel

theorem placement_and_strands : a = (0,0) ∧ b = (0,8) ∧
    opposite (stringSide 2) = stringSide 0 ∧
    a + F2Word.sum (oddBottom [Digit.one]) + F2Word.sum (oddRight [Digit.one]) = (8,10) :=
  ⟨Terra1OddOneTwoRemainingPhysical.p0, Terra1OddOneTwoOrderedDispatcher.literal_anchors.2.2.2.2.1, rfl,
    Terra1OddOneTwoOrderedDispatcher.literal_anchors.2.2.1⟩

/-- Every common placed site lies on the actual top/bottom opposite strands. -/
theorem on_sites : OnSites [Digit.one] [] a b 2 0 := by
  intro z hp hq
  rw [AltItem5.mem_shiftS_iff'] at hp hq
  change z - b ∈ evenTile [] at hq
  have hs := literal_row (z - a) hp (by simpa only [sub_add_cancel] using hq)
  simpa only [sub_add_cancel] using hs

/-- The full site intersection, independently of which sites are edge endpoints. -/
theorem full_sites :
    shiftS (tOddSet [Digit.one]) a ∩ shiftS (tEvenSet []) b =
      shiftS (oddStr [Digit.one] 2) a ∩ shiftS (evenStr [] 0) b :=
  FixedInterfaceExact.sites_eq on_sites

/-- The physical shared edges are exactly the matched strand-endpoint edges. -/
theorem full_edges :
    sharedEdges (shift (cellTileOf (oddTile [Digit.one])) a)
      (shift (cellTileOf (evenTile [])) b) =
    endpointEdges (shift (cellTileOf (oddTile [Digit.one])) a) (shiftS (oddStr [Digit.one] 2) a) ∩
      (fun e : Site × Site => (e.2,e.1)) ⁻¹'
        endpointEdges (shift (cellTileOf (evenTile [])) b) (shiftS (evenStr [] 0) b) :=
  FixedInterfaceExact.edges_eq on_sites

/-- The separate checked physical list follows both actual placed boundary paths. -/
theorem directed_order :
    (Terra1OddOneTwoPhysicalDispatcher.oddBlock 0 3).Sublist
      (Terra1OddOneTwoOrderedDispatcher.oddPath 0 3) ∧
    (Terra1OddOneTwoPhysicalDispatcher.evenBlock 0 3).Sublist
      (Terra1OddOneTwoOrderedDispatcher.evenPath 0 3) :=
  Terra1OddOneTwoOrderedDispatcher.row03
end FLatticePaper.Tiles.Terra1OddOneTwoP0Q3Sites
