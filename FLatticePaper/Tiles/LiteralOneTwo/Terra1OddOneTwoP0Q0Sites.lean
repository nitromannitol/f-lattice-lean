import FLatticePaper.Tiles.LiteralOneTwo.Terra1OddOneTwoOrderedDispatcher
import FLatticePaper.Tiles.FixedInterfaceExact

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace FLatticePaper.Tiles.Terra1OddOneTwoP0Q0Sites
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause StandardBoundary BoundaryWalks SurgicalWeak SiteStrings SiteInduction
open ChildGlue MixedOverlapStrings MixedCompatWalks FixedNonbase FixedInterfaceExact

abbrev node : Word := [Digit.one, Digit.two]
abbrev a : Site := (oddP node).getD 0 0
abbrev b : Site := (oddQ node).getD 0 0

/-- The literal row checks every site of the odd parent, not only boundary vertices. -/
private def row : Prop :=
  ∀ x ∈ oddTile [Digit.one], x + a - b ∈ evenTile [] →
    x ∈ oddStr [Digit.one] 3 ∧ x + a - b ∈ evenStr [] 1

private instance : Decidable row := by
  unfold row
  change Decidable (∀ x ∈ oddTile [Digit.one], x + a - b ∈ evenTile [] →
    x ∈ strPart (oddTile [Digit.one]) (hWordOf [Digit.one] false) (vWordOf [Digit.one] false) 3 ∧
    x + a - b ∈ strPart (evenTile []) (hWordOf [] true) (vWordOf [] true) 1)
  infer_instance

private theorem literal_row : row := by decide +kernel

theorem placement_and_strands : a = (0,0) ∧ b = (10,4) ∧
    opposite (stringSide 3) = stringSide 1 :=
  ⟨Terra1OddOneTwoRemainingPhysical.p0, Terra1OddOneTwoRemainingPhysical.q0, rfl⟩

/-- Every common placed site lies on the actual right/left opposite strands. -/
theorem on_sites : OnSites [Digit.one] [] a b 3 1 := by
  intro z hp hq
  rw [AltItem5.mem_shiftS_iff'] at hp hq
  change z - b ∈ evenTile [] at hq
  have hs := literal_row (z - a) hp (by simpa only [sub_add_cancel] using hq)
  simpa only [sub_add_cancel] using hs

/-- The full site intersection, independently of which sites are edge endpoints. -/
theorem full_sites :
    shiftS (tOddSet [Digit.one]) a ∩ shiftS (tEvenSet []) b =
      shiftS (oddStr [Digit.one] 3) a ∩ shiftS (evenStr [] 1) b :=
  FixedInterfaceExact.sites_eq on_sites

/-- The physical shared edges are exactly the matched strand-endpoint edges. -/
theorem full_edges :
    sharedEdges (shift (cellTileOf (oddTile [Digit.one])) a)
      (shift (cellTileOf (evenTile [])) b) =
    endpointEdges (shift (cellTileOf (oddTile [Digit.one])) a) (shiftS (oddStr [Digit.one] 3) a) ∩
      (fun e : Site × Site => (e.2,e.1)) ⁻¹'
        endpointEdges (shift (cellTileOf (evenTile [])) b) (shiftS (evenStr [] 1) b) :=
  FixedInterfaceExact.edges_eq on_sites

/-- The separate checked physical list follows both actual placed boundary paths. -/
theorem directed_order :
    (Terra1OddOneTwoPhysicalDispatcher.oddBlock 0 0).Sublist
      (Terra1OddOneTwoOrderedDispatcher.oddPath 0 0) ∧
    (Terra1OddOneTwoPhysicalDispatcher.evenBlock 0 0).Sublist
      (Terra1OddOneTwoOrderedDispatcher.evenPath 0 0) :=
  Terra1OddOneTwoOrderedDispatcher.row00
end FLatticePaper.Tiles.Terra1OddOneTwoP0Q0Sites
