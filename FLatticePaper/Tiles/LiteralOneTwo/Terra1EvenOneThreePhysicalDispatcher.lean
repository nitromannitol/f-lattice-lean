import FLatticePaper.Tiles.LiteralOneTwo.Terra1OddOneTwoPhysicalDispatcher
import FLatticePaper.Tiles.LiteralOneTwo.Terra1OddOneTwoSwapAllPlacements
import FLatticePaper.Tiles.OrderedContactRotation

set_option maxRecDepth 4096

namespace FLatticePaper.Tiles.Terra1EvenOneThreePhysicalDispatcher
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SurgicalWeak JointRot ChildGlue BoundaryTransport BoundaryWalks
open ThreeOneOddOrderedDispatch
open Terra1OddOneTwoSwapAllPlacements

/-- The phase-one source-to-target maps and the inverse target P lookup. -/
def sourceJ (p : Fin 4) : Fin 4 := RotationOffsets.oddQToEvenP true p

theorem index_inverse (p : Fin 4) (q : Fin 2) :
    RotationOffsets.oddPToEvenQ true q = q ∧
    RotationOffsets.oddQToEvenP true (sourceJ p) = p := by
  constructor
  · fin_cases q <;> rfl
  · fin_cases p <;> rfl

abbrev targetPCells (p : Fin 4) : CellTile :=
  shift (cellTileOf (oddTile [])) ((evenP target).getD p.val 0)
abbrev targetQCells (q : Fin 2) : CellTile :=
  shift (cellTileOf (evenTile [Digit.one])) ((evenQ target).getD q.val 0)

/-- Source even-directed lists turn into actual target P-directed lists. -/
def targetPBlock (p : Fin 4) (q : Fin 2) : List (Site × Site) :=
  (Terra1OddOneTwoPhysicalDispatcher.evenBlock q (sourceJ p)).map (transE turnOffset ∘ rotE)

/-- Source odd-directed lists turn into actual target Q-directed lists. -/
def targetQBlock (p : Fin 4) (q : Fin 2) : List (Site × Site) :=
  (Terra1OddOneTwoPhysicalDispatcher.oddBlock q (sourceJ p)).map (transE turnOffset ∘ rotE)

/-- Quarter-turn and translation preserve exact reversal of both directed lists. -/
theorem reverse_order (p : Fin 4) (q : Fin 2) :
    targetPBlock p q = reverseEdges (targetQBlock p q) := by
  simp [targetPBlock, targetQBlock, Terra1OddOneTwoPhysicalDispatcher.evenBlock,
    reverseEdges, List.map_reverse, List.map_map, Function.comp_def, edgeRev, transE, rotE]

/-- The two actual placed copies at every target-indexed pair. -/
theorem target_copies (p : Fin 4) (q : Fin 2) :
    shift (rotCells (Terra1OddOneTwoPhysicalDispatcher.oddCells q)) turnOffset = targetQCells q ∧
    shift (rotCells (Terra1OddOneTwoPhysicalDispatcher.evenCells (sourceJ p))) turnOffset = targetPCells p := by
  have hq := all_p_copies q
  have hp := all_q_copies (sourceJ p)
  rw [(index_inverse p q).1] at hq
  rw [(index_inverse p q).2] at hp
  exact ⟨hq, hp⟩

/-- Both physical target predicates for the affine image of an arbitrary source edge. -/
theorem turned_edge_iff (p : Fin 4) (q : Fin 2) (e : Site × Site) :
    (transE turnOffset (rotE e) ∈ (targetQCells q).boundaryEdges ∧
      ((transE turnOffset (rotE e)).2, (transE turnOffset (rotE e)).1) ∈
        (targetPCells p).boundaryEdges) ↔
      e ∈ Terra1OddOneTwoPhysicalDispatcher.oddBlock q (sourceJ p) := by
  change (transE turnOffset (rotE e) ∈ CellTile.boundaryEdges (targetQCells q) ∧
    edgeRev (transE turnOffset (rotE e)) ∈ CellTile.boundaryEdges (targetPCells p)) ↔ _
  rw [← (target_copies p q).1, ← (target_copies p q).2, OrderedContactRotation.shared_edge]
  exact (Terra1OddOneTwoPhysicalDispatcher.odd_physical_iff q (sourceJ p) e).symm

/-- Exact Q-directed membership for every target edge via the affine inverse. -/
theorem target_q_physical_iff (p : Fin 4) (q : Fin 2) (e : Site × Site) :
    e ∈ targetQBlock p q ↔ e ∈ (targetQCells q).boundaryEdges ∧
      (e.2,e.1) ∈ (targetPCells p).boundaryEdges := by
  let inv (z : Site) : Site := rotR (z - turnOffset)
  have hinv (z : Site) : rotI (inv z) + turnOffset = z := by
    ext <;> simp [inv, rotI, rotR, Prod.fst_sub, Prod.snd_sub]
  let e0 : Site × Site := (inv e.1, inv e.2)
  have he0 : transE turnOffset (rotE e0) = e := by
    apply Prod.ext <;> simp [transE, rotE, e0, hinv]
  rw [← he0, turned_edge_iff]
  unfold targetQBlock
  rw [List.mem_map]
  constructor
  · rintro ⟨a, ha, h⟩
    have hi : Function.Injective (transE turnOffset ∘ rotE) :=
      (transE_injective _).comp rotE_injective
    exact hi h ▸ ha
  · intro h
    exact ⟨e0, h, rfl⟩

/-- Exact P-directed target membership in the opposite direction. -/
theorem target_p_physical_iff (p : Fin 4) (q : Fin 2) (e : Site × Site) :
    e ∈ targetPBlock p q ↔ e ∈ (targetPCells p).boundaryEdges ∧
      (e.2,e.1) ∈ (targetQCells q).boundaryEdges := by
  rw [reverse_order, mem_reverseEdges, target_q_physical_iff]
  simp only [Prod.mk.eta, and_comm]

/-- The two exact empty target pairs, in both physical directions. -/
theorem empty_rows :
    targetPBlock 3 0 = [] ∧ targetQBlock 3 0 = [] ∧
    targetPBlock 0 1 = [] ∧ targetQBlock 0 1 = [] := by
  change (Terra1OddOneTwoPhysicalDispatcher.evenBlock 0 1).map (transE turnOffset ∘ rotE) = [] ∧
    (Terra1OddOneTwoPhysicalDispatcher.oddBlock 0 1).map (transE turnOffset ∘ rotE) = [] ∧
    (Terra1OddOneTwoPhysicalDispatcher.evenBlock 1 2).map (transE turnOffset ∘ rotE) = [] ∧
    (Terra1OddOneTwoPhysicalDispatcher.oddBlock 1 2).map (transE turnOffset ∘ rotE) = []
  simp only [Terra1OddOneTwoPhysicalDispatcher.empty_rows.1,
    Terra1OddOneTwoPhysicalDispatcher.empty_rows.2.1,
    Terra1OddOneTwoPhysicalDispatcher.empty_rows.2.2.1,
    Terra1OddOneTwoPhysicalDispatcher.empty_rows.2.2.2, List.map_nil]
  exact ⟨True.intro, True.intro, True.intro, True.intro⟩

/-- All target-indexed physical interfaces with their exact reversed lists. -/
theorem physical_dispatch (p : Fin 4) (q : Fin 2) :
    targetPBlock p q = reverseEdges (targetQBlock p q) ∧
    (∀ e, e ∈ targetPBlock p q ↔ e ∈ (targetPCells p).boundaryEdges ∧
      (e.2,e.1) ∈ (targetQCells q).boundaryEdges) ∧
    (∀ e, e ∈ targetQBlock p q ↔ e ∈ (targetQCells q).boundaryEdges ∧
      (e.2,e.1) ∈ (targetPCells p).boundaryEdges) :=
  ⟨reverse_order p q, target_p_physical_iff p q, target_q_physical_iff p q⟩

end FLatticePaper.Tiles.Terra1EvenOneThreePhysicalDispatcher
