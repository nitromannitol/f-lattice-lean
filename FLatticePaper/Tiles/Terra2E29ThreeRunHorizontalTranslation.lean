import FLatticePaper.Tiles.ThreeOneOddOrderedDispatch
import FLatticePaper.Tiles.ThreeOneEvenGrade
import FLatticePaper.Tiles.FixedInterfaceExact
import FLatticePaper.Tiles.BoundaryWalks

/-! The first-exit odd-child reflected horizontal interface translated to even P[2]/Q[0]. -/
namespace FLatticePaper.Tiles.Terra2E29ThreeRunHorizontalTranslation

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause StandardBoundary ChildGlue FixedInterfaceExact BoundaryWalks
open ThreeOneHorizontal ThreeOneOddOrderedDispatch

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def displacement (k : ℕ) : Site := (-denominator k - 1, -1)
def sourceOddAnchor (k : ℕ) : Site := (oddP (exitWord k)).getD 1 0
def sourceEvenAnchor (k : ℕ) : Site := (oddQ (exitWord k)).getD 1 0
def targetOddAnchor (k : ℕ) : Site := (evenP (exitWord k)).getD 2 0
def targetEvenAnchor (k : ℕ) : Site := (evenQ (exitWord k)).getD 0 0
def targetOddCells (k : ℕ) : CellTile := shift (cellTileOf (oddTile (run k))) (targetOddAnchor k)
def targetEvenCells (k : ℕ) : CellTile := shift (cellTileOf (evenTile (run k))) (targetEvenAnchor k)

def targetOddBlock (k : ℕ) : List (GInt × GInt) :=
  (ThreeOneOddOrderedDispatch.oddBlock k (1 : Fin 2) (1 : Fin 4)).map (transE (displacement k))
def targetEvenBlock (k : ℕ) : List (GInt × GInt) := reverseEdges (targetOddBlock k)
def targetOddPath (k : ℕ) : List (GInt × GInt) :=
  edgesFrom (targetOddAnchor k) (oddBottom (run k))
def targetEvenPath (k : ℕ) : List (GInt × GInt) :=
  edgesFrom (targetEvenAnchor k + (F2Word.sum (evenBottom (run k)) + F2Word.sum (evenRight (run k))))
    ((evenBottom (run k)).map Unit4.neg)

/-- The two actual even-child offsets. -/
theorem target_anchors (k : ℕ) :
    targetOddAnchor k = (1, denominator k + 3) ∧ targetEvenAnchor k = (2 * denominator k, 2) := by
  constructor
  · simp [targetOddAnchor, ThreeOneEvenGrade.first_exit_p_offsets]
  · simp [targetEvenAnchor, ThreeOneEvenGrade.first_exit_q_offsets]

/-- The same literal translation carries both checked odd-child anchors to the actual targets. -/
theorem anchor_translation (k : ℕ) :
    targetOddAnchor k = sourceOddAnchor k + displacement k ∧
    targetEvenAnchor k = sourceEvenAnchor k + displacement k := by
  have hp := (ThreeOneReflectedPhysicalJ1.reflected_placements k).1
  have hq := (ThreeOneReflectedPhysicalJ1.reflected_placements k).2.1
  have hp' : sourceOddAnchor k = (denominator k + 2, denominator k + 4) := hp
  have hq' : sourceEvenAnchor k = (3 * denominator k + 1, 3) := hq
  rw [(target_anchors k).1, (target_anchors k).2, hp', hq']
  simp [displacement, Prod.ext_iff]
  all_goals omega

/-- A common translation preserves each placed directed boundary predicate exactly. -/
theorem translated_boundary_iff (T : CellTile) (a t : Site) (e : GInt × GInt) :
    transE t e ∈ CellTile.boundaryEdges (shift T (a + t)) ↔
      e ∈ CellTile.boundaryEdges (shift T a) := by
  rw [AltItem5.mem_boundaryEdges_shift, AltItem5.mem_boundaryEdges_shift]
  have h1 : (e.1 + t) - (a + t) = e.1 - a := by abel
  have h2 : (e.2 + t) - (a + t) = e.2 - a := by abel
  simp only [transE]
  rw [h1, h2]

/-- Both physical boundaries are the exact translations of the frozen source boundaries. -/
theorem translated_shared_iff (k : ℕ) (e : GInt × GInt) :
    transE (displacement k) e ∈ sharedEdges (targetOddCells k) (targetEvenCells k) ↔
      e ∈ sharedEdges (ThreeOneOddOrderedDispatch.oddCells k (1 : Fin 2))
        (ThreeOneOddOrderedDispatch.evenCells k (1 : Fin 4)) := by
  have hp := translated_boundary_iff (cellTileOf (oddTile (run k))) (sourceOddAnchor k) (displacement k) e
  have hq := translated_boundary_iff (cellTileOf (evenTile (run k))) (sourceEvenAnchor k) (displacement k)
    (e.2,e.1)
  rw [← (anchor_translation k).1] at hp
  rw [← (anchor_translation k).2] at hq
  change transE (displacement k) e ∈ (targetOddCells k).boundaryEdges ↔
    e ∈ (ThreeOneOddOrderedDispatch.oddCells k (1 : Fin 2)).boundaryEdges at hp
  change transE (displacement k) (e.2,e.1) ∈ (targetEvenCells k).boundaryEdges ↔
    (e.2,e.1) ∈ (ThreeOneOddOrderedDispatch.evenCells k (1 : Fin 4)).boundaryEdges at hq
  change (transE (displacement k) e ∈ (targetOddCells k).boundaryEdges ∧
      ((transE (displacement k) e).2,(transE (displacement k) e).1) ∈ (targetEvenCells k).boundaryEdges) ↔
    (e ∈ (ThreeOneOddOrderedDispatch.oddCells k (1 : Fin 2)).boundaryEdges ∧
      (e.2,e.1) ∈ (ThreeOneOddOrderedDispatch.evenCells k (1 : Fin 4)).boundaryEdges)
  rw [show ((transE (displacement k) e).2,(transE (displacement k) e).1) =
      transE (displacement k) (e.2,e.1) from rfl, hp, hq]

/-- The translated source list is exactly the complete target physical shared-edge set. -/
theorem target_physical_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ targetOddBlock k ↔ e ∈ sharedEdges (targetOddCells k) (targetEvenCells k) := by
  unfold targetOddBlock
  rw [List.mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact (translated_shared_iff k f).2 ((ThreeOneOddOrderedDispatch.odd_physical_iff k 1 1 f).1 hf)
  · intro he
    refine ⟨transE (-displacement k) e, ?_, transE_transE_neg _ _⟩
    apply (ThreeOneOddOrderedDispatch.odd_physical_iff k 1 1 _).2
    apply (translated_shared_iff k _).1
    simpa only [transE_transE_neg] using he

/-- Translation preserves reversal of list order and edge directions. -/
theorem translate_reverse (k : ℕ) (xs : List (GInt × GInt)) :
    (reverseEdges xs).map (transE (displacement k)) =
      reverseEdges (xs.map (transE (displacement k))) := by
  simp [reverseEdges, List.map_reverse, List.map_map, Function.comp_def, transE, edgeRev]

/-- The translated odd block lies on the actual target odd-bottom path. -/
theorem target_odd_sublist (k : ℕ) : (targetOddBlock k).Sublist (targetOddPath k) := by
  have h := (ThreeOneOddOrderedDispatch.canonical_sublists k (1 : Fin 2) (1 : Fin 4)).1
  change (ThreeOneOddOrderedDispatch.oddBlock k (1 : Fin 2) (1 : Fin 4)).Sublist
    (edgesFrom (sourceOddAnchor k) (oddBottom (run k))) at h
  have ht := h.map (transE (displacement k))
  rw [← edgesFrom_translate, ← (anchor_translation k).1] at ht
  exact ht

/-- The translated reverse block lies on the actual target even-top path. -/
theorem target_even_sublist (k : ℕ) : (targetEvenBlock k).Sublist (targetEvenPath k) := by
  have h := (ThreeOneOddOrderedDispatch.canonical_sublists k (1 : Fin 2) (1 : Fin 4)).2
  change (ThreeOneOddOrderedDispatch.evenBlock k (1 : Fin 2) (1 : Fin 4)).Sublist
    (edgesFrom (sourceEvenAnchor k +
      (F2Word.sum (evenBottom (run k)) + F2Word.sum (evenRight (run k))))
      ((evenBottom (run k)).map Unit4.neg)) at h
  have ht := h.map (transE (displacement k))
  change ((reverseEdges (ThreeOneOddOrderedDispatch.oddBlock k (1 : Fin 2) (1 : Fin 4))).map
    (transE (displacement k))).Sublist _ at ht
  rw [translate_reverse, ← edgesFrom_translate] at ht
  have ha : (sourceEvenAnchor k + (F2Word.sum (evenBottom (run k)) + F2Word.sum (evenRight (run k)))) +
      displacement k = targetEvenAnchor k + (F2Word.sum (evenBottom (run k)) + F2Word.sum (evenRight (run k))) := by
    rw [(anchor_translation k).2]
    abel
  rw [ha] at ht
  exact ht

/-- Actual target anchors, exact physical membership, and both canonical directed sublists. -/
theorem uniform_translated_interface (k : ℕ) :
    targetOddAnchor k = (1, denominator k + 3) ∧ targetEvenAnchor k = (2 * denominator k, 2) ∧
    (∀ e, e ∈ targetOddBlock k ↔ e ∈ sharedEdges (targetOddCells k) (targetEvenCells k)) ∧
    (targetOddBlock k).Sublist (targetOddPath k) ∧ (targetEvenBlock k).Sublist (targetEvenPath k) :=
  ⟨(target_anchors k).1, (target_anchors k).2, target_physical_iff k,
    target_odd_sublist k, target_even_sublist k⟩

end FLatticePaper.Tiles.Terra2E29ThreeRunHorizontalTranslation
