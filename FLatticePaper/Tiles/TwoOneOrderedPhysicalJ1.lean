import FLatticePaper.Tiles.ThreeOneOrderedPhysicalJ1
import FLatticePaper.Tiles.RotationOffsets
import FLatticePaper.Tiles.StackedFormDBase
import FLatticePaper.Tiles.SeamSymm
import FLatticePaper.Tiles.OrderedContactRotation

/-! The actual first ordinary odd-child contact after the swap to the even two-run child. -/

namespace FLatticePaper.Tiles.TwoOneOrderedPhysicalJ1

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak JointRot
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeOneHorizontal
open BoundaryTransport BoundaryWalks StandardBoundary StackedPaths

/-- The literal swapped two-run exit. -/
def twoExit (k : ℕ) : Word := List.replicate (k + 1) Digit.two ++ [Digit.one]

/-- Swapping the actual first exit produces the stated two-run word. -/
theorem swapped_exit (k : ℕ) : swapW (exitWord k) = twoExit k := by
  simpa only [exitWord, run, twoExit] using StackedFormDBase.swap_three_run_one (k + 1)

private theorem phase_exit (k : ℕ) : phase (exitWord k) = 1 := by
  simp [exitWord, run, phase, List.count_replicate]

private theorem parent_odd (k : ℕ) : (parentsAt (exitWord k)).odd = ⟨1, denominator k⟩ := by
  dsimp [exitWord, run, denominator]
  rw [parentsAt_append_singleton]
  exact BaseTileProps.cur_odd_three (k + 1)

private theorem parent_even (k : ℕ) : (parentsAt (exitWord k)).even = ⟨1, denominator k + 1⟩ := by
  dsimp [exitWord, run, denominator]
  rw [parentsAt_append_singleton]
  change (parentsAt (List.replicate (k + 1) Digit.three)).current .even = _
  rw [BaseTileProps.cur_even_three]
  congr 1

private theorem child_odd (k : ℕ) :
    (parentsAt (exitWord k)).current .odd = ⟨2, 2 * denominator k + 1⟩ := by
  simp [Parents.current, Parents.combine, parent_odd, parent_even]; ring

private theorem p_table (k : ℕ) :
    oddP (exitWord k) = [0, (denominator k + 2, denominator k + 4)] := by
  simp [oddP, pOffsetsOdd, phase_exit, parent_even, texV1Even, texV2, Prod.ext_iff]; omega

private theorem q_table (k : ℕ) :
    oddQ (exitWord k) = [(2 * denominator k, 2), (3 * denominator k + 1, 3),
      (1 - denominator k, denominator k + 1), (2, denominator k + 2)] := by
  simp [oddQ, qOffsetsOdd, phase_exit, parent_odd, parent_even, texV1Odd, texV1Even, texV2,
    Prod.ext_iff]; omega

private theorem source_p (k : ℕ) : (oddP (exitWord k)).getD 0 0 = 0 := by
  rw [p_table]
  rfl

private theorem source_q (k : ℕ) :
    (oddQ (exitWord k)).getD 2 0 = (1 - denominator k, denominator k + 1) := by
  rw [q_table]
  rfl

/-- The exact indices and the offset equations supplied by `RotationOffsets`. -/
theorem rotated_offsets (k : ℕ) :
    (evenP (twoExit k)).getD 0 0 =
      mulI ((oddQ (exitWord k)).getD 2 0) + tF (parentsAt (exitWord k)).even -
        tF ((parentsAt (exitWord k)).current .odd) ∧
    (evenQ (twoExit k)).getD 0 0 =
      mulI ((oddP (exitWord k)).getD 0 0) + tF (parentsAt (exitWord k)).odd -
        tF ((parentsAt (exitWord k)).current .odd) := by
  constructor
  · simpa [swapped_exit, phase_exit, RotationOffsets.oddQToEvenP] using
      RotationOffsets.oddQ_to_evenP (exitWord k) ⟨2, by decide⟩
  · simpa [swapped_exit, phase_exit, RotationOffsets.oddPToEvenQ] using
      RotationOffsets.oddP_to_evenQ (exitWord k) ⟨0, by decide⟩

/-- Literal target placements and the common translation after the quarter turn. -/
theorem literal_placements (k : ℕ) :
    (oddP (exitWord k)).getD 0 0 = 0 ∧
    (oddQ (exitWord k)).getD 2 0 = (1 - denominator k, denominator k + 1) ∧
    (evenP (twoExit k)).getD 0 0 = 0 ∧
    (evenQ (twoExit k)).getD 0 0 = (denominator k + 2, denominator k) ∧
    -tF ((parentsAt (exitWord k)).current .odd) =
      (2 * denominator k + 3, 2 * denominator k - 2) := by
  refine ⟨source_p k, source_q k, ?_, ?_, ?_⟩
  · rw [(rotated_offsets k).1, source_q, parent_even, child_odd]
    ext <;> simp [mulI, tF, tV] <;> ring
  · rw [(rotated_offsets k).2, source_p, parent_odd, child_odd]
    ext <;> simp [mulI, tF, tV] <;> ring
  · rw [child_odd]
    ext <;> simp [tF, tV] <;> ring


/-- The exchanged actual registers at the target exit. -/
theorem target_registers (k : ℕ) :
    regsAt (twoExit k) = (some (swapW (run k)), some (swapW (run k))) := by
  rw [← swapped_exit, JointRot.regsAt_swapW, registers_exit]
  rfl

/-- The common affine translation following the positive quarter turn. -/
def turnOffset (k : ℕ) : Site := -tF ((parentsAt (exitWord k)).current .odd)

/-- Source Q[2] becomes target odd P[0], source P[0] becomes target even Q[0]. -/
theorem target_placements (k : ℕ) :
    (evenP (twoExit k)).getD 0 0 = 0 ∧
    (evenQ (twoExit k)).getD 0 0 = (denominator k + 2, denominator k) ∧
    turnOffset k = (2 * denominator k + 3, 2 * denominator k - 2) := by
  exact ⟨(literal_placements k).2.2.1, (literal_placements k).2.2.2.1,
    (literal_placements k).2.2.2.2⟩

private theorem turn_copy (T U : Tile) (f child : Fraction) (a a' : Site)
    (hrot : rot T = shift U (tF f))
    (ha : a' = mulI a + tF f - tF child) :
    shift (rotCells (shift (cellTileOf T) a)) (-tF child) = shift (cellTileOf U) a' := by
  have hplaced : rot (shift T a) = shift (shift U a') (tF child) := by
    rw [rot_shift, hrot, shift_shift, shift_shift, ha]
    congr 1
    abel
  have hcells : rotCells (shift (cellTileOf T) a) =
      shift (shift (cellTileOf U) a') (tF child) := by
    rw [show shift (cellTileOf T) a = cellTileOf (shift T a) from
      (SeamSymm.cellTileOf_shift T a).symm,
      ← SeamSymm.cellTileOf_rot, hplaced,
      SeamSymm.cellTileOf_shift, SeamSymm.cellTileOf_shift]; rfl
  rw [hcells, shift_shift, shift_shift]
  simp

/-- The actual odd-parent P[0] and even-parent Q[0] target cell tiles. -/
def targetOddCells (k : ℕ) : CellTile :=
  shift (cellTileOf (oddTile (swapW (run k)))) ((evenP (twoExit k)).getD 0 0)

def targetEvenCells (k : ℕ) : CellTile :=
  shift (cellTileOf (evenTile (swapW (run k)))) ((evenQ (twoExit k)).getD 0 0)

/-- The actual placed target parent cell tiles are the same two rotated source copies. -/
theorem target_copy_cells (k : ℕ) :
    shift (rotCells (ThreeOnePhysicalJ1.evenCells k)) (turnOffset k) =
      targetOddCells k ∧
    shift (rotCells (ThreeOnePhysicalJ1.oddCells k)) (turnOffset k) =
      targetEvenCells k := by
  have hp : (parentsAt (exitWord k)).odd = fracOdd (run k) :=
    (WeakStepAssembly.regsAt_parents (exitWord k)).1 (run k) (by rw [registers_exit])
  have hq : (parentsAt (exitWord k)).even = fracEven (run k) :=
    (WeakStepAssembly.regsAt_parents (exitWord k)).2 (run k) (by rw [registers_exit])
  constructor
  · exact turn_copy (evenTile (run k)) (oddTile (swapW (run k))) (fracEven (run k))
      ((parentsAt (exitWord k)).current .odd) ((oddQ (exitWord k)).getD 2 0)
      ((evenP (twoExit k)).getD 0 0) (rot_standard_tiles (run k)).2
      (by simpa only [hq] using (rotated_offsets k).1)
  · exact turn_copy (oddTile (run k)) (evenTile (swapW (run k))) (fracOdd (run k))
      ((parentsAt (exitWord k)).current .odd) ((oddP (exitWord k)).getD 0 0)
      ((evenQ (twoExit k)).getD 0 0) (rot_standard_tiles (run k)).1
      (by simpa only [hp] using (rotated_offsets k).2)

/-- The full rotated words are boundary walks of the actual target copies. -/
theorem target_boundary_words (k : ℕ) :
    IsBoundaryFrom (targetOddCells k) (rotI ((oddQ (exitWord k)).getD 2 0) + turnOffset k)
      ((boundaryWordOf (gH (hWordOf (run k) true)) (evenRight (run k))).map Unit4.mulI) ∧
    IsBoundaryFrom (targetEvenCells k) (rotI ((oddP (exitWord k)).getD 0 0) + turnOffset k)
      ((boundaryWordOf (gH (hWordOf (run k) false)) (oddRight (run k))).map Unit4.mulI) := by
  have he := (isBoundaryWordAt_iff _ _ _).1 (ThreeOneOrderedJ1.actual_parent_boundaries k).2.2.1
  have ho := (isBoundaryWordAt_iff _ _ _).1 (ThreeOneOrderedJ1.actual_parent_boundaries k).2.1
  have hqe := isBoundaryFrom_translate _ _ ((oddQ (exitWord k)).getD 2 0) _ he.2
  have hpo := isBoundaryFrom_translate _ _ ((oddP (exitWord k)).getD 0 0) _ ho.2
  change IsBoundaryFrom (ThreeOnePhysicalJ1.evenCells k) _ _ at hqe
  change IsBoundaryFrom (ThreeOnePhysicalJ1.oddCells k) _ _ at hpo
  have hq := isBoundaryFrom_translate _ _ (turnOffset k) _ (isBoundaryFrom_rotCells _ _ _ hqe)
  have hp := isBoundaryFrom_translate _ _ (turnOffset k) _ (isBoundaryFrom_rotCells _ _ _ hpo)
  change IsBoundaryFrom (shift (rotCells (ThreeOnePhysicalJ1.evenCells k)) (turnOffset k)) _ _ at hq
  change IsBoundaryFrom (shift (rotCells (ThreeOnePhysicalJ1.oddCells k)) (turnOffset k)) _ _ at hp
  rw [(target_copy_cells k).1] at hq
  rw [(target_copy_cells k).2] at hp
  simpa only [zero_add] using And.intro hq hp

/-- The contact segments are the first and reversed third pieces of the displayed target boundary words. -/
theorem target_word_pieces (k : ℕ) :
    (boundaryWordOf (gH (hWordOf (run k) true)) (evenRight (run k))).map Unit4.mulI =
      ((Bp (hWordOf (run k) true)).map Unit4.mulI) ++
      ((evenRight (run k)).map Unit4.mulI) ++
      (((Dp (hWordOf (run k) true)).hat).map Unit4.mulI) ++
      (((F2Word.rev (evenRight (run k))).hat).map Unit4.mulI) ∧
    (boundaryWordOf (gH (hWordOf (run k) false)) (oddRight (run k))).map Unit4.mulI =
      ((Bp (hWordOf (run k) false)).map Unit4.mulI) ++
      ((oddRight (run k)).map Unit4.mulI) ++
      (((Dp (hWordOf (run k) false)).hat).map Unit4.mulI) ++
      (((F2Word.rev (oddRight (run k))).hat).map Unit4.mulI) := by
  simp [boundaryWordOf, Bp, Dp, F2Word.rev, List.map_append]

/-- The two rotated path starts are the literal target-copy boundary anchors. -/
theorem target_path_starts (k : ℕ) :
    rotI ((oddQ (exitWord k)).getD 2 0) + turnOffset k = (denominator k + 2, denominator k - 1) ∧
    rotI ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddRight (run k))) + turnOffset k =
      (denominator k + 2, denominator k) := by
  have ht := (ThreeOneOrderedJ1.normalized_starts k).2
  have ht' := sub_eq_iff_eq_add.mp ht
  rw [ht']
  rw [(literal_placements k).2.1, (target_placements k).2.2]
  constructor <;> ext <;> simp [rotI, gOne] <;> ring

/-- The first-exit eastward block rotated counterclockwise into the target child. -/
def targetBlock (k : ℕ) : List (GInt × GInt) :=
  (ThreeOneOrderedPhysicalJ1.physicalBlock k).map (transE (turnOffset k) ∘ rotE)

/-- The two exact translated target path segments retain the source block order. -/
theorem target_ordered_sublists (k : ℕ) :
    (targetBlock k).Sublist
      (edgesFrom (rotI ((oddQ (exitWord k)).getD 2 0) + turnOffset k)
        ((Bp (hWordOf (run k) true)).map Unit4.mulI)) ∧
    (targetBlock k).Sublist
      (edgesFrom (rotI ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddRight (run k))) + turnOffset k)
        ((Dp (hWordOf (run k) false)).map Unit4.mulI)) := by
  constructor
  · exact OrderedContactRotation.sublist _ _ _ _ (ThreeOneOrderedPhysicalJ1.physical_block_sublists k).1
  · exact OrderedContactRotation.sublist _ _ _ _ (ThreeOneOrderedPhysicalJ1.physical_block_sublists k).2

/-- Literal target coordinates, retaining the upward orientation. -/
theorem target_block_interval (k : ℕ) (e : GInt × GInt) :
    e ∈ targetBlock k ↔ ∃ y : ℤ, denominator k ≤ y ∧ y ≤ 2 * denominator k - 1 ∧
      e = (((denominator k + 2, y), (denominator k + 2, y + 1)) : GInt × GInt) := by
  have hturn (x : ℤ) :
      transE (turnOffset k) (rotE (((x, denominator k + 1), (x + 1, denominator k + 1)) : GInt × GInt)) =
        (((denominator k + 2, x + 2 * denominator k - 2),
          (denominator k + 2, x + 2 * denominator k - 1)) : GInt × GInt) := by
    rw [(target_placements k).2.2]
    ext <;> simp [transE, rotE, rotI] <;> ring
  rw [targetBlock, List.mem_map]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨x, hx, hx', rfl⟩ := (ThreeOneOrderedPhysicalJ1.block_interval k a).1 ha
    refine ⟨x + 2 * denominator k - 2, by omega, by omega, ?_⟩
    simp only [Function.comp_apply, hturn] at h
    have hy : x + 2 * denominator k - 1 = x + 2 * denominator k - 2 + 1 := by omega
    rw [← hy]
    exact h.symm
  · rintro ⟨y, hy, hy', rfl⟩
    let x : ℤ := y - 2 * denominator k + 2
    refine ⟨(((x, denominator k + 1), (x + 1, denominator k + 1)) : GInt × GInt), ?_, ?_⟩
    · apply (ThreeOneOrderedPhysicalJ1.block_interval k _).2
      exact ⟨x, by dsimp [x]; omega, by dsimp [x]; omega, rfl⟩
    · simp only [Function.comp_apply, hturn]
      dsimp [x]
      congr 2 <;> omega

/-- At every source edge, the target physical predicate is exactly the source block predicate. -/
theorem target_edge_iff (k : ℕ) (e : GInt × GInt) :
    (transE (turnOffset k) (rotE e) ∈
      (targetOddCells k).boundaryEdges ∧
    edgeRev (transE (turnOffset k) (rotE e)) ∈
      (targetEvenCells k).boundaryEdges) ↔
    e ∈ ThreeOneOrderedPhysicalJ1.physicalBlock k := by
  rw [← (target_copy_cells k).1, ← (target_copy_cells k).2,
    OrderedContactRotation.shared_edge]
  rw [ThreeOneOrderedPhysicalJ1.block_physical_iff]
  change (e ∈ (ThreeOnePhysicalJ1.evenCells k).boundaryEdges ∧
    (e.2, e.1) ∈ (ThreeOnePhysicalJ1.oddCells k).boundaryEdges) ↔
    ((e.2, e.1) ∈ (ThreeOnePhysicalJ1.oddCells k).boundaryEdges ∧
      e ∈ (ThreeOnePhysicalJ1.evenCells k).boundaryEdges)
  exact and_comm

/-- The image is the complete directed target shared-edge set. -/
theorem target_block_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ targetBlock k ↔
      e ∈ (targetOddCells k).boundaryEdges ∧
      edgeRev e ∈ (targetEvenCells k).boundaryEdges := by
  let inv (z : GInt) : GInt := rotR (z - turnOffset k)
  have hinv (z : GInt) : rotI (inv z) + turnOffset k = z := by
    ext <;> simp [inv, rotI, rotR, Prod.fst_sub, Prod.snd_sub]
  let e0 : GInt × GInt := (inv e.1, inv e.2)
  have he0 : transE (turnOffset k) (rotE e0) = e := by
    apply Prod.ext <;> simp [transE, rotE, e0, hinv]
  rw [← he0, target_edge_iff]
  unfold targetBlock
  rw [List.mem_map]
  constructor
  · rintro ⟨a, ha, h⟩
    have hi : Function.Injective (transE (turnOffset k) ∘ rotE) :=
      (transE_injective _).comp rotE_injective
    exact hi h ▸ ha
  · intro h
    exact ⟨e0, h, rfl⟩

end FLatticePaper.Tiles.TwoOneOrderedPhysicalJ1
