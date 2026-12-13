import FLatticePaper.Tiles.ThreeTwoOrderedPhysicalJ1
import FLatticePaper.Tiles.RotationOffsets
import FLatticePaper.Tiles.SeamSymm
import FLatticePaper.Tiles.OrderedContactRotation
import FLatticePaper.Tiles.StandardAll

/-! The second ordinary even-child contact after the swap to the odd two-run child. -/

namespace FLatticePaper.Tiles.TwoThreeOrderedPhysicalJ1

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak JointRot
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeTwoEven
open BoundaryTransport BoundaryWalks StandardBoundary StackedPaths ThreeTwoStackedBlock

/-- The literal swapped two-run exit. -/
def twoExit (k : ℕ) : Word := List.replicate (k + 1) Digit.two ++ [Digit.three]

/-- Swapping the actual second three-run exit produces `2^(k+1)3`. -/
theorem swapped_exit (k : ℕ) : swapW (exitWord k) = twoExit k := by
  simpa only [exitWord, oddRun, twoExit] using StackedFormDBase.swap_three_run_two k

private theorem parent_odd (k : ℕ) : (parentsAt (exitWord k)).odd = ⟨1, den k⟩ := by
  dsimp [exitWord, oddRun, den, halfDen]
  rw [parentsAt_append_singleton]
  change (parentsAt (List.replicate (k + 1) Digit.three)).current .odd = _
  rw [BaseTileProps.cur_odd_three]
  congr 1

private theorem parent_even (k : ℕ) : (parentsAt (exitWord k)).even = ⟨1, den k - 1⟩ := by
  dsimp [exitWord, oddRun, den, halfDen]
  rw [parentsAt_append_singleton]
  change (parentsAt (List.replicate (k + 1) Digit.three)).even = _
  rw [BaseTileProps.parents_three]
  push_cast
  ring

private theorem child_even (k : ℕ) :
    (parentsAt (exitWord k)).current .even = ⟨3, 3 * den k - 1⟩ := by
  simp [Parents.current, Parents.combine, parent_odd, parent_even]; ring

/-- Checked index permutations, specialized to the actual two-run word. -/
theorem rotated_offsets (k : ℕ) :
    (oddQ (twoExit k)).getD 1 0 =
      mulI ((evenP (exitWord k)).getD 2 0) + tF (parentsAt (exitWord k)).odd -
        tF ((parentsAt (exitWord k)).current .even) ∧
    (oddP (twoExit k)).getD 0 0 =
      mulI ((evenQ (exitWord k)).getD 0 0) + tF (parentsAt (exitWord k)).even -
        tF ((parentsAt (exitWord k)).current .even) := by
  constructor
  · simpa [swapped_exit, ThreeTwoEven.phase_exit, RotationOffsets.evenPToOddQ] using
      RotationOffsets.evenP_to_oddQ (exitWord k) ⟨2, by decide⟩
  · simpa [swapped_exit, ThreeTwoEven.phase_exit, RotationOffsets.evenQToOddP] using
      RotationOffsets.evenQ_to_oddP (exitWord k) ⟨0, by decide⟩

/-- Source and target placements and the common affine translation. -/
theorem literal_placements (k : ℕ) :
    (evenP (exitWord k)).getD 2 0 = (2 - den k, den k) ∧
    (evenQ (exitWord k)).getD 0 0 = 0 ∧
    (oddQ (twoExit k)).getD 1 0 = (den k + 1, den k - 1) ∧
    (oddP (twoExit k)).getD 0 0 = (2 * den k + 2, 2 * den k - 2) ∧
    -tF ((parentsAt (exitWord k)).current .even) = (3 * den k + 2, 3 * den k - 5) := by
  refine ⟨ThreeTwoEven.p2 k, ThreeTwoEven.q0 k, ?_, ?_, ?_⟩
  · rw [(rotated_offsets k).1, ThreeTwoEven.p2, parent_odd, child_even]
    ext <;> simp [mulI, tF, tV] <;> ring
  · rw [(rotated_offsets k).2, ThreeTwoEven.q0, parent_even, child_even]
    ext <;> simp [mulI, tF, tV] <;> ring
  · rw [child_even]
    ext <;> simp [tF, tV] <;> ring


/-- The swapped exit has the exchanged actual source registers, including `k = 0`. -/
theorem target_registers (k : ℕ) :
    regsAt (twoExit k) = (some (List.replicate k Digit.two), some (List.replicate (k + 1) Digit.two)) := by
  rw [← swapped_exit, JointRot.regsAt_swapW, ThreeTwoEven.registers_exit]
  simp [oddRun, evenRun, swapW, Digit.swapTwoThree, List.map_replicate]

/-- The common translation after the positive quarter turn. -/
def turnOffset (k : ℕ) : Site := -tF ((parentsAt (exitWord k)).current .even)

/-- The target is the odd child: source P[2] becomes even Q[1], Q[0] becomes odd P[0]. -/
theorem target_placements (k : ℕ) :
    (oddQ (twoExit k)).getD 1 0 = (den k + 1, den k - 1) ∧
    (oddP (twoExit k)).getD 0 0 = (2 * den k + 2, 2 * den k - 2) ∧
    turnOffset k = (3 * den k + 2, 3 * den k - 5) := by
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


/-- The actual target even Q[1] and odd P[0] cell tiles. -/
def targetEvenCells (k : ℕ) : CellTile :=
  shift (cellTileOf (evenTile (swapW (oddRun k)))) ((oddQ (twoExit k)).getD 1 0)

def targetOddCells (k : ℕ) : CellTile :=
  shift (cellTileOf (oddTile (swapW (evenRun k)))) ((oddP (twoExit k)).getD 0 0)

/-- Both literal target copies are the common affine turns of the source copies. -/
theorem target_copy_cells (k : ℕ) :
    shift (rotCells (ThreeTwoPhysicalJ1.oddCells k)) (turnOffset k) = targetEvenCells k ∧
    shift (rotCells (ThreeTwoPhysicalJ1.evenCells k)) (turnOffset k) = targetOddCells k := by
  have hp : (parentsAt (exitWord k)).odd = fracOdd (oddRun k) :=
    (WeakStepAssembly.regsAt_parents (exitWord k)).1 (oddRun k) (by rw [ThreeTwoEven.registers_exit])
  have hq : (parentsAt (exitWord k)).even = fracEven (evenRun k) :=
    (WeakStepAssembly.regsAt_parents (exitWord k)).2 (evenRun k) (by rw [ThreeTwoEven.registers_exit])
  constructor
  · exact turn_copy (oddTile (oddRun k)) (evenTile (swapW (oddRun k))) (fracOdd (oddRun k))
      ((parentsAt (exitWord k)).current .even) ((evenP (exitWord k)).getD 2 0)
      ((oddQ (twoExit k)).getD 1 0) (rot_standard_tiles (oddRun k)).1
      (by simpa only [hp] using (rotated_offsets k).1)
  · exact turn_copy (evenTile (evenRun k)) (oddTile (swapW (evenRun k))) (fracEven (evenRun k))
      ((parentsAt (exitWord k)).current .even) ((evenQ (exitWord k)).getD 0 0)
      ((oddP (twoExit k)).getD 0 0) (rot_standard_tiles (evenRun k)).2
      (by simpa only [hq] using (rotated_offsets k).2)

/-- Full rotated boundary words of the actual translated target copies. -/
theorem target_boundary_words (k : ℕ) :
    IsBoundaryFrom (targetEvenCells k) (rotI ((evenP (exitWord k)).getD 2 0) + turnOffset k)
      ((boundaryWordOf (gH (hWordOf (oddRun k) false)) (oddRight (oddRun k))).map Unit4.mulI) ∧
    IsBoundaryFrom (targetOddCells k) (rotI ((evenQ (exitWord k)).getD 0 0) + turnOffset k)
      ((boundaryWordOf (gH (hWordOf (evenRun k) true)) (evenRight (evenRun k))).map Unit4.mulI) := by
  have hb1 : oddBottom (oddRun k) = gH (hWordOf (oddRun k) false) := RegisterLink.oddBottom_eq_gH (oddRun k)
  have hb2 : evenBottom (evenRun k) = gH (hWordOf (evenRun k) true) := RegisterLink.evenBottom_eq_gH (evenRun k)
  have ho := (isBoundaryWordAt_iff _ _ _).1 ((StandardAll.standardBoundaryWord_all (oddRun k)).1)
  have he := (isBoundaryWordAt_iff _ _ _).1 ((StandardAll.standardBoundaryWord_all (evenRun k)).2)
  rw [hb1] at ho
  rw [hb2] at he
  have hp0 := isBoundaryFrom_translate _ _ ((evenP (exitWord k)).getD 2 0) _ ho.2
  have hq0 := isBoundaryFrom_translate _ _ ((evenQ (exitWord k)).getD 0 0) _ he.2
  change IsBoundaryFrom (ThreeTwoPhysicalJ1.oddCells k) _ _ at hp0
  change IsBoundaryFrom (ThreeTwoPhysicalJ1.evenCells k) _ _ at hq0
  have hp := isBoundaryFrom_translate _ _ (turnOffset k) _ (isBoundaryFrom_rotCells _ _ _ hp0)
  have hq := isBoundaryFrom_translate _ _ (turnOffset k) _ (isBoundaryFrom_rotCells _ _ _ hq0)
  change IsBoundaryFrom (shift (rotCells (ThreeTwoPhysicalJ1.oddCells k)) (turnOffset k)) _ _ at hp
  change IsBoundaryFrom (shift (rotCells (ThreeTwoPhysicalJ1.evenCells k)) (turnOffset k)) _ _ at hq
  rw [(target_copy_cells k).1] at hp
  rw [(target_copy_cells k).2] at hq
  simpa only [Prod.mk_zero_zero, zero_add] using And.intro hp hq

/-- The B and opposite-orientation D paths occur as the first and third word pieces. -/
theorem target_word_pieces (k : ℕ) :
    (boundaryWordOf (gH (hWordOf (oddRun k) false)) (oddRight (oddRun k))).map Unit4.mulI =
      ((Bp (hWordOf (oddRun k) false)).map Unit4.mulI) ++
      ((oddRight (oddRun k)).map Unit4.mulI) ++
      (((Dp (hWordOf (oddRun k) false)).hat).map Unit4.mulI) ++
      (((F2Word.rev (oddRight (oddRun k))).hat).map Unit4.mulI) ∧
    (boundaryWordOf (gH (hWordOf (evenRun k) true)) (evenRight (evenRun k))).map Unit4.mulI =
      ((Bp (hWordOf (evenRun k) true)).map Unit4.mulI) ++
      ((evenRight (evenRun k)).map Unit4.mulI) ++
      (((Dp (hWordOf (evenRun k) true)).hat).map Unit4.mulI) ++
      (((F2Word.rev (evenRight (evenRun k))).hat).map Unit4.mulI) := by
  simp [boundaryWordOf, Bp, Dp, F2Word.rev, List.map_append]

/-- The actual starts of the two target contact paths. -/
theorem target_path_starts (k : ℕ) :
    rotI ((evenP (exitWord k)).getD 2 0) + turnOffset k = (2 * den k + 2, 2 * den k - 3) ∧
    rotI ((evenQ (exitWord k)).getD 0 0 + F2Word.sum (evenRight (evenRun k))) + turnOffset k =
      (2 * den k + 2, 2 * den k - 2) := by
  rw [← (ThreeTwoStackedBlock.actual_block_start k).1, ThreeTwoEven.p2, (target_placements k).2.2]
  constructor <;> ext <;> simp [rotI, gOne] <;> ring

/-- The mapped, order-preserving second-exit physical block. -/
def targetBlock (k : ℕ) : List (GInt × GInt) :=
  (ThreeTwoOrderedPhysicalJ1.physicalBlock k).map (transE (turnOffset k) ∘ rotE)

/-- Both literal target contact paths contain the mapped block in the same order. -/
theorem target_ordered_sublists (k : ℕ) :
    (targetBlock k).Sublist
      (edgesFrom (rotI ((evenP (exitWord k)).getD 2 0) + turnOffset k)
        ((Bp (hWordOf (oddRun k) false)).map Unit4.mulI)) ∧
    (targetBlock k).Sublist
      (edgesFrom (rotI ((evenQ (exitWord k)).getD 0 0 + F2Word.sum (evenRight (evenRun k))) + turnOffset k)
        ((Dp (hWordOf (evenRun k) true)).map Unit4.mulI)) := by
  constructor
  · exact OrderedContactRotation.sublist _ _ _ _ (ThreeTwoOrderedPhysicalJ1.ordered_physical_interface k).1
  · exact OrderedContactRotation.sublist _ _ _ _ (ThreeTwoOrderedPhysicalJ1.ordered_physical_interface k).2.1

/-- Exact literal upward physical edge interval in target coordinates. -/
theorem target_block_interval (k : ℕ) (e : GInt × GInt) :
    e ∈ targetBlock k ↔ ∃ y : ℤ, 2 * den k - 2 ≤ y ∧ y ≤ 3 * den k - 5 ∧
      e = (((2 * den k + 2, y), (2 * den k + 2, y + 1)) : GInt × GInt) := by
  have hturn (x : ℤ) :
      transE (turnOffset k) (rotE (((x, den k), (x + 1, den k)) : GInt × GInt)) =
        (((2 * den k + 2, x + 3 * den k - 5),
          (2 * den k + 2, x + 3 * den k - 4)) : GInt × GInt) := by
    rw [(target_placements k).2.2]
    ext <;> simp [transE, rotE, rotI] <;> ring
  rw [targetBlock, List.mem_map]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨x, hx, hx', rfl⟩ := (ThreeTwoOrderedPhysicalJ1.block_interval k a).1 ha
    refine ⟨x + 3 * den k - 5, by omega, by omega, ?_⟩
    simp only [Function.comp_apply, hturn] at h
    have hy : x + 3 * den k - 4 = x + 3 * den k - 5 + 1 := by omega
    rw [← hy]
    exact h.symm
  · rintro ⟨y, hy, hy', rfl⟩
    let x : ℤ := y - 3 * den k + 5
    refine ⟨(((x, den k), (x + 1, den k)) : GInt × GInt), ?_, ?_⟩
    · apply (ThreeTwoOrderedPhysicalJ1.block_interval k _).2
      exact ⟨x, by dsimp [x]; omega, by dsimp [x]; omega, rfl⟩
    · simp only [Function.comp_apply, hturn]
      dsimp [x]
      congr 2 <;> omega

/-- Target physical membership for the turn of each source edge. -/
theorem target_edge_iff (k : ℕ) (e : GInt × GInt) :
    (transE (turnOffset k) (rotE e) ∈ (targetEvenCells k).boundaryEdges ∧
      edgeRev (transE (turnOffset k) (rotE e)) ∈ (targetOddCells k).boundaryEdges) ↔
    e ∈ ThreeTwoOrderedPhysicalJ1.physicalBlock k := by
  rw [← (target_copy_cells k).1, ← (target_copy_cells k).2,
    OrderedContactRotation.shared_edge]
  exact ((ThreeTwoOrderedPhysicalJ1.ordered_physical_interface k).2.2 e).symm

/-- The mapped list contains exactly every directed shared physical edge of the target pair. -/
theorem target_block_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ targetBlock k ↔ e ∈ (targetEvenCells k).boundaryEdges ∧
      edgeRev e ∈ (targetOddCells k).boundaryEdges := by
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

end FLatticePaper.Tiles.TwoThreeOrderedPhysicalJ1
