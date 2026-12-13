import FLatticePaper.Tiles.ThreeTwoReflectedPhysicalJ1
import FLatticePaper.Tiles.TwoThreeCanonicalBoundaryJ1
import FLatticePaper.Tiles.OrderedContactRotation

/-! Quarter-turn of the second-exit reflected P[1]/Q[1] pair to actual two-run copies. -/

namespace FLatticePaper.Tiles.TwoThreeReflectedPhysicalJ1

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak JointRot
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeTwoEven
open BoundaryTransport BoundaryWalks StandardBoundary StackedPaths FourWalks TwoThreeOrderedPhysicalJ1

/-- The target odd child has these exact actual registers, including at zero. -/
theorem target_registers (k : ℕ) :
    regsAt (twoExit k) = (some (List.replicate k Digit.two), some (List.replicate (k + 1) Digit.two)) :=
  TwoThreeOrderedPhysicalJ1.target_registers k

/-- Source P[1]/Q[1] turn into target Q[2]/P[1]. -/
theorem rotated_offsets (k : ℕ) :
    (oddQ (twoExit k)).getD 2 0 =
      mulI ((evenP (exitWord k)).getD 1 0) + tF (parentsAt (exitWord k)).odd -
        tF ((parentsAt (exitWord k)).current .even) ∧
    (oddP (twoExit k)).getD 1 0 =
      mulI ((evenQ (exitWord k)).getD 1 0) + tF (parentsAt (exitWord k)).even -
        tF ((parentsAt (exitWord k)).current .even) := by
  constructor
  · simpa [swapped_exit, ThreeTwoEven.phase_exit, RotationOffsets.evenPToOddQ] using
      RotationOffsets.evenP_to_oddQ (exitWord k) ⟨1, by decide⟩
  · simpa [swapped_exit, ThreeTwoEven.phase_exit, RotationOffsets.evenQToOddP] using
      RotationOffsets.evenQ_to_oddP (exitWord k) ⟨1, by decide⟩

/-- Literal placements of the target odd P[1] and even Q[2] copies. -/
theorem target_placements (k : ℕ) :
    (oddP (twoExit k)).getD 1 0 = (-2, 2 * den k) ∧
    (oddQ (twoExit k)).getD 2 0 = (den k - 1, 2 * den k - 3) := by
  have hp : mulI ((evenQ (exitWord k)).getD 1 0) + tF (parentsAt (exitWord k)).even -
      tF ((parentsAt (exitWord k)).current .even) =
      mulI ((evenQ (exitWord k)).getD 1 0) - mulI ((evenQ (exitWord k)).getD 0 0) +
        (oddP (twoExit k)).getD 0 0 := by
    rw [(TwoThreeOrderedPhysicalJ1.rotated_offsets k).2]
    abel
  have hq : mulI ((evenP (exitWord k)).getD 1 0) + tF (parentsAt (exitWord k)).odd -
      tF ((parentsAt (exitWord k)).current .even) =
      mulI ((evenP (exitWord k)).getD 1 0) - mulI ((evenP (exitWord k)).getD 2 0) +
        (oddQ (twoExit k)).getD 1 0 := by
    rw [(TwoThreeOrderedPhysicalJ1.rotated_offsets k).1]
    abel
  rw [(rotated_offsets k).2, hp, (rotated_offsets k).1, hq,
    (ThreeTwoReflectedPhysicalJ1.reflected_placements k).1,
    (ThreeTwoReflectedPhysicalJ1.reflected_placements k).2.1,
    ThreeTwoEven.p2, ThreeTwoEven.q0,
    (TwoThreeOrderedPhysicalJ1.target_placements k).1, (TwoThreeOrderedPhysicalJ1.target_placements k).2.1]
  constructor <;> ext <;> simp [mulI] <;> ring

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



/-- The actual target odd P[1] and even Q[2] placed cell copies. -/
def targetOddCells (k : ℕ) : CellTile :=
  shift (cellTileOf (oddTile (swapW (evenRun k)))) ((oddP (twoExit k)).getD 1 0)

def targetEvenCells (k : ℕ) : CellTile :=
  shift (cellTileOf (evenTile (swapW (oddRun k)))) ((oddQ (twoExit k)).getD 2 0)

/-- The actual target cell copies are the affine turns of source P[1]/Q[1]. -/
theorem target_copy_cells (k : ℕ) :
    shift (rotCells (ThreeTwoReflectedPhysicalJ1.oddCells k)) (turnOffset k) = targetEvenCells k ∧
    shift (rotCells (ThreeTwoReflectedPhysicalJ1.evenCells k)) (turnOffset k) = targetOddCells k := by
  have hp : (parentsAt (exitWord k)).odd = fracOdd (oddRun k) :=
    (WeakStepAssembly.regsAt_parents (exitWord k)).1 (oddRun k) (by rw [ThreeTwoEven.registers_exit])
  have hq : (parentsAt (exitWord k)).even = fracEven (evenRun k) :=
    (WeakStepAssembly.regsAt_parents (exitWord k)).2 (evenRun k) (by rw [ThreeTwoEven.registers_exit])
  constructor
  · exact turn_copy (oddTile (oddRun k)) (evenTile (swapW (oddRun k))) (fracOdd (oddRun k))
      ((parentsAt (exitWord k)).current .even) ((evenP (exitWord k)).getD 1 0)
      ((oddQ (twoExit k)).getD 2 0) (rot_standard_tiles (oddRun k)).1
      (by simpa only [hp] using (rotated_offsets k).1)
  · exact turn_copy (evenTile (evenRun k)) (oddTile (swapW (evenRun k))) (fracEven (evenRun k))
      ((parentsAt (exitWord k)).current .even) ((evenQ (exitWord k)).getD 1 0)
      ((oddP (twoExit k)).getD 1 0) (rot_standard_tiles (evenRun k)).2
      (by simpa only [hq] using (rotated_offsets k).2)

/-- The mapped reflected block, directed southwards. -/
def targetBlock (k : ℕ) : List (GInt × GInt) :=
  (ThreeTwoReflectedPhysicalJ1.reflectedBlock k).map (transE (turnOffset k) ∘ rotE)

/-- Target shared-edge membership for each affine turn equals source list membership. -/
theorem target_edge_iff (k : ℕ) (e : GInt × GInt) :
    (transE (turnOffset k) (rotE e) ∈ (targetEvenCells k).boundaryEdges ∧
      edgeRev (transE (turnOffset k) (rotE e)) ∈ (targetOddCells k).boundaryEdges) ↔
    e ∈ ThreeTwoReflectedPhysicalJ1.reflectedBlock k := by
  rw [← (target_copy_cells k).1, ← (target_copy_cells k).2, OrderedContactRotation.shared_edge]
  exact (ThreeTwoReflectedPhysicalJ1.reflected_block_iff k e).symm

/-- The list is exactly the complete directed physical interface at P[1]/Q[2]. -/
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

/-- The image appears in both explicitly turned source side paths. -/
theorem turned_side_sublists (k : ℕ) :
    (targetBlock k).Sublist
      (edgesFrom (rotI ((evenP (exitWord k)).getD 1 0 +
        (F2Word.sum (oddBottom (oddRun k)) + F2Word.sum (oddRight (oddRun k)))) + turnOffset k)
        (((oddBottom (oddRun k)).map Unit4.neg).map Unit4.mulI)) ∧
    (targetBlock k).Sublist
      (edgesFrom (rotI ((evenQ (exitWord k)).getD 1 0 + F2Word.sum (evenBottom (evenRun k))) + turnOffset k)
        ((((evenBottom (evenRun k)).reverse).map Unit4.neg).map Unit4.mulI)) := by
  constructor
  · exact OrderedContactRotation.sublist _ _ _ _ (ThreeTwoReflectedPhysicalJ1.canonical_side_sublists k).1
  · exact OrderedContactRotation.sublist _ _ _ _ (ThreeTwoReflectedPhysicalJ1.canonical_side_sublists k).2

/-- The target child's actual half-turn centre. -/
def targetCentre (k : ℕ) : Site := (3 * den k, 6 * den k - 6)

private theorem target_odd_center (k : ℕ) :
    halfTurnCentre (oddTile (swapW (evenRun k))) = (den k, 2 * den k - 4) := by
  rw [SiteHullOdd.centre_odd]
  have hf : curO (swapW (evenRun k)) = ⟨(k : ℤ) + 1, (k : ℤ) + 2⟩ := by
    dsimp [curO, evenRun, swapW]
    simp only [List.map_replicate, Digit.swapTwoThree]
    rw [BaseTileProps.cur_odd_two]
  rw [hf]
  ext <;> simp [den, halfDen] <;> ring

private theorem target_even_center (k : ℕ) :
    halfTurnCentre (evenTile (swapW (oddRun k))) = (den k, 3 * den k - 2) := by
  rw [SiteHullEven.centre_even]
  have hf : curE (swapW (oddRun k)) = ⟨2 * (k : ℤ) + 3, 2 * (k : ℤ) + 5⟩ := by
    dsimp [curE, oddRun, swapW]
    simp only [List.map_replicate, Digit.swapTwoThree]
    rw [BaseTileProps.cur_even_two]
    congr 1
  rw [hf]
  ext <;> simp [den, halfDen] <;> ring

/-- Actual target P[0]/Q[1] half-turn chart to P[1]/Q[2]. -/
theorem target_halfturn_chart (k : ℕ) :
    targetCentre k - (oddQ (twoExit k)).getD 2 0 =
      halfTurnCentre (evenTile (swapW (oddRun k))) + (oddQ (twoExit k)).getD 1 0 ∧
    targetCentre k - (oddP (twoExit k)).getD 1 0 =
      halfTurnCentre (oddTile (swapW (evenRun k))) + (oddP (twoExit k)).getD 0 0 := by
  rw [(target_placements k).1, (target_placements k).2,
    (TwoThreeOrderedPhysicalJ1.target_placements k).1, (TwoThreeOrderedPhysicalJ1.target_placements k).2.1,
    target_odd_center, target_even_center]
  constructor <;> ext <;> simp [targetCentre] <;> ring

/-- The turned reflected list is the child-half-turn of the original swapped list. -/
theorem target_block_halfturn (k : ℕ) :
    targetBlock k = (TwoThreeOrderedPhysicalJ1.targetBlock k).map (halfE (targetCentre k)) := by
  unfold targetBlock ThreeTwoReflectedPhysicalJ1.reflectedBlock TwoThreeOrderedPhysicalJ1.targetBlock
  rw [List.map_map, List.map_map]
  congr 1
  funext e
  simp only [Function.comp_apply, halfE, transE, rotE]
  rw [(TwoThreeOrderedPhysicalJ1.target_placements k).2.2]
  ext <;> simp [rotI, targetCentre, ThreeTwoReflectedPhysicalJ1.childCentre] <;> ring

/-- The exact canonical target Q[2] and P[1] side paths contain the block in order. -/
theorem canonical_side_sublists (k : ℕ) :
    (targetBlock k).Sublist
      (edgesFrom ((oddQ (twoExit k)).getD 2 0 + F2Word.sum (evenRight (swapW (oddRun k))))
        ((evenRight (swapW (oddRun k))).map Unit4.neg)) ∧
    (targetBlock k).Sublist
      (edgesFrom ((oddP (twoExit k)).getD 1 0 +
        (F2Word.sum (oddBottom (swapW (evenRun k))) + F2Word.sum (oddRight (swapW (evenRun k)))))
        (((oddRight (swapW (evenRun k))).reverse).map Unit4.neg)) := by
  have hs := TwoThreeCanonicalBoundaryJ1.canonical_side_sublists k
  rw [target_block_halfturn]
  have hQ := hs.1.map (halfE (targetCentre k))
  have hP := hs.2.map (halfE (targetCentre k))
  rw [← FourWalks.edgesFrom_neg_half] at hQ hP
  have hq : targetCentre k - ((oddQ (twoExit k)).getD 1 0 + F2Word.sum (evenBottom (swapW (oddRun k)))) =
      (oddQ (twoExit k)).getD 2 0 + F2Word.sum (evenRight (swapW (oddRun k))) := by
    have h := (target_halfturn_chart k).1
    rw [← HorizontalPair.hP_even] at h
    have hh := sub_eq_iff_eq_add.mp h
    rw [hh]
    abel
  have hp : targetCentre k - (oddP (twoExit k)).getD 0 0 =
      (oddP (twoExit k)).getD 1 0 +
        (F2Word.sum (oddBottom (swapW (evenRun k))) + F2Word.sum (oddRight (swapW (evenRun k)))) := by
    rw [HorizontalPair.hP_odd]
    have h := (target_halfturn_chart k).2
    have hh := sub_eq_iff_eq_add.mp h
    rw [hh]
    abel
  rw [hq] at hQ
  rw [hp] at hP
  exact ⟨hQ, hP⟩

/-- The literal placements and empty odd register at the smallest run. -/
theorem zero_case :
    regsAt (twoExit 0) = (some [], some [Digit.two]) ∧
    (oddP (twoExit 0)).getD 1 0 = (-2, 8) ∧
    (oddQ (twoExit 0)).getD 2 0 = (3, 5) := by
  refine ⟨?_, ?_⟩
  · simpa using target_registers 0
  · simpa [den, halfDen] using target_placements 0

end FLatticePaper.Tiles.TwoThreeReflectedPhysicalJ1
