import FLatticePaper.Tiles.ThreeOneReflectedPhysicalJ1
import FLatticePaper.Tiles.TwoOneCanonicalBoundaryJ1
import FLatticePaper.Tiles.OrderedContactRotation

/-! Quarter-turn of the reflected first-exit P[1]/Q[1] pair to its actual two-run copies. -/

namespace FLatticePaper.Tiles.TwoOneReflectedPhysicalJ1

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak JointRot
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeOneHorizontal
open BoundaryTransport BoundaryWalks StandardBoundary StackedPaths FourWalks TwoOneOrderedPhysicalJ1

private theorem phase_exit (k : ℕ) : phase (exitWord k) = 1 := by
  simp [exitWord, run, phase, List.count_replicate]

/-- The actual source Q[1]/P[1] copies turn to target P[3]/Q[1]. -/
theorem rotated_offsets (k : ℕ) :
    (evenP (twoExit k)).getD 3 0 =
      mulI ((oddQ (exitWord k)).getD 1 0) + tF (parentsAt (exitWord k)).even -
        tF ((parentsAt (exitWord k)).current .odd) ∧
    (evenQ (twoExit k)).getD 1 0 =
      mulI ((oddP (exitWord k)).getD 1 0) + tF (parentsAt (exitWord k)).odd -
        tF ((parentsAt (exitWord k)).current .odd) := by
  constructor
  · simpa [swapped_exit, phase_exit, RotationOffsets.oddQToEvenP] using
      RotationOffsets.oddQ_to_evenP (exitWord k) ⟨1, by decide⟩
  · simpa [swapped_exit, phase_exit, RotationOffsets.oddPToEvenQ] using
      RotationOffsets.oddP_to_evenQ (exitWord k) ⟨1, by decide⟩

/-- Literal target offsets for the even child's odd P[3] and even Q[1] copies. -/
theorem target_placements (k : ℕ) :
    (evenP (twoExit k)).getD 3 0 = (denominator k - 2, 4 * denominator k) ∧
    (evenQ (twoExit k)).getD 1 0 = (-2, 2 * denominator k + 2) := by
  have hp : mulI ((oddQ (exitWord k)).getD 1 0) + tF (parentsAt (exitWord k)).even -
      tF ((parentsAt (exitWord k)).current .odd) =
      mulI ((oddQ (exitWord k)).getD 1 0) - mulI ((oddQ (exitWord k)).getD 2 0) +
        (evenP (twoExit k)).getD 0 0 := by
    rw [(TwoOneOrderedPhysicalJ1.rotated_offsets k).1]
    abel
  have hq : mulI ((oddP (exitWord k)).getD 1 0) + tF (parentsAt (exitWord k)).odd -
      tF ((parentsAt (exitWord k)).current .odd) =
      mulI ((oddP (exitWord k)).getD 1 0) - mulI ((oddP (exitWord k)).getD 0 0) +
        (evenQ (twoExit k)).getD 0 0 := by
    rw [(TwoOneOrderedPhysicalJ1.rotated_offsets k).2]
    abel
  rw [(rotated_offsets k).1, hp, (rotated_offsets k).2, hq,
    (ThreeOneReflectedPhysicalJ1.reflected_placements k).1,
    (ThreeOneReflectedPhysicalJ1.reflected_placements k).2.1,
    (ThreeOnePhysicalJ1.actual_offsets k).1, (ThreeOnePhysicalJ1.actual_offsets k).2,
    (TwoOneOrderedPhysicalJ1.target_placements k).1, (TwoOneOrderedPhysicalJ1.target_placements k).2.1]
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


/-- The actual target odd P[3] and even Q[1] placed cell copies. -/
def targetOddCells (k : ℕ) : CellTile :=
  shift (cellTileOf (oddTile (swapW (run k)))) ((evenP (twoExit k)).getD 3 0)

def targetEvenCells (k : ℕ) : CellTile :=
  shift (cellTileOf (evenTile (swapW (run k)))) ((evenQ (twoExit k)).getD 1 0)

/-- Both placed target copies are the affine turns of the actual source P[1]/Q[1]. -/
theorem target_copy_cells (k : ℕ) :
    shift (rotCells (ThreeOneReflectedPhysicalJ1.evenCells k)) (turnOffset k) = targetOddCells k ∧
    shift (rotCells (ThreeOneReflectedPhysicalJ1.oddCells k)) (turnOffset k) = targetEvenCells k := by
  have hp : (parentsAt (exitWord k)).odd = fracOdd (run k) :=
    (WeakStepAssembly.regsAt_parents (exitWord k)).1 (run k) (by rw [registers_exit])
  have hq : (parentsAt (exitWord k)).even = fracEven (run k) :=
    (WeakStepAssembly.regsAt_parents (exitWord k)).2 (run k) (by rw [registers_exit])
  constructor
  · exact turn_copy (evenTile (run k)) (oddTile (swapW (run k))) (fracEven (run k))
      ((parentsAt (exitWord k)).current .odd) ((oddQ (exitWord k)).getD 1 0)
      ((evenP (twoExit k)).getD 3 0) (rot_standard_tiles (run k)).2
      (by simpa only [hq] using (rotated_offsets k).1)
  · exact turn_copy (oddTile (run k)) (evenTile (swapW (run k))) (fracOdd (run k))
      ((parentsAt (exitWord k)).current .odd) ((oddP (exitWord k)).getD 1 0)
      ((evenQ (twoExit k)).getD 1 0) (rot_standard_tiles (run k)).1
      (by simpa only [hp] using (rotated_offsets k).2)

/-- The mapped reflected physical block, directed southwards. -/
def targetBlock (k : ℕ) : List (GInt × GInt) :=
  (ThreeOneReflectedPhysicalJ1.reflectedBlock k).map (transE (turnOffset k) ∘ rotE)

/-- On the turn of each source edge, target physical membership is exactly source list membership. -/
theorem target_edge_iff (k : ℕ) (e : GInt × GInt) :
    (transE (turnOffset k) (rotE e) ∈ (targetOddCells k).boundaryEdges ∧
      edgeRev (transE (turnOffset k) (rotE e)) ∈ (targetEvenCells k).boundaryEdges) ↔
    e ∈ ThreeOneReflectedPhysicalJ1.reflectedBlock k := by
  rw [← (target_copy_cells k).1, ← (target_copy_cells k).2, OrderedContactRotation.shared_edge]
  exact (ThreeOneReflectedPhysicalJ1.reflected_block_iff k e).symm

/-- Exact completeness of the directed common physical edge list at P[3]/Q[1]. -/
theorem target_block_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ targetBlock k ↔ e ∈ (targetOddCells k).boundaryEdges ∧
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

/-- The mapped list occurs in both explicitly turned actual source side walks. -/
theorem turned_side_sublists (k : ℕ) :
    (targetBlock k).Sublist
      (edgesFrom (rotI ((oddQ (exitWord k)).getD 1 0 +
        (F2Word.sum (evenBottom (run k)) + F2Word.sum (evenRight (run k)))) + turnOffset k)
        (((evenBottom (run k)).map Unit4.neg).map Unit4.mulI)) ∧
    (targetBlock k).Sublist
      (edgesFrom (rotI ((oddP (exitWord k)).getD 1 0 + F2Word.sum (oddBottom (run k))) + turnOffset k)
        ((((oddBottom (run k)).reverse).map Unit4.neg).map Unit4.mulI)) := by
  constructor
  · exact OrderedContactRotation.sublist _ _ _ _ (ThreeOneReflectedPhysicalJ1.canonical_side_sublists k).1
  · exact OrderedContactRotation.sublist _ _ _ _ (ThreeOneReflectedPhysicalJ1.canonical_side_sublists k).2

/-- The target child's half-turn centre in the actual swapped coordinates. -/
def targetCentre (k : ℕ) : Site := (2 * denominator k, 6 * denominator k)

private theorem target_odd_center (k : ℕ) :
    halfTurnCentre (oddTile (swapW (run k))) = (denominator k + 2, 2 * denominator k) := by
  rw [SiteHullOdd.centre_odd]
  have hf : curO (swapW (run k)) = ⟨(k : ℤ) + 2, (k : ℤ) + 3⟩ := by
    dsimp [curO, run, swapW]
    simp only [List.map_replicate, Digit.swapTwoThree]
    rw [BaseTileProps.cur_odd_two]
    congr 1
  rw [hf]
  ext <;> simp [denominator] <;> ring

private theorem target_even_center (k : ℕ) :
    halfTurnCentre (evenTile (swapW (run k))) = (denominator k, 3 * denominator k - 2) := by
  rw [SiteHullEven.centre_even]
  have hf : curE (swapW (run k)) = ⟨2 * (k : ℤ) + 3, 2 * (k : ℤ) + 5⟩ := by
    dsimp [curE, run, swapW]
    simp only [List.map_replicate, Digit.swapTwoThree]
    rw [BaseTileProps.cur_even_two]
    congr 1
  rw [hf]
  ext <;> simp [denominator] <;> ring

/-- The actual target P[0]/Q[0] half-turn chart to P[3]/Q[1]. -/
theorem target_halfturn_chart (k : ℕ) :
    targetCentre k - (evenP (twoExit k)).getD 3 0 =
      halfTurnCentre (oddTile (swapW (run k))) + (evenP (twoExit k)).getD 0 0 ∧
    targetCentre k - (evenQ (twoExit k)).getD 1 0 =
      halfTurnCentre (evenTile (swapW (run k))) + (evenQ (twoExit k)).getD 0 0 := by
  rw [(target_placements k).1, (target_placements k).2,
    (TwoOneOrderedPhysicalJ1.target_placements k).1, (TwoOneOrderedPhysicalJ1.target_placements k).2.1,
    target_odd_center, target_even_center]
  constructor <;> ext <;> simp [targetCentre] <;> ring

/-- Turning the reflected source list equals half-turning the checked first swapped list. -/
theorem target_block_halfturn (k : ℕ) :
    targetBlock k = (TwoOneOrderedPhysicalJ1.targetBlock k).map (halfE (targetCentre k)) := by
  unfold targetBlock ThreeOneReflectedPhysicalJ1.reflectedBlock TwoOneOrderedPhysicalJ1.targetBlock
  rw [List.map_map, List.map_map]
  congr 1
  funext e
  simp only [Function.comp_apply, halfE, transE, rotE]
  rw [(TwoOneOrderedPhysicalJ1.target_placements k).2.2]
  ext <;> simp [rotI, targetCentre, ThreeOneReflectedPhysicalJ1.childCentre] <;> ring

/-- The turned reflected block embeds in the actual canonical P[3]/Q[1] side paths. -/
theorem canonical_side_sublists (k : ℕ) :
    (targetBlock k).Sublist
      (edgesFrom ((evenP (twoExit k)).getD 3 0 + F2Word.sum (oddRight (swapW (run k))))
        ((oddRight (swapW (run k))).map Unit4.neg)) ∧
    (targetBlock k).Sublist
      (edgesFrom ((evenQ (twoExit k)).getD 1 0 +
        (F2Word.sum (evenBottom (swapW (run k))) + F2Word.sum (evenRight (swapW (run k)))))
        (((evenRight (swapW (run k))).reverse).map Unit4.neg)) := by
  have hs := TwoOneCanonicalBoundaryJ1.canonical_side_sublists k
  rw [target_block_halfturn]
  have hP := hs.1.map (halfE (targetCentre k))
  have hQ := hs.2.map (halfE (targetCentre k))
  rw [← FourWalks.edgesFrom_neg_half] at hP hQ
  have hp : targetCentre k - ((evenP (twoExit k)).getD 0 0 + F2Word.sum (oddBottom (swapW (run k)))) =
      (evenP (twoExit k)).getD 3 0 + F2Word.sum (oddRight (swapW (run k))) := by
    have h := (target_halfturn_chart k).1
    rw [← HorizontalPair.hP_odd] at h
    have hh := sub_eq_iff_eq_add.mp h
    rw [hh]
    abel
  have hq : targetCentre k - (evenQ (twoExit k)).getD 0 0 =
      (evenQ (twoExit k)).getD 1 0 +
        (F2Word.sum (evenBottom (swapW (run k))) + F2Word.sum (evenRight (swapW (run k)))) := by
    rw [HorizontalPair.hP_even]
    have h := (target_halfturn_chart k).2
    have hh := sub_eq_iff_eq_add.mp h
    rw [hh]
    abel
  rw [hp] at hP
  rw [hq] at hQ
  exact ⟨hP, hQ⟩

/-- The actual reflected target placements in the smallest run. -/
theorem zero_placements :
    (evenP (twoExit 0)).getD 3 0 = (2, 16) ∧
    (evenQ (twoExit 0)).getD 1 0 = (-2, 10) := by
  simpa [denominator] using target_placements 0

end FLatticePaper.Tiles.TwoOneReflectedPhysicalJ1
