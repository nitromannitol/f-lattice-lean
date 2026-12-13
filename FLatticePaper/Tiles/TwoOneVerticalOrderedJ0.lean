import FLatticePaper.Tiles.ThreeOneVerticalOrderedJ0
import FLatticePaper.Tiles.TwoOneCanonicalBoundaryJ1
import FLatticePaper.Tiles.ThreeOneOddOrderedDispatch

/-! The actual quarter-turn of the ordinary first-exit odd vertical P[0]/Q[0] contact. -/
namespace FLatticePaper.Tiles.TwoOneVerticalOrderedJ0
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak JointRot
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeOneHorizontal
open BoundaryTransport BoundaryWalks StandardBoundary StackedPaths
open TwoOneOrderedPhysicalJ1 TwoOneCanonicalBoundaryJ1

private theorem phase_exit (k : ℕ) : phase (exitWord k) = 1 := by
  simp [exitWord,run,phase,List.count_replicate]

/-- The actual rotation-table indices and both exact source-to-target offset equations. -/
theorem rotated_offsets (k : ℕ) :
    RotationOffsets.oddQToEvenP true ⟨0,by decide⟩ = ⟨2,by decide⟩ ∧
    RotationOffsets.oddPToEvenQ true ⟨0,by decide⟩ = ⟨0,by decide⟩ ∧
    (evenP (twoExit k)).getD 2 0 =
      mulI ((oddQ (exitWord k)).getD 0 0) + tF (parentsAt (exitWord k)).even -
        tF ((parentsAt (exitWord k)).current .odd) ∧
    (evenQ (twoExit k)).getD 0 0 =
      mulI ((oddP (exitWord k)).getD 0 0) + tF (parentsAt (exitWord k)).odd -
        tF ((parentsAt (exitWord k)).current .odd) := by
  refine ⟨by decide,by decide,?_,?_⟩
  · simpa [swapped_exit,phase_exit,RotationOffsets.oddQToEvenP] using
      RotationOffsets.oddQ_to_evenP (exitWord k) ⟨0,by decide⟩
  · simpa [swapped_exit,phase_exit,RotationOffsets.oddPToEvenQ] using
      RotationOffsets.oddP_to_evenQ (exitWord k) ⟨0,by decide⟩

/-- Actual swapped registers and the canonical common affine quarter-turn. -/
theorem actual_registers (k : ℕ) :
    regsAt (twoExit k) = (some (swapW (run k)),some (swapW (run k))) ∧
    turnOffset k = (2 * denominator k + 3,2 * denominator k - 2) :=
  ⟨target_registers k, (target_placements k).2.2⟩

/-- Literal target offsets, including the actual P[2]/Q[0] indices. -/
theorem literal_placements (k : ℕ) :
    (evenP (twoExit k)).getD 2 0 = (denominator k - 1,3 * denominator k - 1) ∧
    (evenQ (twoExit k)).getD 0 0 = (denominator k + 2,denominator k) := by
  constructor
  · have he : (parentsAt (exitWord k)).even = ⟨1,denominator k + 1⟩ := by
      dsimp [exitWord,run,denominator]
      rw [parentsAt_append_singleton]
      change (parentsAt (List.replicate (k+1) Digit.three)).current .even = _
      rw [BaseTileProps.cur_even_three]
      congr 1
    have hc : (parentsAt (exitWord k)).current .odd = ⟨2,2 * denominator k + 1⟩ := by
      have hp : (parentsAt (exitWord k)).odd = ⟨1,denominator k⟩ := by
        dsimp [exitWord,run,denominator]
        rw [parentsAt_append_singleton]
        exact BaseTileProps.cur_odd_three (k+1)
      simp [Parents.current,Parents.combine,hp,he]
      ring
    rw [(rotated_offsets k).2.2.1, (ThreeOneVerticalPhysicalJ0.actual_offsets k).2, he,hc]
    ext <;> simp [mulI,tF,tV] <;> ring
  · exact (target_placements k).2.1

private theorem turn_copy (T U : Tile) (f child : Fraction) (a a' : Site)
    (hrot : rot T = shift U (tF f))
    (ha : a' = mulI a + tF f - tF child) :
    shift (rotCells (shift (cellTileOf T) a)) (-tF child) = shift (cellTileOf U) a' := by
  have hplaced : rot (shift T a) = shift (shift U a') (tF child) := by
    rw [rot_shift,hrot,shift_shift,shift_shift,ha]
    congr 1
    abel
  have hcells : rotCells (shift (cellTileOf T) a) = shift (shift (cellTileOf U) a') (tF child) := by
    rw [show shift (cellTileOf T) a = cellTileOf (shift T a) from (SeamSymm.cellTileOf_shift T a).symm,
      ← SeamSymm.cellTileOf_rot,hplaced,SeamSymm.cellTileOf_shift,SeamSymm.cellTileOf_shift]; rfl
  rw [hcells,shift_shift,shift_shift]
  simp

/-- The target even child's actual odd P[2] and even Q[0] placed cells. -/
def targetOddCells (k : ℕ) : CellTile :=
  shift (cellTileOf (oddTile (swapW (run k)))) ((evenP (twoExit k)).getD 2 0)
def targetEvenCells (k : ℕ) : CellTile :=
  shift (cellTileOf (evenTile (swapW (run k)))) ((evenQ (twoExit k)).getD 0 0)

/-- Both target cells are the stated source copies under the same affine turn. -/
theorem target_copy_cells (k : ℕ) :
    shift (rotCells (ThreeOneVerticalPhysicalJ0.evenCells k)) (turnOffset k) = targetOddCells k ∧
    shift (rotCells (ThreeOneVerticalPhysicalJ0.oddCells k)) (turnOffset k) = targetEvenCells k := by
  have hq : (parentsAt (exitWord k)).even = fracEven (run k) :=
    (WeakStepAssembly.regsAt_parents (exitWord k)).2 (run k) (by rw [registers_exit])
  constructor
  · exact turn_copy (evenTile (run k)) (oddTile (swapW (run k))) (fracEven (run k))
      ((parentsAt (exitWord k)).current .odd) ((oddQ (exitWord k)).getD 0 0)
      ((evenP (twoExit k)).getD 2 0) (rot_standard_tiles (run k)).2
      (by simpa only [hq] using (rotated_offsets k).2.2.1)
  · exact (TwoOneOrderedPhysicalJ1.target_copy_cells k).2

/-- Source odd-boundary order after the common turn, in target even direction. -/
def evenBlock (k : ℕ) : List (GInt × GInt) :=
  (ThreeOneVerticalPhysicalJ0.orderedPhysical k).map (transE (turnOffset k) ∘ rotE)

/-- The exact target odd direction reverses both edge order and endpoints. -/
def oddBlock (k : ℕ) : List (GInt × GInt) := ThreeOneOddOrderedDispatch.reverseEdges (evenBlock k)

/-- The quarter-turn image is exactly the complete shared target physical interface. -/
theorem even_block_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ evenBlock k ↔ e ∈ (targetEvenCells k).boundaryEdges ∧
      edgeRev e ∈ (targetOddCells k).boundaryEdges := by
  let inv (z : GInt) : GInt := rotR (z - turnOffset k)
  have hinv (z : GInt) : rotI (inv z) + turnOffset k = z := by
    ext <;> simp [inv,rotI,rotR,Prod.fst_sub,Prod.snd_sub]
  let e0 : GInt × GInt := (inv e.1,inv e.2)
  have he0 : transE (turnOffset k) (rotE e0) = e := by
    apply Prod.ext <;> simp [transE,rotE,e0,hinv]
  have hphysical (f : GInt × GInt) :
      (transE (turnOffset k) (rotE f) ∈ (targetEvenCells k).boundaryEdges ∧
        edgeRev (transE (turnOffset k) (rotE f)) ∈ (targetOddCells k).boundaryEdges) ↔
      f ∈ ThreeOneVerticalPhysicalJ0.orderedPhysical k := by
    rw [← (target_copy_cells k).2, ← (target_copy_cells k).1, OrderedContactRotation.shared_edge]
    exact ((ThreeOneVerticalOrderedJ0.ordered_physical_interface k).2.2 f).symm
  rw [← he0,hphysical]
  unfold evenBlock
  rw [List.mem_map]
  constructor
  · rintro ⟨a,ha,h⟩
    have hi : Function.Injective (transE (turnOffset k) ∘ rotE) := (transE_injective _).comp rotE_injective
    exact hi h ▸ ha
  · intro h
    exact ⟨e0,h,rfl⟩

/-- Exact physical membership in the target odd-boundary direction. -/
theorem odd_block_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ oddBlock k ↔ e ∈ (targetOddCells k).boundaryEdges ∧
      edgeRev e ∈ (targetEvenCells k).boundaryEdges := by
  rw [oddBlock,ThreeOneOddOrderedDispatch.mem_reverseEdges,even_block_iff]
  simp only [edgeRev,Prod.mk.eta,and_comm]

/-- The exact two canonical target anchors reached by the turned source side walks. -/
theorem canonical_anchors (k : ℕ) :
    rotI ((oddQ (exitWord k)).getD 0 0) + turnOffset k +
        F2Word.sum (((evenRight (run k)).reverse).map Unit4.mulI) =
      (evenP (twoExit k)).getD 2 0 ∧
    rotI ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddBottom (run k))) + turnOffset k =
      (evenQ (twoExit k)).getD 0 0 + F2Word.sum (evenBottom (swapW (run k))) +
        F2Word.sum (evenRight (swapW (run k))) := by
  have hE : tF (parentsAt (exitWord k)).even = rotI (F2Word.sum (evenRight (run k))) := by
    have h := (TwoOneCanonicalBoundaryJ1.canonical_starts k).1
    rw [show F2Word.sum ((TwoOneCanonicalBoundaryJ1.evenRotWord k).take
      (TwoOneCanonicalBoundaryJ1.evenCut k)) = rotI (F2Word.sum (evenRight (run k))) from
        TwoOneCanonicalBoundaryJ1.cut_sum _ _] at h
    rw [(TwoOneOrderedPhysicalJ1.rotated_offsets k).1] at h
    change rotI ((oddQ (exitWord k)).getD 2 0) +
      (-tF ((parentsAt (exitWord k)).current .odd)) + rotI (F2Word.sum (evenRight (run k))) =
      rotI ((oddQ (exitWord k)).getD 2 0) + tF (parentsAt (exitWord k)).even -
        tF ((parentsAt (exitWord k)).current .odd) at h
    have heq : rotI (F2Word.sum (evenRight (run k))) = tF (parentsAt (exitWord k)).even := by
      apply add_left_cancel (a := rotI ((oddQ (exitWord k)).getD 2 0) -
        tF ((parentsAt (exitWord k)).current .odd))
      calc
        _ = rotI ((oddQ (exitWord k)).getD 2 0) +
            (-tF ((parentsAt (exitWord k)).current .odd)) + rotI (F2Word.sum (evenRight (run k))) := by abel
        _ = rotI ((oddQ (exitWord k)).getD 2 0) + tF (parentsAt (exitWord k)).even -
            tF ((parentsAt (exitWord k)).current .odd) := h
        _ = _ := by abel
    exact heq.symm
  have hs : F2Word.sum (((evenRight (run k)).reverse).map Unit4.mulI) =
      rotI (F2Word.sum (evenRight (run k))) := by
    rw [F2Word_sum_map_mulI]
    simp [F2Word.sum,List.map_reverse]
  have hB : F2Word.sum (evenBottom (swapW (run k))) = -rotI (F2Word.sum (oddRight (run k))) := by
    rw [← (TwoOneCanonicalBoundaryJ1.exchanged_words (run k)).2.2.1]
    ext <;> simp [sum_fst_mulNegI,sum_snd_mulNegI,rotI]
  have hR : F2Word.sum (evenRight (swapW (run k))) = rotI (F2Word.sum (oddBottom (run k))) := by
    rw [← (TwoOneCanonicalBoundaryJ1.exchanged_words (run k)).2.2.2, F2Word_sum_map_mulI]
  constructor
  · rw [hs, ← hE, (rotated_offsets k).2.2.1]
    simp only [turnOffset,sub_eq_add_neg,rotI,mulI]
    abel
  · have h := (TwoOneCanonicalBoundaryJ1.canonical_starts k).2
    rw [show F2Word.sum ((TwoOneCanonicalBoundaryJ1.oddRotWord k).take
      (TwoOneCanonicalBoundaryJ1.oddCut k)) = rotI (F2Word.sum (oddRight (run k))) from
        TwoOneCanonicalBoundaryJ1.cut_sum _ _] at h
    rw [hB,hR, ← h,rotI_add]
    abel

/-- The turned source words are exactly the canonical target side words in the stated directions. -/
theorem canonical_words (k : ℕ) :
    F2Word.hat (((evenRight (run k)).reverse).map Unit4.mulI) = oddBottom (swapW (run k)) ∧
    ((oddRight (run k) ++ (oddBottom (run k)).map Unit4.neg).map Unit4.mulI) =
      (evenBottom (swapW (run k))).map Unit4.neg ++
        (evenRight (swapW (run k))).map Unit4.neg := by
  constructor
  · rw [← (TwoOneCanonicalBoundaryJ1.exchanged_words (run k)).1]
    simp [F2Word.hat,List.map_reverse,List.map_map,Function.comp_def,Unit4.neg_mulI]
  · rw [← (TwoOneCanonicalBoundaryJ1.exchanged_words (run k)).2.2.1,
      ← (TwoOneCanonicalBoundaryJ1.exchanged_words (run k)).2.2.2]
    simp [List.map_append,List.map_map,Function.comp_def,Unit4.neg_mulNegI,
      Unit4.neg_mulI,Unit4.mulI_neg]

/-- Both actual target canonical side paths contain their exact directed lists. -/
theorem canonical_sublists (k : ℕ) :
    (oddBlock k).Sublist
      (edgesFrom ((evenP (twoExit k)).getD 2 0) (oddBottom (swapW (run k)))) ∧
    (evenBlock k).Sublist
      (edgesFrom ((evenQ (twoExit k)).getD 0 0 + F2Word.sum (evenBottom (swapW (run k))) +
        F2Word.sum (evenRight (swapW (run k))))
        ((evenBottom (swapW (run k))).map Unit4.neg ++ (evenRight (swapW (run k))).map Unit4.neg)) := by
  constructor
  · have h := OrderedContactRotation.sublist (turnOffset k) ((oddQ (exitWord k)).getD 0 0)
      ((evenRight (run k)).reverse) (ThreeOneVerticalPhysicalJ0.orderedPhysical k)
      (ThreeOneVerticalOrderedJ0.ordered_side_sublists k).2
    have hr := h.reverse.map edgeRev
    change (oddBlock k).Sublist (ThreeOneOddOrderedDispatch.reverseEdges
      (edgesFrom (rotI ((oddQ (exitWord k)).getD 0 0) + turnOffset k)
        (((evenRight (run k)).reverse).map Unit4.mulI))) at hr
    rw [ThreeOneOddOrderedDispatch.reverseEdges_walk, (canonical_anchors k).1,
      (canonical_words k).1] at hr
    exact hr
  · have h := OrderedContactRotation.sublist (turnOffset k)
      ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddBottom (run k)))
      (oddRight (run k) ++ (oddBottom (run k)).map Unit4.neg)
      (ThreeOneVerticalPhysicalJ0.orderedPhysical k)
      (ThreeOneVerticalOrderedJ0.ordered_side_sublists k).1
    change (evenBlock k).Sublist _ at h
    rw [(canonical_anchors k).2,(canonical_words k).2] at h
    exact h

/-- The complete turned even-directed list with its two separated components. -/
theorem even_block_literal (k : ℕ) :
    evenBlock k = [(((2 * denominator k + 1,4 * denominator k - 2),
        (2 * denominator k,4 * denominator k - 2)) : GInt × GInt),
      ((denominator k + 2,3 * denominator k),(denominator k + 1,3 * denominator k)),
      ((denominator k + 1,3 * denominator k),(denominator k + 1,3 * denominator k - 1))] := by
  rw [evenBlock,ThreeOneVerticalOrderedJ0.ordered_physical_eq,(target_placements k).2.2]
  simp [ThreeOneVerticalPhysicalJ0.physicalList,ThreeOneVerticalPhysicalJ0.edgeA,
    ThreeOneVerticalPhysicalJ0.edgeB,ThreeOneVerticalPhysicalJ0.edgeC,transE,rotE,rotI,
    Function.comp_def,Prod.mk_add_mk,Prod.ext_iff]
  omega

/-- Full physical and canonical ordered target interface at the actual target copies. -/
theorem ordered_physical_interface (k : ℕ) :
    (oddBlock k).Sublist (edgesFrom ((evenP (twoExit k)).getD 2 0) (oddBottom (swapW (run k)))) ∧
    (evenBlock k).Sublist
      (edgesFrom ((evenQ (twoExit k)).getD 0 0 + F2Word.sum (evenBottom (swapW (run k))) +
        F2Word.sum (evenRight (swapW (run k))))
        ((evenBottom (swapW (run k))).map Unit4.neg ++ (evenRight (swapW (run k))).map Unit4.neg)) ∧
    oddBlock k = ThreeOneOddOrderedDispatch.reverseEdges (evenBlock k) ∧
    (∀ e, e ∈ oddBlock k ↔ e ∈ (targetOddCells k).boundaryEdges ∧ edgeRev e ∈ (targetEvenCells k).boundaryEdges) ∧
    (∀ e, e ∈ evenBlock k ↔ e ∈ (targetEvenCells k).boundaryEdges ∧ edgeRev e ∈ (targetOddCells k).boundaryEdges) := by
  exact ⟨(canonical_sublists k).1,(canonical_sublists k).2,rfl,odd_block_iff k,even_block_iff k⟩

/-- Smallest run: actual target placements and the entire even-directed edge list. -/
theorem zero_case :
    (evenP (twoExit 0)).getD 2 0 = (3,11) ∧ (evenQ (twoExit 0)).getD 0 0 = (6,4) ∧
    evenBlock 0 = [(((9,14),(8,14)) : GInt × GInt), ((6,12),(5,12)), ((5,12),(5,11))] := by
  refine ⟨?_,?_,?_⟩
  · simpa [denominator] using (literal_placements 0).1
  · simpa [denominator] using (literal_placements 0).2
  · simpa [denominator] using even_block_literal 0

end FLatticePaper.Tiles.TwoOneVerticalOrderedJ0
