import FLatticePaper.Tiles.ThreeOneRightOrderedJ3
import FLatticePaper.Tiles.TwoOneVerticalOrderedJ0

/-! The actual quarter-turn of the first-exit odd P[0]/Q[3] horizontal contact. -/
namespace FLatticePaper.Tiles.TwoOneRightOrderedJ3
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak JointRot
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeOneHorizontal
open BoundaryTransport BoundaryWalks StandardBoundary StackedPaths
open TwoOneOrderedPhysicalJ1

private theorem phase_exit (k : ℕ) : phase (exitWord k) = 1 := by
  simp [exitWord,run,phase,List.count_replicate]

/-- The actual source Q[3]/P[0] copies turn to target P[1]/Q[0]. -/
theorem rotated_offsets (k : ℕ) :
    (evenP (twoExit k)).getD 1 0 =
      mulI ((oddQ (exitWord k)).getD 3 0) + tF (parentsAt (exitWord k)).even -
        tF ((parentsAt (exitWord k)).current .odd) ∧
    (evenQ (twoExit k)).getD 0 0 =
      mulI ((oddP (exitWord k)).getD 0 0) + tF (parentsAt (exitWord k)).odd -
        tF ((parentsAt (exitWord k)).current .odd) := by
  constructor
  · simpa [swapped_exit,phase_exit,RotationOffsets.oddQToEvenP] using
      RotationOffsets.oddQ_to_evenP (exitWord k) ⟨3,by decide⟩
  · exact (TwoOneOrderedPhysicalJ1.rotated_offsets k).2

/-- The literal target copy placements and actual swapped registers. -/
theorem target_placements (k : ℕ) :
    (evenP (twoExit k)).getD 1 0 = (-1,denominator k + 1) ∧
    (evenQ (twoExit k)).getD 0 0 = (denominator k + 2,denominator k) ∧
    regsAt (twoExit k) = (some (swapW (run k)),some (swapW (run k))) := by
  have hp : mulI ((oddQ (exitWord k)).getD 3 0) + tF (parentsAt (exitWord k)).even -
      tF ((parentsAt (exitWord k)).current .odd) =
      mulI ((oddQ (exitWord k)).getD 3 0) - mulI ((oddQ (exitWord k)).getD 2 0) +
        (evenP (twoExit k)).getD 0 0 := by
    rw [(TwoOneOrderedPhysicalJ1.rotated_offsets k).1]
    abel
  refine ⟨?_,(TwoOneOrderedPhysicalJ1.target_placements k).2.1,target_registers k⟩
  rw [(rotated_offsets k).1,hp,(ThreeOneRightOrderedJ3.actual_offsets k).2,
    (ThreeOnePhysicalJ1.actual_offsets k).2,(TwoOneOrderedPhysicalJ1.target_placements k).1]
  ext <;> simp [mulI]; ring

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

/-- The actual target P[1] odd and Q[0] even cell copies. -/
def targetOddCells (k : ℕ) : CellTile :=
  shift (cellTileOf (oddTile (swapW (run k)))) ((evenP (twoExit k)).getD 1 0)
def targetEvenCells (k : ℕ) : CellTile :=
  shift (cellTileOf (evenTile (swapW (run k)))) ((evenQ (twoExit k)).getD 0 0)

/-- The actual target copies are the stated source copies under the same affine turn. -/
theorem target_copy_cells (k : ℕ) :
    shift (rotCells (ThreeOneRightOrderedJ3.evenCells k)) (turnOffset k) = targetOddCells k ∧
    shift (rotCells (ThreeOneRightOrderedJ3.oddCells k)) (turnOffset k) = targetEvenCells k := by
  have hq : (parentsAt (exitWord k)).even = fracEven (run k) :=
    (WeakStepAssembly.regsAt_parents (exitWord k)).2 (run k) (by rw [registers_exit])
  constructor
  · exact turn_copy (evenTile (run k)) (oddTile (swapW (run k))) (fracEven (run k))
      ((parentsAt (exitWord k)).current .odd) ((oddQ (exitWord k)).getD 3 0)
      ((evenP (twoExit k)).getD 1 0) (rot_standard_tiles (run k)).2
      (by simpa only [hq] using (rotated_offsets k).1)
  · exact (TwoOneOrderedPhysicalJ1.target_copy_cells k).2

/-- The exact source even-directed block after the positive affine turn. -/
def oddBlock (k : ℕ) : List (GInt × GInt) :=
  (ThreeOneRightOrderedJ3.physicalBlock k).map (transE (turnOffset k) ∘ rotE)

/-- The target even direction reverses the entire order and endpoints. -/
def evenBlock (k : ℕ) : List (GInt × GInt) := ThreeOneOddOrderedDispatch.reverseEdges (oddBlock k)

/-- The turned odd-directed list is exactly the complete shared target physical interface. -/
theorem odd_block_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ oddBlock k ↔ e ∈ (targetOddCells k).boundaryEdges ∧ edgeRev e ∈ (targetEvenCells k).boundaryEdges := by
  let inv (z : GInt) : GInt := rotR (z - turnOffset k)
  have hinv (z : GInt) : rotI (inv z) + turnOffset k = z := by
    ext <;> simp [inv,rotI,rotR,Prod.fst_sub,Prod.snd_sub]
  let e0 : GInt × GInt := (inv e.1,inv e.2)
  have he0 : transE (turnOffset k) (rotE e0) = e := by
    apply Prod.ext <;> simp [transE,rotE,e0,hinv]
  have hphysical (f : GInt × GInt) :
      (transE (turnOffset k) (rotE f) ∈ (targetOddCells k).boundaryEdges ∧
        edgeRev (transE (turnOffset k) (rotE f)) ∈ (targetEvenCells k).boundaryEdges) ↔
      f ∈ ThreeOneRightOrderedJ3.physicalBlock k := by
    rw [← (target_copy_cells k).1, ← (target_copy_cells k).2, OrderedContactRotation.shared_edge,
      ThreeOneRightOrderedJ3.block_physical_iff]
    change (f ∈ (ThreeOneRightOrderedJ3.evenCells k).boundaryEdges ∧
      (f.2,f.1) ∈ (ThreeOneRightOrderedJ3.oddCells k).boundaryEdges) ↔
      ((f.2,f.1) ∈ (ThreeOneRightOrderedJ3.oddCells k).boundaryEdges ∧
        f ∈ (ThreeOneRightOrderedJ3.evenCells k).boundaryEdges)
    exact and_comm
  rw [← he0,hphysical]
  unfold oddBlock
  rw [List.mem_map]
  constructor
  · rintro ⟨a,ha,h⟩
    have hi : Function.Injective (transE (turnOffset k) ∘ rotE) :=
      (transE_injective _).comp rotE_injective
    exact hi h ▸ ha
  · intro h
    exact ⟨e0,h,rfl⟩

/-- Exact complete physical membership in the even direction. -/
theorem even_block_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ evenBlock k ↔ e ∈ (targetEvenCells k).boundaryEdges ∧ edgeRev e ∈ (targetOddCells k).boundaryEdges := by
  rw [evenBlock,ThreeOneOddOrderedDispatch.mem_reverseEdges,odd_block_iff]
  simp only [edgeRev,Prod.mk.eta,and_comm]

/-- The actual turned side anchors at P[1] and Q[0]. -/
theorem canonical_anchors (k : ℕ) :
    rotI ((oddQ (exitWord k)).getD 3 0) + turnOffset k =
      (evenP (twoExit k)).getD 1 0 + F2Word.sum (oddBottom (swapW (run k))) ∧
    rotI ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddRight (run k))) + turnOffset k =
      (evenQ (twoExit k)).getD 0 0 := by
  have hB : F2Word.sum (oddBottom (swapW (run k))) = -rotI (F2Word.sum (evenRight (run k))) := by
    rw [← (TwoOneCanonicalBoundaryJ1.exchanged_words (run k)).1]
    ext <;> simp [sum_fst_mulNegI,sum_snd_mulNegI,rotI]
  have hs : F2Word.sum (oddBottom (swapW (run k))) = (denominator k + 2,denominator k - 1) := by
    rw [hB]
    have h := (TwoOneCanonicalBoundaryJ1.canonical_starts k).1
    rw [show F2Word.sum ((TwoOneCanonicalBoundaryJ1.evenRotWord k).take
      (TwoOneCanonicalBoundaryJ1.evenCut k)) = rotI (F2Word.sum (evenRight (run k))) from
        TwoOneCanonicalBoundaryJ1.cut_sum _ _] at h
    rw [(TwoOneOrderedPhysicalJ1.target_path_starts k).1,(TwoOneOrderedPhysicalJ1.target_placements k).1] at h
    calc
      -rotI (F2Word.sum (evenRight (run k))) =
          (denominator k + 2,denominator k - 1) -
            ((denominator k + 2,denominator k - 1) + rotI (F2Word.sum (evenRight (run k)))) := by abel
      _ = (denominator k + 2,denominator k - 1) := by rw [h]; simp
  constructor
  · rw [(ThreeOneRightOrderedJ3.actual_offsets k).2,(TwoOneOrderedPhysicalJ1.target_placements k).2.2,
      (target_placements k).1,hs]
    ext <;> simp [rotI] <;> ring
  · rw [(TwoOneOrderedPhysicalJ1.target_path_starts k).2,(target_placements k).2.1]

/-- Both complete directed lists embed in the actual canonical target side paths. -/
theorem canonical_sublists (k : ℕ) :
    (oddBlock k).Sublist
      (edgesFrom ((evenP (twoExit k)).getD 1 0 + F2Word.sum (oddBottom (swapW (run k))))
        (oddRight (swapW (run k)))) ∧
    (evenBlock k).Sublist
      (edgesFrom ((evenQ (twoExit k)).getD 0 0 + F2Word.sum (evenRight (swapW (run k))))
        ((evenRight (swapW (run k))).map Unit4.neg)) := by
  have ho : (oddBottom (run k)).reverse.map Unit4.mulI = (evenRight (swapW (run k))).reverse := by
    rw [← (TwoOneCanonicalBoundaryJ1.exchanged_words (run k)).2.2.2]
    simp only [List.map_reverse]
  have h := (ThreeOneRightOrderedJ3.canonical_side_sublists k)
  constructor
  · have hr := OrderedContactRotation.sublist (turnOffset k) ((oddQ (exitWord k)).getD 3 0)
      (evenBottom (run k)) (ThreeOneRightOrderedJ3.physicalBlock k) h.1
    rw [(canonical_anchors k).1] at hr
    rw [← (TwoOneCanonicalBoundaryJ1.exchanged_words (run k)).2.1]
    exact hr
  · have hr := OrderedContactRotation.sublist (turnOffset k)
      ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddRight (run k)))
      ((oddBottom (run k)).reverse) (ThreeOneRightOrderedJ3.physicalBlock k) h.2
    rw [(canonical_anchors k).2,ho] at hr
    have hrev := hr.reverse.map edgeRev
    change (evenBlock k).Sublist (ThreeOneOddOrderedDispatch.reverseEdges
      (edgesFrom ((evenQ (twoExit k)).getD 0 0) ((evenRight (swapW (run k))).reverse))) at hrev
    rw [ThreeOneOddOrderedDispatch.reverseEdges_walk] at hrev
    have hs : F2Word.sum ((evenRight (swapW (run k))).reverse) =
        F2Word.sum (evenRight (swapW (run k))) := by simp [F2Word.sum,List.map_reverse]
    have hw : F2Word.hat ((evenRight (swapW (run k))).reverse) =
        (evenRight (swapW (run k))).map Unit4.neg := by simp [F2Word.hat]
    simpa only [hs,hw] using hrev

/-- The complete target odd-directed physical list is this upward interval. -/
theorem odd_block_interval (k : ℕ) (e : GInt × GInt) :
    e ∈ oddBlock k ↔ ∃ y : ℤ, 2 * denominator k + 1 ≤ y ∧ y ≤ 3 * denominator k - 1 ∧
      e = (((denominator k + 1,y),(denominator k + 1,y + 1)) : GInt × GInt) := by
  have hturn (x : ℤ) :
      transE (turnOffset k) (rotE (((x,denominator k + 2),(x + 1,denominator k + 2)) : GInt × GInt)) =
        (((denominator k + 1,x + 2 * denominator k - 2),
          (denominator k + 1,x + 2 * denominator k - 1)) : GInt × GInt) := by
    rw [(TwoOneOrderedPhysicalJ1.target_placements k).2.2]
    ext <;> simp [transE,rotE,rotI] <;> ring
  rw [oddBlock,List.mem_map]
  constructor
  · rintro ⟨a,ha,h⟩
    obtain ⟨x,hx,hx',rfl⟩ := (ThreeOneRightOrderedJ3.block_interval k a).1 ha
    refine ⟨x + 2 * denominator k - 2,by omega,by omega,?_⟩
    simp only [Function.comp_apply,hturn] at h
    have hy : x + 2 * denominator k - 1 = x + 2 * denominator k - 2 + 1 := by omega
    rw [← hy]
    exact h.symm
  · rintro ⟨y,hy,hy',rfl⟩
    let x : ℤ := y - 2 * denominator k + 2
    refine ⟨(((x,denominator k + 2),(x + 1,denominator k + 2)) : GInt × GInt),?_,?_⟩
    · apply (ThreeOneRightOrderedJ3.block_interval k _).2
      exact ⟨x,by dsimp [x]; omega,by dsimp [x]; omega,rfl⟩
    · simp only [Function.comp_apply,hturn]
      dsimp [x]
      congr 2 <;> omega

/-- Complete actual physical membership, opposite order and both canonical side paths. -/
theorem ordered_physical_interface (k : ℕ) :
    (oddBlock k).Sublist
      (edgesFrom ((evenP (twoExit k)).getD 1 0 + F2Word.sum (oddBottom (swapW (run k))))
        (oddRight (swapW (run k)))) ∧
    (evenBlock k).Sublist
      (edgesFrom ((evenQ (twoExit k)).getD 0 0 + F2Word.sum (evenRight (swapW (run k))))
        ((evenRight (swapW (run k))).map Unit4.neg)) ∧
    evenBlock k = ThreeOneOddOrderedDispatch.reverseEdges (oddBlock k) ∧
    (∀ e, e ∈ oddBlock k ↔ e ∈ (targetOddCells k).boundaryEdges ∧ edgeRev e ∈ (targetEvenCells k).boundaryEdges) ∧
    (∀ e, e ∈ evenBlock k ↔ e ∈ (targetEvenCells k).boundaryEdges ∧ edgeRev e ∈ (targetOddCells k).boundaryEdges) := by
  exact ⟨(canonical_sublists k).1,(canonical_sublists k).2,rfl,odd_block_iff k,even_block_iff k⟩

/-- Actual target placements and exact turned list in the smallest run. -/
theorem zero_case :
    (evenP (twoExit 0)).getD 1 0 = (-1,5) ∧ (evenQ (twoExit 0)).getD 0 0 = (6,4) ∧
    oddBlock 0 = [(((5,9),(5,10)) : GInt × GInt), ((5,10),(5,11)), ((5,11),(5,12))] := by
  refine ⟨?_,?_,?_⟩
  · simpa [denominator] using (target_placements 0).1
  · simpa [denominator] using (target_placements 0).2.1
  · rw [oddBlock,ThreeOneRightOrderedJ3.zero_case.2.2,(TwoOneOrderedPhysicalJ1.target_placements 0).2.2]
    norm_num [transE,rotE,rotI,Function.comp_def,denominator]

end FLatticePaper.Tiles.TwoOneRightOrderedJ3
