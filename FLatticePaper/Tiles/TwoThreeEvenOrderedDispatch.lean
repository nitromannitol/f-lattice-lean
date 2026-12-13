import FLatticePaper.Tiles.ThreeTwoOddOrderedDispatch
import FLatticePaper.Tiles.TwoThreeCanonicalBoundaryJ1

/-! Complete ordered mixed interfaces at the even child of the swapped second exit. -/

namespace FLatticePaper.Tiles.TwoThreeEvenOrderedDispatch

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak JointRot
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeTwoEven FourWalks
open BoundaryTransport BoundaryWalks StandardBoundary

abbrev twoExit := TwoThreeOrderedPhysicalJ1.twoExit

/-- The target P index is the source Q index. The target Q index interchanges 0 and 1. -/
def targetQ (i : Fin 2) : Fin 2 := ![1, 0] i

def turnOffset (k : ℕ) : Site := -tF ((parentsAt (exitWord k)).current .odd)

def targetOddCells (k : ℕ) (j : Fin 4) : CellTile :=
  shift (cellTileOf (oddTile (swapW (evenRun k)))) ((evenP (twoExit k)).getD j.val 0)

def targetEvenCells (k : ℕ) (i : Fin 2) : CellTile :=
  shift (cellTileOf (evenTile (swapW (oddRun k)))) ((evenQ (twoExit k)).getD i.val 0)

/-- The exchanged registers and offset equations use the actual second-exit phase. -/
theorem target_offsets (k : ℕ) (i : Fin 2) (j : Fin 4) :
    regsAt (twoExit k) = (some (swapW (evenRun k)), some (swapW (oddRun k))) ∧
    (evenP (twoExit k)).getD j.val 0 =
      mulI ((oddQ (exitWord k)).getD j.val 0) + tF (parentsAt (exitWord k)).even -
        tF ((parentsAt (exitWord k)).current .odd) ∧
    (evenQ (twoExit k)).getD (targetQ i).val 0 =
      mulI ((oddP (exitWord k)).getD i.val 0) + tF (parentsAt (exitWord k)).odd -
        tF ((parentsAt (exitWord k)).current .odd) := by
  refine ⟨?_, ?_, ?_⟩
  · change regsAt (TwoThreeOrderedPhysicalJ1.twoExit k) = _
    rw [← TwoThreeOrderedPhysicalJ1.swapped_exit, JointRot.regsAt_swapW, registers_exit]
    rfl
  · have h := RotationOffsets.oddQ_to_evenP (exitWord k) j
    have hj : RotationOffsets.oddQToEvenP false j = j := by fin_cases j <;> decide
    simpa [TwoThreeOrderedPhysicalJ1.swapped_exit, phase_exit, hj] using h
  · simpa [TwoThreeOrderedPhysicalJ1.swapped_exit, phase_exit, RotationOffsets.oddPToEvenQ, targetQ] using
      RotationOffsets.oddP_to_evenQ (exitWord k) i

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
      SeamSymm.cellTileOf_shift, SeamSymm.cellTileOf_shift]
    rfl
  rw [hcells, shift_shift, shift_shift]
  simp

/-- The two turned cell copies have the actual target placements. -/
theorem target_copies (k : ℕ) (i : Fin 2) (j : Fin 4) :
    shift (rotCells (ThreeTwoOddOrderedDispatch.evenCells k j)) (turnOffset k) =
      targetOddCells k j ∧
    shift (rotCells (ThreeTwoOddOrderedDispatch.oddCells k i)) (turnOffset k) =
      targetEvenCells k (targetQ i) := by
  have hp : (parentsAt (exitWord k)).odd = fracOdd (oddRun k) :=
    (WeakStepAssembly.regsAt_parents (exitWord k)).1 (oddRun k) (by rw [registers_exit])
  have hq : (parentsAt (exitWord k)).even = fracEven (evenRun k) :=
    (WeakStepAssembly.regsAt_parents (exitWord k)).2 (evenRun k) (by rw [registers_exit])
  constructor
  · exact turn_copy (evenTile (evenRun k)) (oddTile (swapW (evenRun k))) (fracEven (evenRun k))
      ((parentsAt (exitWord k)).current .odd) ((oddQ (exitWord k)).getD j.val 0)
      ((evenP (twoExit k)).getD j.val 0) (rot_standard_tiles (evenRun k)).2
      (by simpa only [hq] using (target_offsets k i j).2.1)
  · exact turn_copy (oddTile (oddRun k)) (evenTile (swapW (oddRun k))) (fracOdd (oddRun k))
      ((parentsAt (exitWord k)).current .odd) ((oddP (exitWord k)).getD i.val 0)
      ((evenQ (twoExit k)).getD (targetQ i).val 0) (rot_standard_tiles (oddRun k)).1
      (by simpa only [hp] using (target_offsets k i j).2.2)

def turnEdge (k : ℕ) : GInt × GInt → GInt × GInt :=
  transE (turnOffset k) ∘ rotE

def targetOddBlock (k : ℕ) (i : Fin 2) (j : Fin 4) : List (GInt × GInt) :=
  (ThreeTwoOddOrderedDispatch.evenBlock k i j).map (turnEdge k)

def targetEvenBlock (k : ℕ) (i : Fin 2) (j : Fin 4) : List (GInt × GInt) :=
  (ThreeTwoOddOrderedDispatch.oddBlock k i j).map (turnEdge k)

private theorem turn_block_iff (k : ℕ) (X Y : CellTile) (xs : List (GInt × GInt))
    (hxs : ∀ e, e ∈ xs ↔ e ∈ X.boundaryEdges ∧ edgeRev e ∈ Y.boundaryEdges)
    (e : GInt × GInt) :
    e ∈ xs.map (turnEdge k) ↔
      e ∈ CellTile.boundaryEdges (shift (rotCells X) (turnOffset k)) ∧
      edgeRev e ∈ CellTile.boundaryEdges (shift (rotCells Y) (turnOffset k)) := by
  let inv (z : GInt) : GInt := rotR (z - turnOffset k)
  have hinv (z : GInt) : rotI (inv z) + turnOffset k = z := by
    ext <;> simp [inv, rotI, rotR, Prod.fst_sub, Prod.snd_sub]
  let e₀ : GInt × GInt := (inv e.1, inv e.2)
  have he : turnEdge k e₀ = e := by
    apply Prod.ext <;> simp [turnEdge, transE, rotE, e₀, hinv]
  change e ∈ xs.map (turnEdge k) ↔ _
  rw [← he]
  change turnEdge k e₀ ∈ xs.map (turnEdge k) ↔
    transE (turnOffset k) (rotE e₀) ∈ _ ∧ edgeRev (transE (turnOffset k) (rotE e₀)) ∈ _
  rw [OrderedContactRotation.shared_edge, ← hxs, List.mem_map]
  constructor
  · rintro ⟨a, ha, h⟩
    have injective : Function.Injective (turnEdge k) :=
      (transE_injective _).comp rotE_injective
    exact injective h ▸ ha
  · intro h
    exact ⟨e₀, h, rfl⟩

/-- Both target lists contain exactly the actual physical interface in their direction. -/
theorem target_physical_iff (k : ℕ) (i : Fin 2) (j : Fin 4) (e : GInt × GInt) :
    (e ∈ targetOddBlock k i j ↔
      e ∈ (targetOddCells k j).boundaryEdges ∧
      edgeRev e ∈ (targetEvenCells k (targetQ i)).boundaryEdges) ∧
    (e ∈ targetEvenBlock k i j ↔
      e ∈ (targetEvenCells k (targetQ i)).boundaryEdges ∧
      edgeRev e ∈ (targetOddCells k j).boundaryEdges) := by
  rw [← (target_copies k i j).1, ← (target_copies k i j).2]
  exact ⟨turn_block_iff k _ _ _ (ThreeTwoOddOrderedDispatch.even_physical_iff k i j) e,
    turn_block_iff k _ _ _ (ThreeTwoOddOrderedDispatch.odd_physical_iff k i j) e⟩

/-- Both ordered lists embed in the corresponding turned anchored side words. -/
theorem target_turned_sublists (k : ℕ) (i : Fin 2) (j : Fin 4) :
    let p := ThreeTwoOddOrderedDispatch.evenPath k i j
    let q := ThreeTwoOddOrderedDispatch.oddPath k i j
    (targetOddBlock k i j).Sublist
      (edgesFrom (rotI p.1 + turnOffset k) (p.2.map Unit4.mulI)) ∧
    (targetEvenBlock k i j).Sublist
      (edgesFrom (rotI q.1 + turnOffset k) (q.2.map Unit4.mulI)) := by
  have h := ThreeTwoOddOrderedDispatch.canonical_sublists k i j
  exact ⟨OrderedContactRotation.sublist (turnOffset k) _ _ _ h.2,
    OrderedContactRotation.sublist (turnOffset k) _ _ _ h.1⟩

/-- Direct and reflected vertical rows retain both pieces at the second swapped even exit. -/
theorem vertical_indices : targetQ 0 = 1 ∧ targetQ 1 = 0 := by decide

private theorem right_turn {r : F2Word} {f : Fraction}
    (h : F2Word.sum r - gOne = texV2 f) :
    rotI (F2Word.sum r) = tF f := by
  rw [sub_eq_iff_eq_add.mp h]
  apply Prod.ext
  · simp [rotI, texV2, gOne, tF, tV]
  · simp [rotI, texV2, gOne, tF, tV]
    ring

/-- The canonical starts use the actual target placements, including the empty register. -/
theorem target_canonical_starts (k : ℕ) (i : Fin 2) (j : Fin 4) :
    rotI ((oddQ (exitWord k)).getD j.val 0 + F2Word.sum (evenRight (evenRun k))) +
        turnOffset k = (evenP (twoExit k)).getD j.val 0 ∧
    rotI ((oddP (exitWord k)).getD i.val 0 + F2Word.sum (oddRight (oddRun k))) +
        turnOffset k = (evenQ (twoExit k)).getD (targetQ i).val 0 := by
  have hp := (WeakStepAssembly.regsAt_parents (exitWord k)).1 (oddRun k) (by rw [registers_exit])
  have hq := (WeakStepAssembly.regsAt_parents (exitWord k)).2 (evenRun k) (by rw [registers_exit])
  have ho := right_turn (sum_oddRight (oddRun k))
  have he := right_turn (sum_evenRight (evenRun k))
  rw [rotI_add, rotI_add, ho, he, (target_offsets k i j).2.1, (target_offsets k i j).2.2, hp, hq]
  constructor <;> simp only [rotI, mulI, turnOffset, sub_eq_add_neg]

private theorem side_anchors (c v a : Site) (b r B R : F2Word)
    (ha : rotI (c + F2Word.sum r) + v = a)
    (hB : B = r.map Unit4.mulNegI) (hR : R = b.map Unit4.mulI) :
    rotI c + v = a + F2Word.sum B ∧
    rotI (c + F2Word.sum b) + v = a + F2Word.sum B + F2Word.sum R ∧
    rotI (c + F2Word.sum r) + v = a ∧
    rotI (c + F2Word.sum b + F2Word.sum r) + v = a + F2Word.sum R ∧
    rotI (c + (F2Word.sum b + F2Word.sum r)) + v = a + F2Word.sum R := by
  have hb : F2Word.sum B = -rotI (F2Word.sum r) := by
    rw [hB]
    ext <;> simp [sum_fst_mulNegI, sum_snd_mulNegI, rotI]
  have hr : F2Word.sum R = rotI (F2Word.sum b) := by rw [hR, F2Word_sum_map_mulI]
  rw [rotI_add] at ha
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [← ha, hb, hr, rotI_add] <;> abel

private theorem side_words (b r B R : F2Word)
    (hB : B = r.map Unit4.mulNegI) (hR : R = b.map Unit4.mulI) :
    b.map Unit4.mulI = R ∧
    (b.map Unit4.neg).map Unit4.mulI = R.map Unit4.neg ∧
    r.map Unit4.mulI = B.map Unit4.neg ∧
    (r.map Unit4.neg).map Unit4.mulI = B := by
  rw [hB, hR]
  simp [List.map_map, Function.comp_def, Unit4.mulI_neg, Unit4.neg_mulNegI, Unit4.neg_mulI]

/-- The actual target odd canonical side, starting at the relevant placed corner. -/
def targetOddPath (k : ℕ) (i : Fin 2) (j : Fin 4) : Site × F2Word :=
  let p := (evenP (twoExit k)).getD j.val 0
  let B := oddBottom (swapW (evenRun k))
  let R := oddRight (swapW (evenRun k))
  match i.val, j.val with
  | 0, 1 => (p + F2Word.sum B + F2Word.sum R, B.map Unit4.neg ++ R.map Unit4.neg)
  | 0, 2 => (p + F2Word.sum B, R)
  | 0, 3 => (p + F2Word.sum B, R)
  | 1, 0 => (p + F2Word.sum R, R.map Unit4.neg)
  | 1, 1 => (p + F2Word.sum R, R.map Unit4.neg)
  | 1, 2 => (p, B ++ R)
  | _, _ => (0, [])

/-- The actual target even canonical side, starting at the relevant placed corner. -/
def targetEvenPath (k : ℕ) (i : Fin 2) (j : Fin 4) : Site × F2Word :=
  let q := (evenQ (twoExit k)).getD (targetQ i).val 0
  let B := evenBottom (swapW (oddRun k))
  let R := evenRight (swapW (oddRun k))
  match i.val, j.val with
  | 0, 1 => (q, B)
  | 0, 2 => (q + F2Word.sum R, R.map Unit4.neg)
  | 0, 3 => (q + F2Word.sum R, R.map Unit4.neg)
  | 1, 0 => (q + F2Word.sum B, R)
  | 1, 1 => (q + F2Word.sum B, R)
  | 1, 2 => (q + F2Word.sum B + F2Word.sum R, B.map Unit4.neg)
  | _, _ => (0, [])

/-- The complete directed lists are ordered on the actual target canonical sides. -/
theorem target_canonical_sublists (k : ℕ) (i : Fin 2) (j : Fin 4) :
    (targetOddBlock k i j).Sublist (edgesFrom (targetOddPath k i j).1 (targetOddPath k i j).2) ∧
    (targetEvenBlock k i j).Sublist (edgesFrom (targetEvenPath k i j).1 (targetEvenPath k i j).2) := by
  have ha := target_canonical_starts k i j
  have he := TwoOneCanonicalBoundaryJ1.exchanged_words (evenRun k)
  have ho := TwoOneCanonicalBoundaryJ1.exchanged_words (oddRun k)
  obtain ⟨he0, he1, he2, he3, he4⟩ := side_anchors _ _ _ _ _ _ _ ha.1 he.1.symm he.2.1.symm
  obtain ⟨ho0, ho1, ho2, ho3, ho4⟩ := side_anchors _ _ _ _ _ _ _ ha.2 ho.2.2.1.symm ho.2.2.2.symm
  obtain ⟨heB, heN, heR, heM⟩ := side_words _ _ _ _ he.1.symm he.2.1.symm
  obtain ⟨hoB, hoN, hoR, hoM⟩ := side_words _ _ _ _ ho.2.2.1.symm ho.2.2.2.symm
  have h := target_turned_sublists k i j
  fin_cases i <;> fin_cases j
  all_goals dsimp only [targetOddPath, targetEvenPath] at ⊢
  all_goals first
    | exact ⟨List.nil_sublist _, List.nil_sublist _⟩
    | dsimp only [ThreeTwoOddOrderedDispatch.evenPath, ThreeTwoOddOrderedDispatch.oddPath] at h
      simpa only [List.map_append, he0, he1, he2, he3, he4, ho0, ho1, ho2, ho3, ho4,
        heB, heN, heR, heM, hoB, hoN, hoR, hoM] using h

/-- Exchanging directions reverses both edge order and endpoints on the actual target. -/
theorem target_opposite_order (k : ℕ) (i : Fin 2) (j : Fin 4) :
    targetOddBlock k i j = ThreeOneOddOrderedDispatch.reverseEdges (targetEvenBlock k i j) := by
  simp [targetOddBlock, targetEvenBlock, ThreeTwoOddOrderedDispatch.evenBlock,
    ThreeOneOddOrderedDispatch.reverseEdges, turnEdge, List.map_map, Function.comp_def, edgeRev,
    transE, rotE]

/-- Complete physical membership and both anchored canonical side paths. -/
theorem target_ordered_interface (k : ℕ) (i : Fin 2) (j : Fin 4) :
    (targetOddBlock k i j).Sublist (edgesFrom (targetOddPath k i j).1 (targetOddPath k i j).2) ∧
    (targetEvenBlock k i j).Sublist (edgesFrom (targetEvenPath k i j).1 (targetEvenPath k i j).2) ∧
    targetOddBlock k i j = ThreeOneOddOrderedDispatch.reverseEdges (targetEvenBlock k i j) ∧
    (∀ e, e ∈ targetOddBlock k i j ↔ e ∈ (targetOddCells k j).boundaryEdges ∧
      edgeRev e ∈ (targetEvenCells k (targetQ i)).boundaryEdges) ∧
    (∀ e, e ∈ targetEvenBlock k i j ↔ e ∈ (targetEvenCells k (targetQ i)).boundaryEdges ∧
      edgeRev e ∈ (targetOddCells k j).boundaryEdges) :=
  ⟨(target_canonical_sublists k i j).1, (target_canonical_sublists k i j).2,
    target_opposite_order k i j, fun e => (target_physical_iff k i j e).1,
    fun e => (target_physical_iff k i j e).2⟩

/-- The smallest exit has the actual swapped registers, including its empty odd register. -/
theorem zero_registers : regsAt (twoExit 0) = (some [], some [Digit.two]) :=
  (target_offsets 0 0 0).1

end FLatticePaper.Tiles.TwoThreeEvenOrderedDispatch
