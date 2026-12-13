import FLatticePaper.Tiles.ThreeTwoOddLeftOrderedJ2

/-! The actual child-half-turn mate P[1]/Q[1] of the second-exit left contact. -/
namespace FLatticePaper.Tiles.ThreeTwoOddLeftReflectedJ1
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeTwoEven
open StandardBoundary StackedPaths BoundaryWalks FourWalks

/-- The exact second-exit child half-turn centre. -/
def childCentre (k : ℕ) : Site := (2 * den k + 2, 2 * den k + 4)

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
private theorem odd_centre (k : ℕ) :
    halfTurnCentre (oddTile (oddRun k)) = (den k + 2, den k + 2) := by
  rw [SiteHullOdd.centre_odd]
  have hf : curO (oddRun k) = ⟨1, den k⟩ := by
    dsimp [curO, oddRun, den, halfDen]
    rw [BaseTileProps.cur_odd_three]
    congr 1
  rw [hf]
  ext <;> simp <;> ring
private theorem even_centre (k : ℕ) :
    halfTurnCentre (evenTile (evenRun k)) = (2, den k) := by
  rw [SiteHullEven.centre_even]
  have hf : curE (evenRun k) = ⟨1, den k - 1⟩ := by
    dsimp [curE, evenRun, den, halfDen]
    rw [BaseTileProps.cur_even_three]
    congr 1
    ring
  rw [hf]
  ext
  · simp
  · simp
    omega

/-- The exact target offsets and simultaneous child half-turn placement charts. -/
theorem reflected_placements (k : ℕ) :
    (oddP (exitWord k)).getD 1 0 = (2 - den k, den k) ∧
    (oddQ (exitWord k)).getD 1 0 = (den k - 1, 1) ∧
    childCentre k - (oddP (exitWord k)).getD 1 0 =
      halfTurnCentre (oddTile (oddRun k)) + (oddP (exitWord k)).getD 0 0 ∧
    childCentre k - (oddQ (exitWord k)).getD 1 0 =
      halfTurnCentre (evenTile (evenRun k)) + (oddQ (exitWord k)).getD 2 0 := by
  have hp : (oddP (exitWord k)).getD 1 0 = (2 - den k, den k) := by
    simp [oddP, pOffsetsOdd, ThreeTwoEven.phase_exit, parent_even, texV1Even, texV2, Prod.ext_iff]
    omega
  have hq : (oddQ (exitWord k)).getD 1 0 = (den k - 1, 1) := by
    simp [oddQ, qOffsetsOdd, ThreeTwoEven.phase_exit, parent_odd, parent_even, texV1Odd, texV1Even, texV2]
  rw [hp, hq, (ThreeTwoOddLeftOrderedJ2.actual_offsets k).1,
    (ThreeTwoOddLeftOrderedJ2.actual_offsets k).2, odd_centre, even_centre]
  simp [childCentre, Prod.ext_iff]
  omega

/-- The actual P[1] odd and Q[1] even placed cell tiles. -/
def oddCells (k : ℕ) : CellTile :=
  shift (cellTileOf (oddTile (oddRun k))) ((oddP (exitWord k)).getD 1 0)

def evenCells (k : ℕ) : CellTile :=
  shift (cellTileOf (evenTile (evenRun k))) ((oddQ (exitWord k)).getD 1 0)

private theorem reflected_boundary_iff (T : CellTile) (a b c z : Site)
    (hchart : c - b = z + a)
    (hsym : ∀ e ∈ T.boundaryEdges, halfE z e ∈ T.boundaryEdges) (e : GInt × GInt) :
    halfE c e ∈ CellTile.boundaryEdges (shift T b) ↔ e ∈ CellTile.boundaryEdges (shift T a) := by
  rw [AltItem5.mem_boundaryEdges_shift, AltItem5.mem_boundaryEdges_shift]
  have hz : z = c - b - a := by rw [hchart]; abel
  have hmap : ((halfE c e).1 - b, (halfE c e).2 - b) =
      halfE z (e.1 - a, e.2 - a) := by
    rw [hz]
    apply Prod.ext <;> simp only [halfE] <;> abel
  rw [hmap]
  constructor
  · intro h
    have hh := hsym _ h
    simpa [halfE] using hh
  · intro h
    exact hsym _ h

/-- Exact transport of the actual odd and even placed boundaries. -/
theorem reflected_boundary_charts (k : ℕ) (e : GInt × GInt) :
    (halfE (childCentre k) e ∈ (oddCells k).boundaryEdges ↔
      e ∈ (ThreeTwoOddLeftOrderedJ2.oddCells k).boundaryEdges) ∧
    (halfE (childCentre k) e ∈ (evenCells k).boundaryEdges ↔
      e ∈ (ThreeTwoOddLeftOrderedJ2.evenCells k).boundaryEdges) := by
  constructor
  · apply reflected_boundary_iff (cellTileOf (oddTile (oddRun k))) _ _ _
      (halfTurnCentre (oddTile (oddRun k))) (reflected_placements k).2.2.1
    rw [← HorizontalPair.hP_odd]
    exact SeamSymm.symm_odd (oddRun k)
  · apply reflected_boundary_iff (cellTileOf (evenTile (evenRun k))) _ _ _
      (halfTurnCentre (evenTile (evenRun k))) (reflected_placements k).2.2.2
    rw [← HorizontalPair.hP_even]
    exact SeamSymm.symm_even (evenRun k)

/-- The exact half-turn image in the even-boundary direction. -/
def evenBlock (k : ℕ) : List (GInt × GInt) :=
  (ThreeTwoOddLeftOrderedJ2.evenBlock k).map (halfE (childCentre k))

/-- The exact half-turn image in the odd-boundary direction. -/
def oddBlock (k : ℕ) : List (GInt × GInt) :=
  (ThreeTwoOddLeftOrderedJ2.oddBlock k).map (halfE (childCentre k))

/-- The two actual boundary directions reverse both edge order and endpoints. -/
theorem opposite_block_order (k : ℕ) :
    oddBlock k = ((evenBlock k).reverse).map edgeRev := by
  simp [oddBlock, evenBlock, ThreeTwoOddLeftOrderedJ2.oddBlock,
    ThreeOneOddOrderedDispatch.reverseEdges, List.map_map,
    Function.comp_def, edgeRev, halfE]

/-- Literal complete westward interval of the reflected even-boundary list. -/
theorem even_block_interval (k : ℕ) (e : GInt × GInt) :
    e ∈ evenBlock k ↔ ∃ x : ℤ, 2 ≤ x ∧ x ≤ den k ∧
      e = (((x + 1, den k + 1), (x, den k + 1)) : GInt × GInt) := by
  rw [evenBlock, List.mem_map]
  constructor
  · rintro ⟨f,hf,rfl⟩
    obtain ⟨x,hx,hx',rfl⟩ := (ThreeTwoOddLeftOrderedJ2.block_interval k f).1 hf
    refine ⟨2 * den k + 1 - x, by omega, by omega, ?_⟩
    simp [halfE, childCentre, Prod.mk_sub_mk, Prod.ext_iff]
    omega
  · rintro ⟨x,hx,hx',rfl⟩
    refine ⟨(((2 * den k + 1 - x, den k + 3),
      (2 * den k + 2 - x, den k + 3)) : GInt × GInt), ?_, ?_⟩
    · apply (ThreeTwoOddLeftOrderedJ2.block_interval k _).2
      refine ⟨2 * den k + 1 - x, by omega, by omega, ?_⟩
      congr 2; omega
    · simp [halfE, childCentre, Prod.mk_sub_mk, Prod.ext_iff]
      omega

/-- The mapped even-directed list is the complete physical interface. -/
theorem even_block_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ evenBlock k ↔ e ∈ (evenCells k).boundaryEdges ∧
      (e.2, e.1) ∈ (oddCells k).boundaryEdges := by
  let pre := halfE (childCentre k) e
  have hpre : halfE (childCentre k) pre = e := by simp [pre, halfE]
  rw [← hpre, (reflected_boundary_charts k pre).2]
  have hrev : ((halfE (childCentre k) pre).2, (halfE (childCentre k) pre).1) =
      halfE (childCentre k) (pre.2, pre.1) := rfl
  rw [hrev, (reflected_boundary_charts k (pre.2, pre.1)).1]
  rw [and_comm, ← ThreeTwoOddLeftOrderedJ2.even_block_iff]
  unfold evenBlock
  rw [List.mem_map]
  constructor
  · rintro ⟨a, ha, h⟩
    have hinj : Function.Injective (halfE (childCentre k)) := by
      intro x y he
      have hh := congrArg (halfE (childCentre k)) he
      simpa [halfE] using hh
    exact hinj h ▸ ha
  · intro h
    exact ⟨pre, h, rfl⟩

/-- The reverse ordered image is the complete interface in odd-boundary direction. -/
theorem odd_block_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ oddBlock k ↔ e ∈ (oddCells k).boundaryEdges ∧
      (e.2, e.1) ∈ (evenCells k).boundaryEdges := by
  cases e with
  | mk a b =>
    constructor
    · intro hm
      rw [opposite_block_order] at hm
      obtain ⟨f, hf, he⟩ := List.mem_map.mp hm
      have hf' := (even_block_iff k f).1 (List.mem_reverse.mp hf)
      cases f with
      | mk x y =>
        simp only [edgeRev, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨hf'.2, hf'.1⟩
    · intro h
      rw [opposite_block_order]
      apply List.mem_map.mpr
      refine ⟨(b,a), List.mem_reverse.mpr ?_, rfl⟩
      exact (even_block_iff k (b,a)).2 ⟨h.2, h.1⟩

/-- Both transported lists embed in the actual canonical directed side walks. -/
theorem canonical_side_sublists (k : ℕ) :
    (evenBlock k).Sublist
      (edgesFrom ((oddQ (exitWord k)).getD 1 0 +
        (F2Word.sum (evenBottom (evenRun k)) + F2Word.sum (evenRight (evenRun k))))
        ((evenBottom (evenRun k)).map Unit4.neg)) ∧
    (oddBlock k).Sublist
      (edgesFrom ((oddP (exitWord k)).getD 1 0) (oddBottom (oddRun k))) := by
  have hp : childCentre k - ((oddP (exitWord k)).getD 0 0 +
      F2Word.sum (oddBottom (oddRun k)) + F2Word.sum (oddRight (oddRun k))) =
      (oddP (exitWord k)).getD 1 0 := by
    have h := (reflected_placements k).2.2.1
    rw [← HorizontalPair.hP_odd] at h
    have hh := sub_eq_iff_eq_add.mp h
    rw [hh]
    abel
  have hq : childCentre k - (oddQ (exitWord k)).getD 2 0 =
      (oddQ (exitWord k)).getD 1 0 +
        (F2Word.sum (evenBottom (evenRun k)) + F2Word.sum (evenRight (evenRun k))) := by
    have h := (reflected_placements k).2.2.2
    rw [← HorizontalPair.hP_even] at h
    have hh := sub_eq_iff_eq_add.mp h
    rw [hh]
    abel
  constructor
  · rw [← hq, FourWalks.edgesFrom_neg_half]
    exact (ThreeTwoOddLeftOrderedJ2.ordered_physical_interface k).1.map _
  · rw [← hp]
    have h := (ThreeTwoOddLeftOrderedJ2.canonical_sublists k).2.map (halfE (childCentre k))
    rw [← FourWalks.edgesFrom_neg_half] at h
    simp only [List.map_map, Function.comp_def, Unit4.neg_neg'] at h
    change (oddBlock k).Sublist (edgesFrom
      (childCentre k - ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddBottom (oddRun k)) +
        F2Word.sum (oddRight (oddRun k)))) ((oddBottom (oddRun k)).map id)) at h
    rw [List.map_id] at h
    exact h

/-- The actual oriented paths and complete opposite-directed physical interfaces. -/
theorem directed_canonical_interface (k : ℕ) :
    (evenBlock k).Sublist
      (edgesFrom ((oddQ (exitWord k)).getD 1 0 +
        (F2Word.sum (evenBottom (evenRun k)) + F2Word.sum (evenRight (evenRun k))))
        ((evenBottom (evenRun k)).map Unit4.neg)) ∧
    (oddBlock k).Sublist (edgesFrom ((oddP (exitWord k)).getD 1 0) (oddBottom (oddRun k))) ∧
    (∀ e, e ∈ evenBlock k ↔ e ∈ (evenCells k).boundaryEdges ∧
      (e.2, e.1) ∈ (oddCells k).boundaryEdges) ∧
    (∀ e, e ∈ oddBlock k ↔ e ∈ (oddCells k).boundaryEdges ∧
      (e.2, e.1) ∈ (evenCells k).boundaryEdges) := by
  exact ⟨(canonical_side_sublists k).1, (canonical_side_sublists k).2, even_block_iff k, odd_block_iff k⟩

/-- Both actual registers, target offsets and exact directed lists at k=0. -/
theorem zero_case : oddRun 0 = [Digit.three] ∧ evenRun 0 = [] ∧
    (oddP (exitWord 0)).getD 1 0 = (-2, 4) ∧ (oddQ (exitWord 0)).getD 1 0 = (3, 1) ∧
    evenBlock 0 = [(((5,5),(4,5)) : GInt × GInt), ((4,5),(3,5)), ((3,5),(2,5))] ∧
    oddBlock 0 = [(((2,5),(3,5)) : GInt × GInt), ((3,5),(4,5)), ((4,5),(5,5))] := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simpa [den, halfDen] using (reflected_placements 0).1
  · simpa [den, halfDen] using (reflected_placements 0).2.1
  · rw [evenBlock, ThreeTwoOddLeftOrderedJ2.zero_case.2.2.2.1]
    norm_num [halfE, childCentre, den, halfDen]
  · rw [oddBlock, ThreeTwoOddLeftOrderedJ2.zero_case.2.2.2.2]
    norm_num [halfE, childCentre, den, halfDen]

end FLatticePaper.Tiles.ThreeTwoOddLeftReflectedJ1
