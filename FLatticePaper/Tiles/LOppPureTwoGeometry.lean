import FLatticePaper.Tiles.LOppPureTwoBounds
import FLatticePaper.Tiles.CorrectedPureBridges

/-! # Geometry of the even tile after a pure-two prefix

The period vectors and the standard child decomposition in the frame of the
pure-two odd register. -/

namespace FLatticePaper.Tiles.LOppPureTwoGeometry

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily LCorrecProps SurgicalWeak

/-- A pure-two prefix followed by a run of threes. -/
def word (m k : ℕ) : Word := LBaseHeads.twos (m + 1) ++ List.replicate k Digit.three

/-- The first period of the odd register. -/
def A (m : ℕ) : Site := (2 * (m : ℤ) + 4, 2 * (m : ℤ) + 2)

/-- The second period of the odd register. -/
def B (m : ℕ) : Site := (-1, 2 * (m : ℤ) + 3)

/-- The first period of the even register after the run of threes. -/
def U (m k : ℕ) : Site := (1, 1) + (k : ℤ) • A m

/-- The second period of the even register after the run of threes. -/
def V (m k : ℕ) : Site := (0, 2) + (2 * (k : ℤ)) • B m

theorem word_succ (m k : ℕ) : word m (k + 1) = word m k ++ [Digit.three] := by
  simp [word, List.replicate_succ', List.append_assoc]

theorem word_strip (m k : ℕ) : stripTrailing Digit.three (word m k) = LBaseHeads.twos (m + 1) := by
  simpa [word, LBaseHeads.twos, List.replicate_succ', List.append_assoc] using
    JointRot.strip_of_defined Digit.three Digit.two (by decide) (LBaseHeads.twos m) k

theorem word_trailingCount (m k : ℕ) : trailingCount Digit.three (word m k) = k := by
  induction k with
  | zero => simp [word, LBaseHeads.twos, trailingCount]
  | succ k ih => rw [word_succ, JointRot.trailingCount_snoc, ih]; simp

theorem word_phase (m k : ℕ) : W1Odd (word m k) = false := by
  rw [show word m k = LBaseHeads.twos (m + 1) ++ List.replicate k Digit.three from rfl,
    JointRot.W1Odd_append_replicate _ _ _ (by decide), W1Odd, AltRotStep.phase_replicate_two]
  rfl

theorem registers_twos (m : ℕ) : regsAt (LBaseHeads.twos (m + 1)) = (some (LBaseHeads.twos m), none) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change regsAt (List.replicate (m + 1 + 1) Digit.two) = _
    rw [List.replicate_succ', WeakStepPaper.regsAt_snoc, ih]
    rfl

theorem word_register_odd (m k : ℕ) : (regsAt (word m k)).1 = some (LBaseHeads.twos m) := by
  induction k with
  | zero => simpa [word] using congrArg Prod.fst (registers_twos m)
  | succ k ih => rw [word_succ, WeakStepPaper.regsAt_snoc]; exact ih

theorem word_nonbase (m k : ℕ) : ¬ IsBase (word m (k + 1)) := by
  intro h
  rw [word_succ] at h
  rcases h with h | h | h
  · simp [word, LBaseHeads.twos] at h
  · have hm : Digit.two ∈ word m k ++ [Digit.three] := by simp [word, LBaseHeads.twos]
    exact (by decide : Digit.two ≠ Digit.three) (h _ hm)
  · exact (by decide : Digit.three ≠ Digit.two) (h _ (by simp))

/-- The periods at every prefix of the run of threes. -/
theorem word_periods (m k : ℕ) :
    vP1 (word m k) = A m ∧ vP2 (word m k) = B m ∧
      vQ1 (word m k) = U m k ∧ vQ2 (word m k) = V m k := by
  have hp1 : vP1 (LBaseHeads.twos (m + 1)) = A m := by
    apply Prod.ext <;> simp [A, vP1, BaseTileProps.parents_two, texV1Odd] <;> ring
  have hp2 : vP2 (LBaseHeads.twos (m + 1)) = B m := by
    apply Prod.ext <;> simp [B, vP2, BaseTileProps.parents_two, texV2]
    all_goals ring
  have hq1 : vQ1 (LBaseHeads.twos (m + 1)) = (1, 1) := by
    apply Prod.ext <;> simp [vQ1, BaseTileProps.parents_two, texV1Even]
  have hq2 : vQ2 (LBaseHeads.twos (m + 1)) = (0, 2) := by
    apply Prod.ext <;> simp [vQ2, BaseTileProps.parents_two, texV2]
  simpa only [word, hp1, hp2, hq1, hq2, U, V] using
    CorrectedHeadColumn.three_periods (LBaseHeads.twos (m + 1)) k

/-- The base even tile satisfies the three lower bounds used for every later
even tile in the run. -/
theorem even_base_bounds (m : ℕ) (z : Site) (hz : z ∈ evenTile (word m 0)) :
    0 ≤ z.2 ∧ 0 ≤ CorrectedCellsBands.cross z (B m) ∧
      -2 * (2 * (m : ℤ) + 2) ≤ CorrectedCellsBands.cross (A m) z := by
  have hbase : word m 0 = LBaseHeads.twos (m + 1) := by simp [word]
  rw [hbase, LBaseHeads.mem_bridge_pos (m + 1) (by omega)] at hz
  obtain ⟨a, b⟩ := z
  simp only [Nat.cast_add, Nat.cast_one] at hz
  have hm : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  have hb : 0 ≤ b := by omega
  have ha : -1 ≤ a := by omega
  have hneg : a = -1 → 2 * (m : ℤ) + 3 ≤ b := by omega
  have hdiff : -2 ≤ b - a ∨
      (a = 2 * (m : ℤ) + 5 ∧ b = 2 * (m : ℤ) + 2) := by omega
  have htrans : 0 ≤ CorrectedCellsBands.cross ((a, b) : Site) (B m) := by
    by_cases h : a = -1
    · have := hneg h
      simp only [CorrectedCellsBands.cross, B]
      nlinarith
    · have ha0 : 0 ≤ a := by omega
      have hmul : 0 ≤ (2 * (m : ℤ) + 3) * a := mul_nonneg (by omega) ha0
      simp only [CorrectedCellsBands.cross, B]
      nlinarith only [hmul, hb]
  have hlong : -2 * (2 * (m : ℤ) + 2) ≤ CorrectedCellsBands.cross (A m) ((a, b) : Site) := by
    rcases hdiff with h | ⟨h1, h2⟩
    · have hmul : 0 ≤ (2 * (m : ℤ) + 2) * (b - a + 2) :=
        mul_nonneg (by omega) (by omega)
      simp only [CorrectedCellsBands.cross, A]
      nlinarith only [hmul, hb]
    · simp only [CorrectedCellsBands.cross, A]
      nlinarith
  exact ⟨hb, htrans, hlong⟩

/-- The six placed copies in the standard even child. -/
theorem even_succ (m k : ℕ) :
    evenTile (word m (k + 1)) =
      evenTile (word m k) ∪ shift (evenTile (word m k)) (A m + (B m + B m)) ∪
        shift (oddTile (LBaseHeads.twos m)) (U m (k + 1)) ∪
        shift (oddTile (LBaseHeads.twos m)) (U m (k + 1) + B m) ∪
        shift (oddTile (LBaseHeads.twos m)) (V m (k + 1)) ∪
        shift (oddTile (LBaseHeads.twos m)) (V m (k + 1) + B m) := by
  have ho : (stateAt (word m (k + 1))).tOdd = oddTile (LBaseHeads.twos m) :=
    (WeakStepPaper.regsAt_tiles (word m (k + 1))).1 _ (word_register_odd m (k + 1))
  have he : (stateAt (word m (k + 1))).tEven = evenTile (word m k) := by
    rw [word_succ, tEven_snoc_three]
  obtain ⟨hp1, hp2, hq1, hq2⟩ := word_periods m (k + 1)
  rw [evenTile_eq_of_not_base (word_nonbase m k), ← W1Odd, word_phase, ho, he, evenChildB]
  change _ ∪ shift _ (vP1 (word m (k + 1)) + (vP2 (word m (k + 1)) + vP2 (word m (k + 1)))) ∪
      shift _ (vQ1 (word m (k + 1))) ∪ shift _ (vQ1 (word m (k + 1)) + vP2 (word m (k + 1))) ∪
      shift _ (vQ2 (word m (k + 1))) ∪ shift _ (vQ2 (word m (k + 1)) + vP2 (word m (k + 1))) = _
  rw [hp1, hp2, hq1, hq2]

/-- The lower height and determinant bounds for a tile in this frame. -/
def LowerBounds (m : ℕ) (z : Site) : Prop :=
  0 ≤ z.2 ∧ 0 ≤ CorrectedCellsBands.cross z (B m) ∧
    -2 * (2 * (m : ℤ) + 2) ≤ CorrectedCellsBands.cross (A m) z

/-- Translation vectors that preserve the lower bounds. -/
def NonnegativeOffset (m : ℕ) (z : Site) : Prop :=
  0 ≤ z.2 ∧ 0 ≤ CorrectedCellsBands.cross z (B m) ∧ 0 ≤ CorrectedCellsBands.cross (A m) z

theorem lower_add_offset (m : ℕ) (z t : Site)
    (hz : LowerBounds m z) (ht : NonnegativeOffset m t) : LowerBounds m (z + t) := by
  rcases hz with ⟨hz1, hz2, hz3⟩
  rcases ht with ⟨ht1, ht2, ht3⟩
  simp only [LowerBounds, CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add] at *
  constructor
  · omega
  constructor <;> nlinarith only [hz2, hz3, ht2, ht3]

theorem lower_of_shift (m : ℕ) (T : Tile) (t z : Site)
    (hT : ∀ x ∈ T, LowerBounds m x) (ht : NonnegativeOffset m t)
    (hz : z ∈ shift T t) : LowerBounds m z := by
  have h := lower_add_offset m (z - t) t (hT _ (mem_shift.mp hz)) ht
  simpa only [sub_add_cancel] using h

/-- All five nonzero offsets in the even-child decomposition preserve the
lower bounds. -/
theorem child_offsets_nonnegative (m k : ℕ) :
    NonnegativeOffset m (A m + (B m + B m)) ∧
      NonnegativeOffset m (U m k) ∧ NonnegativeOffset m (U m k + B m) ∧
      NonnegativeOffset m (V m k) ∧ NonnegativeOffset m (V m k + B m) := by
  have hU : U m k = ((1 + (k : ℤ) * (2 * (m : ℤ) + 4),
      1 + (k : ℤ) * (2 * (m : ℤ) + 2)) : Site) := by
    exact Prod.ext (by simp [U, A, Prod.smul_mk])
      (by simp [U, A, Prod.smul_mk])
  have hV : V m k = ((-2 * (k : ℤ),
      2 + 2 * (k : ℤ) * (2 * (m : ℤ) + 3)) : Site) := by
    apply Prod.ext <;> simp [V, B, Prod.smul_mk]
  unfold NonnegativeOffset
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  all_goals simp only [A, B, hU, hV, CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add]
  all_goals ring_nf
  all_goals positivity

/-- Every even tile after the pure-two prefix satisfies the same lower bounds. -/
theorem even_lower_bounds (m k : ℕ) (z : Site) (hz : z ∈ evenTile (word m k)) :
    LowerBounds m z := by
  have hodd : ∀ x ∈ oddTile (LBaseHeads.twos m), LowerBounds m x := by
    intro x hx
    have h1 := LOppPureTwoBounds.odd_height_cross_nonneg m x hx
    have h2 := LOppPureTwoBounds.odd_longitudinal_bounds m x hx
    exact ⟨h1.1, by simpa [B] using h1.2.2, by simpa [A] using h2.1⟩
  induction k generalizing z with
  | zero => exact even_base_bounds m z hz
  | succ k ih =>
    rw [even_succ] at hz
    simp only [Finset.mem_union] at hz
    obtain ⟨ht1, ht2, ht3, ht4, ht5⟩ := child_offsets_nonnegative m (k + 1)
    rcases hz with (((((h | h) | h) | h) | h) | h)
    · exact ih z h
    · exact lower_of_shift m _ _ z (fun x hx => ih x hx) ht1 h
    · exact lower_of_shift m _ _ z hodd ht2 h
    · exact lower_of_shift m _ _ z hodd ht3 h
    · exact lower_of_shift m _ _ z hodd ht4 h
    · exact lower_of_shift m _ _ z hodd ht5 h

/-- The opposite standard copy is displaced by the sum of the odd periods. -/
theorem opposite_offset (m k : ℕ) :
    CorrectedLQOppStd.oppStd (word m k ++ [Digit.three]) true = A m + B m := by
  rw [← word_succ m k]
  simp only [CorrectedLQOppStd.oppStd, if_true, p0Off, word_phase,
    SurgicalDict.offsetP0, Bool.false_eq_true, if_false, sub_zero]
  rw [(word_periods m (k + 1)).1, (word_periods m (k + 1)).2.1]

/-- The positive stems run backwards from `U` to `(1, 1)`. -/
theorem stem_offset (m k j : ℕ) (hj : j ≤ k) :
    FLatticePaper.Tiles.ConnectedAltL.eStemPos (word m k) true j = (1, 1) + ((k - j : ℕ) : ℤ) • A m := by
  unfold FLatticePaper.Tiles.ConnectedAltL.eStemPos
  simp only [word_phase, evenKCoeff, word_strip, evenLInitOff, if_true, q0Off,
    SurgicalDict.offsetQ0, Bool.false_eq_true, if_false]
  rw [(word_periods m k).2.2.1]
  apply Prod.ext <;>
    simp [U, A, Nat.cast_sub hj, vP1, vP2, vQ1, vQ2, altOff, SurgicalAlt.coeffOff,
      BaseTileProps.parents_two, texV1Even, texV1Odd, texV2] <;> ring

/-- The positive bridge is located at the origin. -/
theorem bridge_offset (m k : ℕ) : FLatticePaper.Tiles.TileHalfTurnL.eBridgePos (word m k) true = 0 := by
  unfold FLatticePaper.Tiles.TileHalfTurnL.eBridgePos
  simp only [word_phase, evenKCoeff, word_strip, word_trailingCount, evenLInitOff, if_true, q0Off,
    SurgicalDict.offsetQ0, Bool.false_eq_true, if_false]
  rw [(word_periods m k).2.2.1]
  apply Prod.ext <;>
    simp [U, A, vP1, vP2, vQ1, vQ2, altOff, SurgicalAlt.coeffOff,
      BaseTileProps.parents_two, texV1Even, texV1Odd, texV2] <;> ring

/-- The positive heads advance from `(0, 2)` in steps of the second odd period. -/
theorem head_offset (m k i : ℕ) :
    FLatticePaper.Tiles.ConnectedAltL.eHeadPos (word m k) true i = (0, 2) + (i : ℤ) • B m := by
  have hs : (LBaseHeads.twos (m + 1)).getLast? = some Digit.two := by
    simp [LBaseHeads.twos, List.replicate_succ']
  unfold FLatticePaper.Tiles.ConnectedAltL.eHeadPos
  simp only [word_phase, word_strip, word_trailingCount, hs, decide_true, evenKCoeff, evenLInitOff, if_true, q0Off,
    SurgicalDict.offsetQ0, Bool.false_eq_true, if_false]
  rw [(word_periods m k).2.2.1]
  apply Prod.ext <;>
    simp [U, A, B, vP1, vP2, vQ1, vQ2, altOff, SurgicalAlt.coeffOff,
      BaseTileProps.parents_two, texV1Even, texV1Odd, texV2] <;> ring

private abbrev O (w : Word) := domOdo (oddTile w)
private abbrev E (w : Word) := domOdo (evenTile w)
private abbrev AO (w : Word) := domOdo (altOddT w)
private abbrev AE (w : Word) := domOdo (altEvenT w)

private theorem one_grid : oneTile ⊆ CorrectedPureBridges.grid := by decide
private theorem enlarged_grid : shift enlOdo.dom (1, 1) ⊆ CorrectedPureBridges.grid := by decide

set_option maxHeartbeats 400000 in
private theorem mid_subset_grid (m k : ℕ) :
    pieceUnion (JointRot.eMid cellData O E (word m k) true) ⊆ CorrectedPureBridges.grid := by
  have hdouble : (!(LBaseHeads.twos (m + 1)).isEmpty &&
      (LBaseHeads.twos (m + 1)).all (fun d => decide (d = Digit.two))) = true := by
    simp [LBaseHeads.twos, List.replicate_succ]
  unfold JointRot.eMid
  simp only [word_strip, word_trailingCount, hdouble, word_phase, Bool.not_false,
    Bool.true_and, registers_twos, regOdo, cellData, domOdo]
  have hbridge : evenLInitOff (word m k) true +
      altOff (LBaseHeads.twos (m + 1)) ((k : ℤ) • (JointRot.eK (word m k) true).1 +
        (JointRot.eK (word m k) true).2.1) = FLatticePaper.Tiles.TileHalfTurnL.eBridgePos (word m k) true := by
    simp [FLatticePaper.Tiles.TileHalfTurnL.eBridgePos, JointRot.eK, word_strip, word_trailingCount]
  simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true, List.cons_append, List.nil_append,
    pieceUnion, List.foldr_cons, List.foldr_nil, Finset.union_empty]
  change shift oneTile _ ∪ shift enlOdo.dom (_ + (1, 1)) ⊆ _
  rw [hbridge, bridge_offset, zero_add]
  change shift oneTile 0 ∪ shift enlOdo.dom (1, 1) ⊆ _
  rw [AltRotStep.shift_zero]
  intro z hz
  exact (Finset.mem_union.mp hz).elim (fun h => one_grid h) (fun h => enlarged_grid h)

/-- The positive short correction consists of its stems, bridge, and heads in
explicit placements. -/
theorem correction_shape (m k : ℕ) (y : Site) (hy : y ∈ evenLCells (word m k) true false) :
    (∃ t : ℕ, t ≤ k ∧ y ∈ shift (oddTile (LBaseHeads.twos m)) ((1, 1) + (t : ℤ) • A m)) ∨
      y ∈ CorrectedPureBridges.grid ∨
      (∃ i : ℕ, i ≤ 2 * k ∧ y ∈ shift (altOddT (LBaseHeads.twos m)) ((0, 2) + (i : ℤ) • B m)) := by
  rw [evenLCells, JointRot.evenLPieces_split, JointGlue.mem_pieceUnion] at hy
  obtain ⟨p, hp, hpy⟩ := hy
  rcases List.mem_append.mp hp with hfoot | hhead
  · rcases List.mem_append.mp hfoot with hstem | hmid
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hstem
      have hjk : j ≤ k := by
        have := List.mem_range.mp hj
        rw [word_trailingCount] at this
        omega
      rw [JointRot.mem_placed] at hpy
      change y - FLatticePaper.Tiles.ConnectedAltL.eStemPos (word m k) true j ∈
        (regOdo cellData O E (regsAt (stripTrailing Digit.three (word m k))).1 true).dom at hpy
      rw [word_strip, registers_twos] at hpy
      change y - FLatticePaper.Tiles.ConnectedAltL.eStemPos (word m k) true j ∈ oddTile (LBaseHeads.twos m) at hpy
      rw [stem_offset m k j hjk] at hpy
      exact Or.inl ⟨k - j, by omega, mem_shift.mpr hpy⟩
    · exact Or.inr (Or.inl (mid_subset_grid m k (JointGlue.mem_pieceUnion.mpr ⟨p, hmid, hpy⟩)))
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hhead
    have hik : i ≤ 2 * k := by
      have := List.mem_range.mp hi
      simp only [word_trailingCount, Bool.false_eq_true, if_false] at this
      omega
    rw [JointRot.mem_placed] at hpy
    change y - FLatticePaper.Tiles.ConnectedAltL.eHeadPos (word m k) true i ∈
      (regOdo cellData AO AE (regsAt (stripTrailing Digit.three (word m k))).1 true).dom at hpy
    rw [word_strip, registers_twos] at hpy
    change y - FLatticePaper.Tiles.ConnectedAltL.eHeadPos (word m k) true i ∈ altOddT (LBaseHeads.twos m) at hpy
    rw [head_offset] at hpy
    exact Or.inr (Or.inr ⟨i, hik, mem_shift.mpr hpy⟩)

end FLatticePaper.Tiles.LOppPureTwoGeometry
