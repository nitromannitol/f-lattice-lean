import FLatticePaper.Tiles.CorrectedPureBridges
import FLatticePaper.Tiles.LBaseHeads
import FLatticePaper.Tiles.SiteHullOdd

/-! # The feet of the even correction at a two-prefix

The positive stems are the lower standard odd copies at the successive prefixes.
The positive bridge fits in the base even tile. The other sign follows by the
half-turn of those tiles and of the bridge square. -/

namespace FLatticePaper.Tiles.CorrectedLQShortFeet

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily LCorrecProps LCorrecRecursion SurgicalWeak
open CorrectedChildColumns CorrectedPureBridges TileHalfTurnStd TileHalfTurnL

private abbrev twos (m : ℕ) := List.replicate m Digit.two
private abbrev word (m k : ℕ) := twos (m + 1) ++ List.replicate k Digit.three
private abbrev O (w : Word) := domOdo (oddTile w)
private abbrev E (w : Word) := domOdo (evenTile w)

private theorem snoc (m k : ℕ) : word m (k + 1) = word m k ++ [Digit.three] := by
  simp [word, List.replicate_succ', List.append_assoc]

private theorem strip (m k : ℕ) : stripTrailing Digit.three (word m k) = twos (m+1) := by
  simpa [word, twos, List.replicate_succ', List.append_assoc] using
    JointRot.strip_of_defined Digit.three Digit.two (by decide) (twos m) k

private theorem trailingCount_word (m k : ℕ) : trailingCount Digit.three (word m k) = k := by
  induction k with
  | zero => simp [word, twos, trailingCount]
  | succ k ih => rw [snoc, JointRot.trailingCount_snoc, ih]; simp

private theorem phase_word (m k : ℕ) : W1Odd (word m k) = false := by
  rw [show word m k = twos (m+1) ++ List.replicate k Digit.three from rfl,
    JointRot.W1Odd_append_replicate _ _ _ (by decide), W1Odd, AltRotStep.phase_replicate_two]
  rfl

private theorem registers (m : ℕ) : regsAt (twos (m + 1)) = (some (twos m), none) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change regsAt (List.replicate (m+1+1) Digit.two) = _
    rw [List.replicate_succ', WeakStepPaper.regsAt_snoc, ih]
    rfl

private theorem nonbase (m k : ℕ) : ¬ IsBase (word m (k+1)) := by
  intro h
  rw [snoc] at h
  rcases h with h | h | h
  · simp [word, twos] at h
  · have hm : Digit.two ∈ word m k ++ [Digit.three] := by simp [word, twos]
    exact (by decide : Digit.two ≠ Digit.three) (h _ hm)
  · exact (by decide : Digit.three ≠ Digit.two) (h _ (by simp))

private def lowerStem (m t : ℕ) : Site :=
  (1,1) + (t : ℤ) • texV1Odd (parentsAt (twos (m+1))).odd

private theorem even_next (m k : ℕ) :
    evenTile (word m k) ∪ shift (oddTile (twos m)) (lowerStem m (k+1)) ⊆ evenTile (word m (k+1)) := by
  have hn := nonbase m k
  have hp := phase_word m (k+1)
  have hr := registers m
  have hreg (l : ℕ) : (regsAt (word m l)).1 = some (twos m) := by
    induction l with
    | zero => simpa [word] using congrArg Prod.fst hr
    | succ l ih =>
      rw [snoc, WeakStepPaper.regsAt_snoc]
      exact ih
  have ho : (stateAt (word m (k+1))).tOdd = oddTile (twos m) := by
    exact (WeakStepPaper.regsAt_tiles (word m (k+1))).1 _ (hreg _)
  have he : (stateAt (word m (k+1))).tEven = evenTile (word m k) := by
    rw [snoc, tEven_snoc_three]
  have hv : texV1Even (parentsAt (word m (k+1))).even = lowerStem m (k+1) := by
    change vQ1 (word m (k+1)) = _
    rw [(CorrectedHeadColumn.three_periods (twos (m+1)) (k+1)).2.2.1]
    simp [lowerStem, vP1, vQ1, BaseTileProps.parents_two, texV1Even]
  rw [evenTile_eq_of_not_base hn, ← W1Odd, hp, ho, he, evenChildB, hv]
  intro z hz
  rcases Finset.mem_union.mp hz with h | h
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ h))))
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ h)))

private theorem even_mono (m : ℕ) {t k : ℕ} (h : t ≤ k) :
    evenTile (word m t) ⊆ evenTile (word m k) := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact fun _ hx => even_next _ _ (Finset.mem_union_left _ (ih hx))

private theorem base_stem (m : ℕ) :
    shift (oddTile (twos m)) (lowerStem m 0) ⊆ evenTile (word m 0) := by
  intro z hz
  rw [lowerStem, Nat.cast_zero, zero_smul, add_zero, mem_shift, SiteBase.oddTile_rep_two, nstairN,
    mem_shift, mem_nstairF (by omega)] at hz
  have hbase : word m 0 = twos (m+1) := by simp [word]
  rw [hbase, LBaseHeads.mem_bridge_pos (m+1) (by omega)]
  obtain ⟨x,y⟩ := z
  simp only [Prod.fst_sub, Prod.snd_sub] at hz ⊢
  push_cast
  omega

private theorem base_grid (m : ℕ) : grid ⊆ evenTile (word m 0) := by
  intro z hz
  have hbase : word m 0 = twos (m+1) := by simp [word]
  rw [hbase, LBaseHeads.mem_bridge_pos (m+1) (by omega)]
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp
    (show z ∈ (Finset.Icc (0:ℤ) 2).product (Finset.Icc (0:ℤ) 2) from hz)
  obtain ⟨hx0,hx2⟩ := Finset.mem_Icc.mp hx
  obtain ⟨hy0,hy2⟩ := Finset.mem_Icc.mp hy
  push_cast
  omega

private theorem lower_subset (m k t : ℕ) (h : t ≤ k) :
    shift (oddTile (twos m)) (lowerStem m t) ⊆ evenTile (word m k) := by
  apply Finset.Subset.trans _ (even_mono m h)
  cases t with
  | zero => exact base_stem m
  | succ t => exact fun _ hz => even_next m t (Finset.mem_union_right _ hz)

private theorem stem_pos (m k j : ℕ) (hj : j ≤ k) :
    FLatticePaper.Tiles.ConnectedAltL.eStemPos (word m k) true j = lowerStem m (k - j) := by
  unfold FLatticePaper.Tiles.ConnectedAltL.eStemPos
  simp only [phase_word, evenKCoeff, strip, evenLInitOff, if_true, q0Off,
    SurgicalDict.offsetQ0, Bool.false_eq_true, if_false]
  have h := (CorrectedHeadColumn.three_periods (twos (m+1)) k).2.2.1
  change vQ1 (word m k) + _ = _
  rw [h]
  apply Prod.ext <;>
    simp [lowerStem, Nat.cast_sub hj, vP1, vP2, vQ1, vQ2, altOff, SurgicalAlt.coeffOff,
      BaseTileProps.parents_two, texV1Even, texV1Odd, texV2] <;> ring

private theorem bridge_pos (m k : ℕ) :
    eBridgePos (word m k) true = 0 := by
  unfold eBridgePos
  simp only [phase_word, evenKCoeff, strip, trailingCount_word, evenLInitOff, if_true, q0Off,
    SurgicalDict.offsetQ0, Bool.false_eq_true, if_false]
  have h := (CorrectedHeadColumn.three_periods (twos (m+1)) k).2.2.1
  change vQ1 (word m k) + _ = _
  rw [h]
  apply Prod.ext <;>
    simp [vP1, vP2, vQ1, vQ2, altOff, SurgicalAlt.coeffOff, BaseTileProps.parents_two,
      texV1Even, texV1Odd, texV2]

private theorem even_reflect (w : Word) {z : Site} (hz : z ∈ evenTile w) :
    cEven ((parentsAt w).current .even) - z ∈ evenTile w := by
  have h : SiteStrings.halfTurn (evenTile w) z = cEven ((parentsAt w).current .even) - z := by
    ext
    · simp [SiteStrings.halfTurn, SiteHullEven.centre_even, texV1Even, texV2]
    · simp [SiteStrings.halfTurn, SiteHullEven.centre_even, texV1Even, texV2]; ring
  rw [← h]
  exact MarksIn.halfTurn_evenTile w z hz

private theorem odd_reflect (m : ℕ) {z : Site} (hz : z ∈ oddTile (twos m)) :
    cOdd (parentsAt (twos (m+1))).odd - z ∈ oddTile (twos m) := by
  have h : SiteStrings.halfTurn (oddTile (twos m)) z = cOdd (parentsAt (twos (m+1))).odd - z := by
    apply Prod.ext <;>
      simp [SiteStrings.halfTurn, SiteHullOdd.centre_odd, SiteInduction.curO, BaseTileProps.parents_two,
        Parents.current, Parents.combine, texV1Odd, texV2] <;> ring
  rw [← h]
  exact MarksIn.halfTurn_oddTile (twos m) z hz

private theorem stem_subset (m k : ℕ) (plus : Bool) (j : ℕ) (hj : j ≤ k) :
    (JointRot.eStem cellData O E (word m k) plus j).placed ⊆ evenTile (word m k) := by
  have hf : ∀ b, (JointRot.eStem cellData O E (word m k) b j).placed =
      shift (oddTile (twos m)) (FLatticePaper.Tiles.ConnectedAltL.eStemPos (word m k) b j) := by
    intro b
    change shift (regOdo cellData O E (regsAt (stripTrailing Digit.three (word m k))).1 true).dom _ = _
    rw [strip, registers]
    rfl
  have hp : shift (oddTile (twos m)) (FLatticePaper.Tiles.ConnectedAltL.eStemPos (word m k) true j) ⊆ evenTile (word m k) := by
    rw [stem_pos m k j hj]
    exact lower_subset m k (k-j) (by omega)
  rw [hf]
  cases plus
  · intro y hy
    let C := cEven ((parentsAt (word m k)).current .even)
    let D := cOdd (parentsAt (twos (m+1))).odd
    have hOff := eStem_rel (word m k) j
    rw [strip] at hOff
    have hz := odd_reflect m (mem_shift.mp hy)
    have hloc : C-y-FLatticePaper.Tiles.ConnectedAltL.eStemPos (word m k) true j = D-(y-FLatticePaper.Tiles.ConnectedAltL.eStemPos (word m k) false j) := by
      rw [hOff]
      dsimp [C, D]
      abel
    have hw := hp (mem_shift.mpr (hloc.symm ▸ hz))
    have he : C - (C - y) = y := by abel
    exact he ▸ even_reflect _ hw
  · exact hp

private theorem one_grid : oneTile ⊆ grid := by decide
private theorem enlarged_grid : shift enlOdo.dom (1,1) ⊆ grid := by decide

private theorem grid_reflect {z : Site} (hz : z ∈ grid) : (2,2) - z ∈ grid := by
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp
    (show z ∈ (Finset.Icc (0:ℤ) 2).product (Finset.Icc (0:ℤ) 2) from hz)
  obtain ⟨hx0,hx2⟩ := Finset.mem_Icc.mp hx
  obtain ⟨hy0,hy2⟩ := Finset.mem_Icc.mp hy
  change (2,2) - z ∈ (Finset.Icc (0:ℤ) 2).product (Finset.Icc (0:ℤ) 2)
  exact Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨by change 0 ≤ 2-z.1; omega, by change 2-z.1 ≤ 2; omega⟩,
      Finset.mem_Icc.mpr ⟨by change 0 ≤ 2-z.2; omega, by change 2-z.2 ≤ 2; omega⟩⟩

private theorem mid_subset (m k : ℕ) (plus : Bool) :
    pieceUnion (JointRot.eMid cellData O E (word m k) plus) ⊆ evenTile (word m k) := by
  have hg : grid ⊆ evenTile (word m k) := (base_grid m).trans (even_mono m (Nat.zero_le k))
  have hDC : (!(twos (m+1)).isEmpty && (twos (m+1)).all (fun d => decide (d = Digit.two))) = true := by
    simp [List.replicate_succ]
  unfold JointRot.eMid
  simp only [strip, trailingCount_word, hDC, phase_word, Bool.not_false, Bool.true_and, registers, regOdo, cellData, domOdo]
  change pieceUnion ((if !plus then [] else [_]) ++ [_]) ⊆ _
  have hB : ∀ b, evenLInitOff (word m k) b +
      altOff (twos (m+1)) ((k : ℤ) • (JointRot.eK (word m k) b).1 + (JointRot.eK (word m k) b).2.1) =
      eBridgePos (word m k) b := by intro b; simp [eBridgePos, JointRot.eK, strip, trailingCount_word]
  cases plus
  · simp only [Bool.not_false, if_true, List.nil_append, pieceUnion, List.foldr_cons, List.foldr_nil, Finset.union_empty]
    change shift enlOdo.dom (_ + (1,1)) ⊆ _
    rw [hB]
    intro y hy
    let C := cEven ((parentsAt (word m k)).current .even)
    have hs : eBridgePos (word m k) false = C - (2,2) := by
      rw [eBridge_rel, strip, bridge_pos, sub_zero]
      apply Prod.ext <;> simp [C, BaseTileProps.parents_two, texV1Even, texV2] <;> ring
    have hz : y - eBridgePos (word m k) false ∈ grid := by
      apply enlarged_grid
      rw [mem_shift, sub_sub]
      exact mem_shift.mp hy
    have hw := grid_reflect hz
    have he : (2,2) - (y - eBridgePos (word m k) false) = C - y := by rw [hs]; abel
    have hf : C - (C - y) = y := by abel
    exact hf ▸ even_reflect _ (hg (he ▸ hw))
  · simp only [Bool.not_true, Bool.false_eq_true, if_false, List.cons_append, List.nil_append, pieceUnion,
      List.foldr_cons, List.foldr_nil, Finset.union_empty]
    change shift oneTile _ ∪ shift enlOdo.dom (_+(1,1)) ⊆ _
    rw [hB, bridge_pos, zero_add]
    change shift oneTile 0 ∪ shift enlOdo.dom (1,1) ⊆ _
    rw [AltRotStep.shift_zero]
    intro y hy
    exact hg ((Finset.mem_union.mp hy).elim (fun h => one_grid h) (fun h => enlarged_grid h))

/-- The stems and bridges of the even correction of a two-prefix word lie in its standard even tile. -/
theorem evenFoot_subset (m k : ℕ) (plus : Bool) :
    evenFoot (word m k) plus ⊆ evenTile (word m k) := by
  intro y hy
  obtain ⟨p, hp, hpy⟩ := JointGlue.mem_pieceUnion.mp hy
  rcases List.mem_append.mp hp with hs | hm
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
    have h := List.mem_range.mp hj
    rw [trailingCount_word] at h
    exact stem_subset m k plus j (by omega) hpy
  · exact mid_subset m k plus (JointGlue.mem_pieceUnion.mpr ⟨p, hm, hpy⟩)

end FLatticePaper.Tiles.CorrectedLQShortFeet
