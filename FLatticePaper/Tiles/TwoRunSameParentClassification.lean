import FLatticePaper.Tiles.ThreeRunSameParentClassification
import FLatticePaper.Tiles.TwoOneOrderedPhysicalJ1
import FLatticePaper.Tiles.TwoThreeOrderedPhysicalJ1

/-! Same-parent contact classification at both swapped two-run exits. -/

namespace FLatticePaper.Tiles.TwoRunSameParentClassification

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction
open Standard StandardClause SurgicalWeak ChildGlue BoundaryTransport
open ThreeOneHorizontal ThreeRunSameParentClassification

private def PeriodPair (i j : Fin 4) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3)

private theorem rotate_contact {T U : Tile} {source target : List Site} {i j a b : Fin 4}
    (v : Site)
    (hi : shift (rot (shift T (source.getD i 0))) v = shift U (target.getD a 0))
    (hj : shift (rot (shift T (source.getD j 0))) v = shift U (target.getD b 0))
    (hperiod : PeriodPair i j → PeriodPair a b ∨ PeriodPair b a)
    (h : ContactCase T source i j) :
    ContactCase U target a b ∨ ContactCase U target b a := by
  have cellTurn {X Y : Tile} (hXY : shift (rot X) v = Y) :
      shift (rotCells (cellTileOf X)) v = cellTileOf Y := by
    rw [← hXY, SeamSymm.cellTileOf_shift, SeamSymm.cellTileOf_rot]
    rfl
  have ci := cellTurn hi
  have cj := cellTurn hj
  rw [SeamSymm.cellTileOf_shift, SeamSymm.cellTileOf_shift] at ci cj
  change shift (rotCells (shift (cellTileOf T) (source.getD i 0))) v =
    shift (cellTileOf U) (target.getD a 0) at ci
  change shift (rotCells (shift (cellTileOf T) (source.getD j 0))) v =
    shift (cellTileOf U) (target.getD b 0) at cj
  rcases h with ⟨hp, hdis⟩ | hdis | ⟨p, hpi, hpj⟩
  · have hd : Disjoint (shift (cellTileOf U) (target.getD a 0))
        (shift (cellTileOf U) (target.getD b 0)) := by
      rw [← ci, ← cj]
      exact Finset.disjoint_left.mpr fun _ ha hb =>
        Finset.disjoint_left.mp hdis (by rwa [mem_shift, mem_rotCells] at ha)
          (by rwa [mem_shift, mem_rotCells] at hb)
    rcases hperiod hp with hab | hba
    · exact Or.inl (Or.inl ⟨hab, hd⟩)
    · exact Or.inr (Or.inl ⟨hba, hd.symm⟩)
  · have hd : Disjoint (shift U (target.getD a 0)) (shift U (target.getD b 0)) := by
      rw [← hi, ← hj]
      exact Finset.disjoint_left.mpr fun _ ha hb =>
        Finset.disjoint_left.mp hdis (by rwa [mem_shift, mem_rot] at ha)
          (by rwa [mem_shift, mem_rot] at hb)
    exact Or.inl (Or.inr (Or.inl hd))
  · have ha : rotC p + v ∈ shift (cellTileOf U) (target.getD a 0) := by
      rw [← ci, mem_shift, add_sub_cancel_right, mem_rotCells, rotCInv_rotC]
      exact hpi
    have hb : rotC p + v ∈ shift (cellTileOf U) (target.getD b 0) := by
      rw [← cj, mem_shift, add_sub_cancel_right, mem_rotCells, rotCInv_rotC]
      exact hpj
    exact Or.inl (Or.inr (Or.inr ⟨_, ha, hb⟩))

private theorem order_contact {T : Tile} {offsets : List Site} {i j : Fin 4}
    (hij : i < j) (h : ContactCase T offsets i j ∨ ContactCase T offsets j i) :
    ContactCase T offsets i j := by
  rcases h with h | h
  · exact h
  · rcases h with ⟨hp, _⟩ | hdis | ⟨p, ha, hb⟩
    · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [Fin.lt_def] at hij
    · exact Or.inr (Or.inl hdis.symm)
    · exact Or.inr (Or.inr ⟨p, hb, ha⟩)

private def turnIndex (i : Fin 4) : Fin 4 := RotationOffsets.oddQToEvenP true i

private theorem turnIndex_involutive (i : Fin 4) : turnIndex (turnIndex i) = i := by
  fin_cases i <;> decide

private theorem turnIndex_period {i j : Fin 4} (h : PeriodPair i j) :
    PeriodPair (turnIndex i) (turnIndex j) ∨ PeriodPair (turnIndex j) (turnIndex i) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
  · exact Or.inl (Or.inl ⟨rfl, rfl⟩)

private theorem turned_copy (k : ℕ) (i : Fin 4) :
    shift (rot (shift (evenTile (run k)) ((oddQ (exitWord k)).getD i 0)))
        (-tF ((parentsAt (exitWord k)).current .odd)) =
      shift (oddTile (swapW (run k))) ((evenP (TwoOneOrderedPhysicalJ1.twoExit k)).getD (turnIndex i) 0) := by
  have hs : phase (exitWord k) = 1 := by simp [exitWord, run, phase, List.count_replicate]
  have hparent : (parentsAt (exitWord k)).even = fracEven (run k) :=
    (WeakStepAssembly.regsAt_parents (exitWord k)).2 (run k) (by rw [registers_exit])
  have ha := RotationOffsets.oddQ_to_evenP (exitWord k) i
  rw [TwoOneOrderedPhysicalJ1.swapped_exit, hs, hparent] at ha
  change (evenP (TwoOneOrderedPhysicalJ1.twoExit k)).getD (turnIndex i) 0 = _ at ha
  rw [rot_shift, (rot_standard_tiles (run k)).2, shift_shift, shift_shift, ha]
  congr 1
  rw [show (parentsAt (run k)).current .even = fracEven (run k) from rfl]
  abel

private theorem all_rotated_contacts {T U : Tile} {source target : List Site}
    (permutation : Fin 4 → Fin 4)
    (hinvolution : Function.Involutive permutation)
    (hperiod : ∀ {i j}, PeriodPair i j →
      PeriodPair (permutation i) (permutation j) ∨ PeriodPair (permutation j) (permutation i))
    (v : Site)
    (hcopy : ∀ i : Fin 4, shift (rot (shift T (source.getD i 0))) v =
      shift U (target.getD (permutation i) 0))
    (hsource : ∀ i j : Fin 4, i < j → ContactCase T source i j)
    (i j : Fin 4) (hij : i < j) : ContactCase U target i j := by
  let a := permutation i
  let b := permutation j
  have ha : permutation a = i := hinvolution i
  have hb : permutation b = j := hinvolution j
  rcases lt_trichotomy a b with hab | hab | hab
  · have h := rotate_contact v (hcopy a) (hcopy b) hperiod (hsource a b hab)
    rw [ha, hb] at h
    exact order_contact hij h
  · exact ((ne_of_lt hij) (ha.symm.trans ((congrArg permutation hab).trans hb))).elim
  · have h := rotate_contact v (hcopy b) (hcopy a) hperiod (hsource b a hab)
    rw [ha, hb] at h
    exact order_contact hij (h.elim Or.inr Or.inl)

private theorem turn_site_copy (T U : Tile) (f child : Fraction) (a b : Site)
    (hrot : rot T = shift U (tF f)) (hoff : b = mulI a + tF f - tF child) :
    shift (rot (shift T a)) (-tF child) = shift U b := by
  rw [rot_shift, hrot, shift_shift, shift_shift, hoff]
  congr 1
  abel

private theorem first_even_to_odd_copy (k : ℕ) (i : Fin 4) :
    shift (rot (shift (oddTile (run k)) ((evenP (exitWord k)).getD i 0)))
        (-tF ((parentsAt (exitWord k)).current .even)) =
      shift (evenTile (swapW (run k)))
        ((oddQ (TwoOneOrderedPhysicalJ1.twoExit k)).getD (RotationOffsets.evenPToOddQ true i) 0) := by
  have hs : phase (exitWord k) = 1 := by simp [exitWord, run, phase, List.count_replicate]
  have hp : (parentsAt (exitWord k)).odd = fracOdd (run k) :=
    (WeakStepAssembly.regsAt_parents (exitWord k)).1 (run k) (by rw [registers_exit])
  have ha := RotationOffsets.evenP_to_oddQ (exitWord k) i
  rw [TwoOneOrderedPhysicalJ1.swapped_exit, hs, hp] at ha
  exact turn_site_copy _ _ _ _ _ _ (rot_standard_tiles (run k)).1 ha

private theorem second_even_to_odd_copy (k : ℕ) (i : Fin 4) :
    shift (rot (shift (oddTile (ThreeTwoEven.oddRun k)) ((evenP (ThreeTwoEven.exitWord k)).getD i 0)))
        (-tF ((parentsAt (ThreeTwoEven.exitWord k)).current .even)) =
      shift (evenTile (swapW (ThreeTwoEven.oddRun k)))
        ((oddQ (TwoThreeOrderedPhysicalJ1.twoExit k)).getD (RotationOffsets.evenPToOddQ false i) 0) := by
  have hp : (parentsAt (ThreeTwoEven.exitWord k)).odd = fracOdd (ThreeTwoEven.oddRun k) :=
    (WeakStepAssembly.regsAt_parents (ThreeTwoEven.exitWord k)).1 _ (by rw [ThreeTwoEven.registers_exit])
  have ha := RotationOffsets.evenP_to_oddQ (ThreeTwoEven.exitWord k) i
  rw [TwoThreeOrderedPhysicalJ1.swapped_exit, ThreeTwoEven.phase_exit, hp] at ha
  exact turn_site_copy _ _ _ _ _ _ (rot_standard_tiles (ThreeTwoEven.oddRun k)).1 ha

private theorem second_odd_to_even_copy (k : ℕ) (i : Fin 4) :
    shift (rot (shift (evenTile (ThreeTwoEven.evenRun k)) ((oddQ (ThreeTwoEven.exitWord k)).getD i 0)))
        (-tF ((parentsAt (ThreeTwoEven.exitWord k)).current .odd)) =
      shift (oddTile (swapW (ThreeTwoEven.evenRun k)))
        ((evenP (TwoThreeOrderedPhysicalJ1.twoExit k)).getD i 0) := by
  have hq : (parentsAt (ThreeTwoEven.exitWord k)).even = fracEven (ThreeTwoEven.evenRun k) :=
    (WeakStepAssembly.regsAt_parents (ThreeTwoEven.exitWord k)).2 _ (by rw [ThreeTwoEven.registers_exit])
  have ha := RotationOffsets.oddQ_to_evenP (ThreeTwoEven.exitWord k) i
  rw [TwoThreeOrderedPhysicalJ1.swapped_exit, ThreeTwoEven.phase_exit, hq] at ha
  have hi : RotationOffsets.oddQToEvenP (0 == 1) i = i := by fin_cases i <;> decide
  rw [hi] at ha
  exact turn_site_copy _ _ _ _ _ _ (rot_standard_tiles (ThreeTwoEven.evenRun k)).2 ha

/-- The six unordered pairs of the repeated odd parent in the first swapped even child. -/
theorem even_first (k : ℕ) (i j : Fin 4) (hij : i < j) :
    ContactCase (oddTile (swapW (run k))) (evenP (TwoOneOrderedPhysicalJ1.twoExit k)) i j :=
  all_rotated_contacts turnIndex turnIndex_involutive turnIndex_period _
    (turned_copy k) (ThreeRunSameParentClassification.odd_first k) i j hij

/-- The six repeated even-parent pairs in the first swapped odd child. -/
theorem odd_first (k : ℕ) (i j : Fin 4) (hij : i < j) :
    ContactCase (evenTile (swapW (run k))) (oddQ (TwoOneOrderedPhysicalJ1.twoExit k)) i j := by
  refine all_rotated_contacts (RotationOffsets.evenPToOddQ true) ?_ ?_ _
    (first_even_to_odd_copy k) (ThreeRunSameParentClassification.even_first k) i j hij
  · intro x
    fin_cases x <;> decide
  · intro a b h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

/-- The six repeated even-parent pairs in the second swapped odd child. -/
theorem odd_second (k : ℕ) (i j : Fin 4) (hij : i < j) :
    ContactCase (evenTile (swapW (ThreeTwoEven.oddRun k))) (oddQ (TwoThreeOrderedPhysicalJ1.twoExit k)) i j := by
  refine all_rotated_contacts (RotationOffsets.evenPToOddQ false) ?_ ?_ _
    (second_even_to_odd_copy k) (ThreeRunSameParentClassification.even_second k) i j hij
  · intro x
    fin_cases x <;> decide
  · intro a b h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)

/-- The six repeated odd-parent pairs in the second swapped even child. -/
theorem even_second (k : ℕ) (i j : Fin 4) (hij : i < j) :
    ContactCase (oddTile (swapW (ThreeTwoEven.evenRun k))) (evenP (TwoThreeOrderedPhysicalJ1.twoExit k)) i j :=
  all_rotated_contacts id (fun _ => rfl) (fun h => Or.inl h) _
    (second_odd_to_even_copy k) (ThreeRunSameParentClassification.odd_second k) i j hij

end FLatticePaper.Tiles.TwoRunSameParentClassification
