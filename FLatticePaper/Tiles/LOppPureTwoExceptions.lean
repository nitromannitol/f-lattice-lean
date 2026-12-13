import FLatticePaper.Tiles.LOppPureTwoGeometry

/-! # Exceptional points of the last positive head

The four additional exceptional points in the last short head are outside the
standard opposite overlap. The same head meets its predecessor at a site which
is outside both exceptional sets. -/

namespace FLatticePaper.Tiles.LOppPureTwoExceptions

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily LCorrecProps SurgicalWeak
open LOppPureTwoGeometry

/-- The enlarged exception in the last short positive head. -/
def lastHeadExceptions (m r : ℕ) : Set Site :=
  {y | y - ConnectedAltL.eHeadPos (word m r) true (2 * r) + ((0 : ℤ), (1 : ℤ)) ∈
    paperNearStairAltA (2 * (m : ℤ) + 3)}

/-- If the transverse probe points into the first quadrant, the lower band
allowance is nonnegative. -/
theorem band_transverse_nonneg (a b z : Site) (hb : b.1 ≤ 0)
    (hprobe : 3 * (-b.1) ≤ b.2) (hz : CorrectedCellsBands.Band a b 0 0 z) :
    0 ≤ CorrectedCellsBands.cross z b := by
  have hl := hz.2.2.1
  have hprobe' : -(3 * b.1) ≤ b.2 := by linarith only [hprobe]
  cases hp : CorrectedCellsBands.oddSite z <;>
    simp [CorrectedCellsBands.allowances, CorrectedCellsBands.probe,
      mulI, CorrectedCellsBands.cross, hp, hprobe'] at hl
  all_goals dsimp only [CorrectedCellsBands.cross]
  all_goals linarith only [hl, hb]

/-- The second period of the current even tile has a nonnegative transverse
probe throughout a run of threes. -/
theorem even_transverse_nonneg (m r : ℕ) (x : Site) (hx : x ∈ evenTile (word m r)) :
    0 ≤ CorrectedCellsBands.cross x (V m (r + 1)) := by
  have hv : texV2 (SiteInduction.curE (word m r)) = V m (r + 1) := by
    change texV2 ((parentsAt (word m r)).current .even) = _
    rw [← (HorizontalStep.par_three (word m r)).2]
    change vQ2 (word m r ++ [Digit.three]) = _
    rw [← word_succ, (word_periods m (r + 1)).2.2.2]
  have hband := (CorrectedCellsBands.even_band (word m r) x).mp hx
  rw [hv] at hband
  apply band_transverse_nonneg _ _ x ?_ ?_ hband
  · simp only [V, B, Prod.fst_add, Prod.smul_fst, Int.zsmul_eq_mul]
    have hr : (0 : ℤ) ≤ r := Int.natCast_nonneg r
    push_cast
    omega
  · have hm : (0 : ℤ) ≤ m := Int.natCast_nonneg m
    have hr : (0 : ℤ) ≤ r := Int.natCast_nonneg r
    have hmr : 0 ≤ (r : ℤ) * (m : ℤ) := mul_nonneg hr hm
    simp only [V, B, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Int.zsmul_eq_mul]
    push_cast
    nlinarith [hmr]

/-- Each point of the exceptional stair, placed in the last head and moved to
the opposite frame, has negative transverse determinant against the full even
period. -/
theorem exceptional_transverse_neg (d r : ℤ) (hd : 3 ≤ d) (hr : 1 ≤ r) (z : Site)
    (hz : z + ((0 : ℤ), (1 : ℤ)) ∈ paperNearStairAltA d) :
    let a : Site := (d + 1, d - 1)
    let b : Site := (-1, d)
    let x := z + ((0 : ℤ), (2 : ℤ)) + (2 * r) • b - (a + b)
    CorrectedCellsBands.cross x (((0 : ℤ), (2 : ℤ)) + (2 * (r + 1)) • b) < 0 := by
  let a : Site := (d + 1, d - 1)
  let b : Site := (-1, d)
  let x : Site := z + ((0 : ℤ), (2 : ℤ)) + (2 * r) • b - (a + b)
  change CorrectedCellsBands.cross x (((0 : ℤ), (2 : ℤ)) + (2 * (r + 1)) • b) < 0
  have hshape : (-1 ≤ z.1 ∧ z.1 ≤ 0 ∧ z.2 = 2 * d - 1) ∨
      (d ≤ z.1 ∧ z.1 ≤ d + 1 ∧ z.2 = d - 3) := by
    simp only [paperNearStairAltA, Set.mem_union, Set.mem_setOf_eq,
      Prod.fst_add, Prod.snd_add, add_zero] at hz
    rcases hz with h | h
    · left; omega
    · right; omega
  have hz1 : z.1 ≤ d + 1 := by rcases hshape with h | h <;> omega
  have hx1 : x.1 ≤ -1 := by
    dsimp only [x, a, b]
    simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, Int.zsmul_eq_mul]
    omega
  have hcross : CorrectedCellsBands.cross x b ≤ 0 := by
    rcases hshape with h | h
    · have hmul : 0 ≤ d * (-z.1) := mul_nonneg (by omega) (by omega)
      dsimp only [x, a, b, CorrectedCellsBands.cross]
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, Int.zsmul_eq_mul]
      nlinarith [hmul, sq_nonneg (d - 1)]
    · have hmul : 0 ≤ d * (d + 1 - z.1) := mul_nonneg (by omega) (by omega)
      dsimp only [x, a, b, CorrectedCellsBands.cross]
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, Int.zsmul_eq_mul]
      nlinarith [hmul]
  have hid : CorrectedCellsBands.cross x (((0 : ℤ), (2 : ℤ)) + (2 * (r + 1)) • b) =
      2 * x.1 + (2 * (r + 1)) * CorrectedCellsBands.cross x b := by
    simp only [b, CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Int.zsmul_eq_mul]
    ring
  have hprod : 0 ≤ (2 * (r + 1)) * (-CorrectedCellsBands.cross x b) := mul_nonneg (by omega) (by omega)
  nlinarith only [hid, hprod, hx1]

/-- None of the four added last-head exceptions belongs to the opposite overlap. -/
theorem lastHeadExceptions_disjoint (m k : ℕ) (y : Site)
    (hy : y ∈ lastHeadExceptions m (k + 1)) :
    y - CorrectedLQOppStd.oppStd (word m (k + 1) ++ [Digit.three]) true ∉
      evenTile (word m (k + 1)) := by
  let r := k + 1
  let h := ConnectedAltL.eHeadPos (word m r) true (2 * r)
  let z := y - h
  have hz : z + ((0 : ℤ), (1 : ℤ)) ∈ paperNearStairAltA (2 * (m : ℤ) + 3) := hy
  have heq : y = z + h := by dsimp [z]; abel
  have hlocal := exceptional_transverse_neg (2 * (m : ℤ) + 3) (r : ℤ)
    (by omega) (by dsimp [r]; exact_mod_cast (show 1 ≤ k + 1 by omega)) z hz
  dsimp only [h] at heq
  rw [head_offset] at heq
  simp only [opposite_offset]
  intro hmem
  have hnonneg := even_transverse_nonneg m r _ hmem
  have hid : y - (A m + B m) =
      z + ((0 : ℤ), (2 : ℤ)) + (2 * (r : ℤ)) • B m - (A m + B m) := by
    rw [heq]
    push_cast
    abel
  rw [hid] at hnonneg
  have hneg : CorrectedCellsBands.cross (z + ((0 : ℤ), (2 : ℤ)) + (2 * (r : ℤ)) • B m - (A m + B m))
      (V m (r + 1)) < 0 := by
    dsimp only at hlocal
    simp only [A, B, V, CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, Int.zsmul_eq_mul] at hlocal ⊢
    push_cast at hlocal ⊢
    nlinarith only [hlocal]
  exact (not_lt_of_ge hnonneg) hneg

private abbrev O (w : Word) := domOdo (oddTile w)
private abbrev E (w : Word) := domOdo (evenTile w)
private abbrev AO (w : Word) := domOdo (altOddT w)
private abbrev AE (w : Word) := domOdo (altEvenT w)

/-- A positive head, with its original exceptional set. -/
def positiveHead (m r i : ℕ) : Piece :=
  JointRot.eHead cellData O E AO AE (word m r) true i

private theorem mem_positiveHead (m r i : ℕ) (y : Site) :
    y ∈ (positiveHead m r i).placed ↔
      y - ConnectedAltL.eHeadPos (word m r) true i ∈ altOddT (LBaseHeads.twos m) := by
  rw [positiveHead, JointRot.mem_placed]
  change y - ConnectedAltL.eHeadPos (word m r) true i ∈
      (regOdo cellData AO AE (regsAt (stripTrailing Digit.three (word m r))).1 true).dom ↔ _
  rw [word_strip, registers_twos]
  rfl

private theorem zero_mem_head (m : ℕ) : (0 : Site) ∈ altOddT (LBaseHeads.twos m) := by
  rw [LBaseHeads.mem_head]
  simp only [AltRotBase.boxP, AltRotBase.nearP, Prod.fst_zero, Prod.snd_zero, zero_add]
  have hm : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  refine ⟨?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))⟩ <;> omega

private theorem period_mem_head (m : ℕ) : B m ∈ altOddT (LBaseHeads.twos m) := by
  rw [LBaseHeads.mem_head]
  let d : ℤ := 2 * (m : ℤ) + 3
  change AltRotBase.boxP d (-1) (d + 1) ∧ AltRotBase.nearP d (-1) (d + 1)
  have hd : 3 ≤ d := by dsimp [d]; omega
  refine ⟨?_, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, le_rfl, ?_⟩)))⟩
  · unfold AltRotBase.boxP
    omega
  · omega

private theorem local_zero_not_exception (m : ℕ) :
    ((0 : Site) + ((0 : ℤ), (1 : ℤ))) ∉ paperNearStairAltA (2 * (m : ℤ) + 3) := by
  simp only [paperNearStairAltA, Set.mem_union, Set.mem_setOf_eq,
    Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
  have hm : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  omega

/-- The last short positive head and its preceding head meet at local zero and
`B`, outside their original exceptions and the enlarged last-head exception. -/
theorem last_head_contact (m k : ℕ) :
    let r := k + 1
    let previous := positiveHead m r (2 * r - 1)
    let last := positiveHead m r (2 * r)
    ∃ y : Site, y ∈ previous.placed ∧ y ∉ previous.exc ∧
      y ∈ last.placed ∧ y ∉ last.exc ∧ y ∉ lastHeadExceptions m r ∧
      y - previous.off = B m ∧ y - last.off = 0 := by
  dsimp only
  let r := k + 1
  let i := 2 * r - 1
  let j := 2 * r
  have hij : i + 1 = j := by dsimp [i, j, r]; omega
  have hi : i ≠ 0 := by dsimp [i, r]; omega
  have hj : j ≠ 0 := by dsimp [j, r]; omega
  have hoff : ConnectedAltL.eHeadPos (word m r) true i + B m = ConnectedAltL.eHeadPos (word m r) true j := by
    simp only [head_offset, ← hij, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    abel
  let y := ConnectedAltL.eHeadPos (word m r) true j
  refine ⟨y, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_positiveHead]
    have hy : y - ConnectedAltL.eHeadPos (word m r) true i = B m := by dsimp [y]; rw [← hoff]; abel
    rw [hy]
    exact period_mem_head m
  · have he : (positiveHead m r i).exc = ∅ := by
      simp [positiveHead, JointRot.eHead, hi]
    rw [he]
    exact Set.notMem_empty _
  · rw [mem_positiveHead]
    have hy : y - ConnectedAltL.eHeadPos (word m r) true j = 0 := by dsimp [y]; abel
    rw [hy]
    exact zero_mem_head m
  · have he : (positiveHead m r j).exc = ∅ := by
      simp [positiveHead, JointRot.eHead, hj]
    rw [he]
    exact Set.notMem_empty _
  · intro h
    apply local_zero_not_exception m
    change y - ConnectedAltL.eHeadPos (word m r) true j + ((0 : ℤ), (1 : ℤ)) ∈
      paperNearStairAltA (2 * (m : ℤ) + 3) at h
    simpa only [y, sub_self, zero_add] using h
  · change y - ConnectedAltL.eHeadPos (word m r) true i = B m
    dsimp [y]
    rw [← hoff]
    abel
  · change y - ConnectedAltL.eHeadPos (word m r) true j = 0
    dsimp [y]
    abel

end FLatticePaper.Tiles.LOppPureTwoExceptions
