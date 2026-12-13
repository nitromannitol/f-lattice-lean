import FLatticePaper.Tiles.PseudoSquare

/-! # The boundary paths of the family of facing words `q^{m+1} p`

For `m ≥ 0`, the word `q^{m+1} p` has boundary path `gH (q^{m+1} p) = [1,1] ++ (replicate m [i,1]).flatten ++ [1]`, which is the path
`1 · (1 i)^m · 1 · 1` of the text (the family `2^k`). The proof unfolds `tileSeq` and `gPair` and uses induction on `m`. -/

namespace FLatticePaper.Tiles.FamilyWalks

open FLatticePaper.Tiles

theorem tileSeqAux_q_pow (prev : Option Letter) (m : ℕ) :
    tileSeqAux prev (List.replicate (m + 1) Letter.q ++ [Letter.p]) =
      (if prev = some Letter.q then ZTile.oneD else ZTile.one) :: (List.replicate m ZTile.oneD ++ [ZTile.zero]) := by
  induction m generalizing prev with
  | zero =>
    cases prev with
    | none => simp [tileSeqAux]
    | some l => cases l <;> simp [tileSeqAux]
  | succ m ih =>
    have e : List.replicate (m + 1 + 1) Letter.q ++ [Letter.p] = Letter.q :: (List.replicate (m + 1) Letter.q ++ [Letter.p]) := by
      simp [List.replicate_succ]
    rw [e]
    simp only [tileSeqAux]
    rw [ih (some Letter.q)]
    cases prev with
    | none => simp [List.replicate_succ]
    | some l => cases l <;> simp [List.replicate_succ]

theorem tileSeq_q_pow (m : ℕ) :
    tileSeq (List.replicate (m + 1) Letter.q ++ [Letter.p]) = ZTile.one :: (List.replicate m ZTile.oneD ++ [ZTile.zero]) := by
  unfold tileSeq
  rw [tileSeqAux_q_pow]
  simp

theorem pairs_oneD (m : ℕ) :
    ((ZTile.oneD :: (List.replicate m ZTile.oneD ++ [ZTile.zero])).zip (List.replicate m ZTile.oneD ++ [ZTile.zero])).flatMap
      (fun ab => gPair ab.1 ab.2) = (List.replicate (m + 1) [Unit4.i, Unit4.one]).flatten := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have e : List.replicate (m + 1) ZTile.oneD ++ [ZTile.zero] = ZTile.oneD :: (List.replicate m ZTile.oneD ++ [ZTile.zero]) := by
      simp [List.replicate_succ]
    rw [e, List.zip_cons_cons, List.flatMap_cons, ih]
    simp [gPair, List.replicate_succ, List.flatten_cons]

theorem pairs_one (m : ℕ) :
    ((ZTile.one :: (List.replicate m ZTile.oneD ++ [ZTile.zero])).zip (List.replicate m ZTile.oneD ++ [ZTile.zero])).flatMap
      (fun ab => gPair ab.1 ab.2) = [Unit4.one, Unit4.one] ++ (List.replicate m [Unit4.i, Unit4.one]).flatten := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have e : List.replicate (m + 1) ZTile.oneD ++ [ZTile.zero] = ZTile.oneD :: (List.replicate m ZTile.oneD ++ [ZTile.zero]) := by
      simp [List.replicate_succ]
    rw [e, List.zip_cons_cons, List.flatMap_cons, pairs_oneD m]
    simp [gPair, List.replicate_succ, List.flatten_cons]

/-- **The boundary path of `q^{m+1} p`** (the family `2^k` of the facing words). -/
theorem gH_q_pow_p (m : ℕ) :
    gH (List.replicate (m + 1) Letter.q ++ [Letter.p]) =
      [Unit4.one, Unit4.one] ++ (List.replicate m [Unit4.i, Unit4.one]).flatten ++ [Unit4.one] := by
  unfold gH
  rw [tileSeq_q_pow]
  simp only [List.tail_cons]
  rw [pairs_one]

theorem tileSeqAux_p_pow (prev : Option Letter) (k : ℕ) :
    tileSeqAux prev (List.replicate k Letter.p) = List.replicate k ZTile.zero := by
  induction k generalizing prev with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, tileSeqAux, ih]

theorem tileSeq_q_p_pow (k : ℕ) :
    tileSeq (Letter.q :: List.replicate k Letter.p) = ZTile.one :: List.replicate k ZTile.zero := by
  unfold tileSeq
  simp [tileSeqAux, tileSeqAux_p_pow]

theorem flatten_pair_ones (k : ℕ) :
    (List.replicate k [Unit4.one, Unit4.one]).flatten = List.replicate (2 * k) Unit4.one := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, show 2 * (k + 1) = 2 + 2 * k by ring, List.replicate_add]
    rfl

theorem pairs_zero (k : ℕ) :
    ((ZTile.zero :: List.replicate k ZTile.zero).zip (List.replicate k ZTile.zero)).flatMap (fun ab => gPair ab.1 ab.2) =
      (List.replicate k [Unit4.one, Unit4.one]).flatten := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.zip_cons_cons, List.flatMap_cons, ih]
    simp [gPair, List.replicate_succ, List.flatten_cons]

theorem pairs_one_zero (k : ℕ) :
    ((ZTile.one :: List.replicate k ZTile.zero).zip (List.replicate k ZTile.zero)).flatMap (fun ab => gPair ab.1 ab.2) =
      (List.replicate k [Unit4.one, Unit4.one]).flatten := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.zip_cons_cons, List.flatMap_cons, pairs_zero k]
    simp [gPair, List.replicate_succ, List.flatten_cons]

/-- **The boundary path of `q p^k`** (the family `3^k` of the facing words): the all-ones path of length `2k+1`. -/
theorem gH_q_p_pow (k : ℕ) :
    gH (Letter.q :: List.replicate k Letter.p) = List.replicate (2 * k + 1) Unit4.one := by
  unfold gH
  rw [tileSeq_q_p_pow]
  simp only [List.tail_cons]
  rw [pairs_one_zero, flatten_pair_ones, List.replicate_succ']

end FLatticePaper.Tiles.FamilyWalks
