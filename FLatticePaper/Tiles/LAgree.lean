import FLatticePaper.Tiles.LTransport
import FLatticePaper.Tiles.TileHalfTurnL

/-! # The constants of a chain–triangle decomposition

A decomposition `stems ++ [B] ++ heads`, with the stems `j = 0, …, k` copies of one odometer `R_S` stepping by `(v_S, b_S)` and the
heads copies of `R_H` stepping by `(v_H, b_H)`, whose pieces overlap only along the edges of the stem chain, the head chain and
the triangle (last stem, `B`, first head), agrees with the constants `κ` (`chain_tri_agree`): the triangle constants given, the
stems below by the chain constants of `R_S` and the heads above by those of `R_H`. This is the shape of the L-corrected
decompositions at a prefix that is not a base word. -/

namespace FLatticePaper.Tiles.LAgree

open FLatticePaper.Tiles FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.JointGlue (pieceVal PiecesAgree)

/-- The edges of the overlap graph of a chain–triangle decomposition with stems `0, …, k`. -/
def LEdge (k i j : ℕ) : Prop :=
  (j = i + 1 ∧ j ≤ k) ∨ (k + 2 ≤ i ∧ j = i + 1) ∨ (i = k ∧ j = k + 1) ∨ (i = k ∧ j = k + 2) ∨ (i = k + 1 ∧ j = k + 2)

/-- The decomposition. -/
def chainTri (RS RH : PartialOdometer) (B : Piece) (k nh : ℕ) (offS affS offH affH : ℕ → Site) : List Piece :=
  (List.range (k + 1)).map (fun j => stdPiece RS (offS j) (affS j)) ++ [B] ++
    (List.range nh).map (fun i => stdPiece RH (offH i) (affH i))

theorem get_stem (RS RH : PartialOdometer) (B : Piece) (k nh : ℕ) (offS affS offH affH : ℕ → Site) (j : ℕ) (hj : j ≤ k) :
    (chainTri RS RH B k nh offS affS offH affH)[j]? = some (stdPiece RS (offS j) (affS j)) := by
  unfold chainTri
  rw [TileHalfTurnL.get_left _ _ _ _ (by simp; omega), List.getElem?_map, List.getElem?_range (by omega)]; rfl

theorem get_bridge (RS RH : PartialOdometer) (B : Piece) (k nh : ℕ) (offS affS offH affH : ℕ → Site) :
    (chainTri RS RH B k nh offS affS offH affH)[k + 1]? = some B := by
  unfold chainTri
  exact TileHalfTurnL.get_mid _ _ _ (by simp)

theorem get_head (RS RH : PartialOdometer) (B : Piece) (k nh : ℕ) (offS affS offH affH : ℕ → Site) (i : ℕ) :
    (chainTri RS RH B k nh offS affS offH affH)[k + 2 + i]? =
      if i < nh then some (stdPiece RH (offH i) (affH i)) else none := by
  unfold chainTri
  rw [show k + 2 + i = k + 1 + 1 + i by omega, TileHalfTurnL.get_right _ _ _ (by simp), List.getElem?_map]
  split_ifs with h
  · rw [List.getElem?_range h]; rfl
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl

/-- The constants: the triangle constants, then down the stems and up the heads. -/
def kap (k : ℕ) (κS κB κH : ℤ) (δS δH : ℕ → ℤ) (i : ℕ) : ℤ :=
  if i ≤ k then κS + ∑ m ∈ Finset.Ico i k, δS m
  else if i = k + 1 then κB else κH + ∑ m ∈ Finset.range (i - (k + 2)), δH m

theorem kap_stem (k : ℕ) (κS κB κH : ℤ) (δS δH : ℕ → ℤ) (j : ℕ) (hj : j + 1 ≤ k) :
    kap k κS κB κH δS δH j = kap k κS κB κH δS δH (j + 1) + δS j := by
  simp only [kap, if_pos (by omega : j ≤ k), if_pos hj]
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  ring

theorem kap_head (k : ℕ) (κS κB κH : ℤ) (δS δH : ℕ → ℤ) (i : ℕ) :
    kap k κS κB κH δS δH (k + 2 + (i + 1)) = kap k κS κB κH δS δH (k + 2 + i) + δH i := by
  simp only [kap, if_neg (by omega : ¬ k + 2 + (i + 1) ≤ k), if_neg (by omega : ¬ k + 2 + (i + 1) = k + 1),
    if_neg (by omega : ¬ k + 2 + i ≤ k), if_neg (by omega : ¬ k + 2 + i = k + 1),
    show k + 2 + (i + 1) - (k + 2) = i + 1 by omega, show k + 2 + i - (k + 2) = i by omega, Finset.sum_range_succ]
  ring

/-- **Agreement of a chain–triangle decomposition.** -/
theorem chain_tri_agree (RS RH : PartialOdometer) (B : Piece) (k nh : ℕ) (hnh : 0 < nh)
    (offS affS offH affH : ℕ → Site) (vS bS vH bH : Site)
    (hsS : ∀ j, offS (j + 1) = offS j + vS ∧ affS (j + 1) = affS j + bS)
    (hsH : ∀ i, offH (i + 1) = offH i + vH ∧ affH (i + 1) = affH i + bH)
    (cS cH : ℤ) (hcS : ∀ x, x ∈ RS.dom → x + vS ∈ RS.dom → RS.val (x + vS) - RS.val x - dotS bS x = cS)
    (hcH : ∀ x, x ∈ RH.dom → x + vH ∈ RH.dom → RH.val (x + vH) - RH.val x - dotS bH x = cH)
    (κS κB κH : ℤ)
    (tSB : ∀ y, y ∈ (stdPiece RS (offS k) (affS k)).placed → y ∈ B.placed →
      pieceVal (stdPiece RS (offS k) (affS k)) y + κS = pieceVal B y + κB)
    (tSH : ∀ y, y ∈ (stdPiece RS (offS k) (affS k)).placed → y ∈ (stdPiece RH (offH 0) (affH 0)).placed →
      pieceVal (stdPiece RS (offS k) (affS k)) y + κS = pieceVal (stdPiece RH (offH 0) (affH 0)) y + κH)
    (tBH : ∀ y, y ∈ B.placed → y ∈ (stdPiece RH (offH 0) (affH 0)).placed →
      pieceVal B y + κB = pieceVal (stdPiece RH (offH 0) (affH 0)) y + κH)
    (hadj : ∀ (i j : ℕ) (p q : Piece), i < j → (chainTri RS RH B k nh offS affS offH affH)[i]? = some p →
      (chainTri RS RH B k nh offS affS offH affH)[j]? = some q → ∀ x, x ∈ p.placed → x ∈ q.placed → LEdge k i j) :
    ∃ κ : ℕ → ℤ, PiecesAgree (chainTri RS RH B k nh offS affS offH affH) κ := by
  let δS : ℕ → ℤ := fun m => -cS + dotS bS (offS (m + 1))
  let δH : ℕ → ℤ := fun m => cH - dotS bH (offH (m + 1))
  refine ⟨kap k κS κB κH δS δH, ?_⟩
  -- the agreement on one ordered edge
  have edge : ∀ (i j : ℕ) (p q : Piece), i < j → (chainTri RS RH B k nh offS affS offH affH)[i]? = some p →
      (chainTri RS RH B k nh offS affS offH affH)[j]? = some q → ∀ x, x ∈ p.placed → x ∈ q.placed →
      pieceVal p x + kap k κS κB κH δS δH i = pieceVal q x + kap k κS κB κH δS δH j := by
    intro i j p q hij hp hq x hx1 hx2
    rcases hadj i j p q hij hp hq x hx1 hx2 with ⟨rfl, hj⟩ | ⟨hi, rfl⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · -- consecutive stems
      rw [get_stem _ _ _ _ _ _ _ _ _ _ (by omega), Option.some.injEq] at hp
      rw [get_stem _ _ _ _ _ _ _ _ _ _ hj, Option.some.injEq] at hq
      subst hp hq
      rw [(hsS i).1, (hsS i).2] at hx2 ⊢
      have e := LTransport.chain_agree RS (offS i) (affS i) vS bS cS hcS x hx1 hx2
      rw [e, kap_stem k κS κB κH δS δH i hj, ← (hsS i).1]
      ring
    · -- consecutive heads
      obtain ⟨m, rfl⟩ : ∃ m, i = k + 2 + m := ⟨i - (k + 2), by omega⟩
      rw [show k + 2 + m + 1 = k + 2 + (m + 1) by omega] at hq ⊢
      rw [get_head] at hp hq
      split_ifs at hp with h1
      split_ifs at hq with h2
      rw [Option.some.injEq] at hp hq
      subst hp hq
      rw [(hsH m).1, (hsH m).2] at hx2 ⊢
      have e := LTransport.chain_agree RH (offH m) (affH m) vH bH cH hcH x hx1 hx2
      rw [e, kap_head k κS κB κH δS δH m, ← (hsH m).1]
      ring
    · -- last stem and bridge
      rw [hi] at hp ⊢; rw [hj] at hq ⊢
      rw [get_stem _ _ _ _ _ _ _ _ _ _ le_rfl, Option.some.injEq] at hp
      rw [get_bridge, Option.some.injEq] at hq
      subst hp hq
      have e := tSB x hx1 hx2
      simp only [kap, le_rfl, if_true, Finset.Ico_self, Finset.sum_empty, add_zero, if_neg (by omega : ¬ k + 1 ≤ k)]
      linarith
    · -- last stem and first head
      rw [hi] at hp ⊢; rw [hj] at hq ⊢
      rw [get_stem _ _ _ _ _ _ _ _ _ _ le_rfl, Option.some.injEq] at hp
      rw [show k + 2 = k + 2 + 0 from rfl, get_head, if_pos hnh, Option.some.injEq] at hq
      subst hp hq
      have e := tSH x hx1 hx2
      simp only [kap, le_rfl, if_true, Finset.Ico_self, Finset.sum_empty, add_zero, if_neg (by omega : ¬ k + 2 + 0 ≤ k),
        if_neg (by omega : ¬ k + 2 + 0 = k + 1), Nat.sub_self, Finset.range_zero]
      linarith
    · -- bridge and first head
      rw [hi] at hp ⊢; rw [hj] at hq ⊢
      rw [get_bridge, Option.some.injEq] at hp
      rw [show k + 2 = k + 2 + 0 from rfl, get_head, if_pos hnh, Option.some.injEq] at hq
      subst hp hq
      have e := tBH x hx1 hx2
      simp only [kap, if_neg (by omega : ¬ k + 1 ≤ k), if_true, if_neg (by omega : ¬ k + 2 + 0 ≤ k),
        if_neg (by omega : ¬ k + 2 + 0 = k + 1), Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero]
      linarith
  intro i j p q hp hq x hx1 hx2 _ _
  rcases lt_trichotomy i j with h | rfl | h
  · exact edge i j p q h hp hq x hx1 hx2
  · rw [hp, Option.some.injEq] at hq; subst hq; rfl
  · exact (edge j i q p h hq hp x hx2 hx1).symm

end FLatticePaper.Tiles.LAgree
