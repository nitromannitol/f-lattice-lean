import FLatticePaper.Tiles.AltCorrectedGlueOdd
import FLatticePaper.Tiles.WeakAltNode
import FLatticePaper.Tiles.WeakStepPaper
import FLatticePaper.Tiles.ClosedPathAlt
import FLatticePaper.Tiles.AltShiftFamily
import FLatticePaper.Tiles.MixedCompatGeneral
import FLatticePaper.Tiles.AltMixedCompat
import FLatticePaper.Tiles.WeakStepAssembly

/-! # The node of a corrected alternate odd child (route (B), odd child), in the copy order of `copies6O`

At a corrected word `w` (`w` ends in `two`) the alternate odd child is the union of six standard copies (`altOdd_cover`): the four copies
of the doubled odd register and the two plain copies of the even register. The copies are taken in the order of `SurgicalAlt.copies6O`:
position `0 = v + oA`, `1 = oB`, `2 = v + oB`, `3 = oA`, `4`, `5` (the even register), with the doubled partners at positions `(0,3)` and
`(1,2)`. The glue is the glue over the list `altOddDp` in this order, obtained from the closed-path condition of the original order by the
re-indexing `oddCopyIdx`. The doubled piece at `oA` is placed on positions `3` (first copy) and `0` (second copy). -/

namespace FLatticePaper.Tiles.AltCorrectedNodeOdd

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles FLatticePaper.Tiles.Standard
open FLatticePaper.Tiles.ChildGlue FLatticePaper.Tiles.ClosedPathAlt FLatticePaper.Tiles.SiteInduction
open FLatticePaper.Tiles.AltRotStep FLatticePaper.Tiles.AltCorrectedGlueOdd FLatticePaper.Tiles.ClosedPathAltSum
open FLatticePaper.Tiles.SurgicalAlt FLatticePaper.Tiles.SurgicalWeak FLatticePaper.Tiles.WeakAltNode
open FLatticePaper.Tiles.WeakStepPaper FLatticePaper.Tiles.ClosedPathSum
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.JointInduction
open FLatticePaper.Tiles.StandardClause (fracOdd fracEven)

/-! ### Generic lemmas (used by the even child too) -/

/-- The consistency of a register along the shift `v`, from the agreement of its two copies on their overlap. -/
theorem dbl_cons_of (P : PartialOdometer) (oA aA v a2 : Site) (β0 β1 : ℤ)
    (hov : ∀ z : Site, z - oA ∈ P.dom → z - oA - v ∈ P.dom →
      P.val (z - oA) + dot2 aA z + β0 = P.val (z - oA - v) + dot2 (aA + a2) z + β1) :
    ∀ y ∈ P.dom, y - v ∈ P.dom →
      P.val y = P.val (y - v) + (a2.1 * y.1 + a2.2 * y.2) + (a2.1 * oA.1 + a2.2 * oA.2 + β1 - β0) := by
  intro y hy hyv
  have h := hov (y + oA) (by rw [add_sub_cancel_right]; exact hy)
    (by rw [show y + oA - oA - v = y - v by abel]; exact hyv)
  rw [add_sub_cancel_right] at h
  simp only [dot2, Prod.fst_add, Prod.snd_add] at h ⊢
  linear_combination h

/-- The doubled placement, with the kept part of the second copy only agreeing with the first copy on their overlap. -/
theorem placed_dbl (P : PartialOdometer) (g : Site → ℤ) (oA aA v a2 : Site) (β0 β1 : ℤ) (K0 K1 : Set Site)
    (hK0dom : ∀ x ∈ K0, x - oA ∈ P.dom)
    (h0 : ∀ x ∈ K0, g x = P.val (x - oA) + dot2 aA x + β0)
    (h1 : ∀ x ∈ K1, g x = P.val (x - (v + oA)) + dot2 (aA + a2) x + β1)
    (hcov : ∀ x ∈ K0 ∪ K1, x - oA ∈ P.dom → x ∈ K0) :
    ∀ x ∈ K0 ∪ K1, g x = (dblPieceA P v a2 (a2.1 * oA.1 + a2.2 * oA.2 + β1 - β0)).val (x - oA) + dot2 aA x + β0 := by
  intro x hx
  by_cases hp : x - oA ∈ P.dom
  · rw [h0 x (hcov x hx hp)]
    simp only [dblPieceA, if_pos hp]
  · have hx1 : x ∈ K1 := by
      rcases hx with h | h
      · exact absurd (hK0dom x h) hp
      · exact h
    rw [h1 x hx1]
    simp only [dblPieceA, if_neg hp, dot2, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    rw [show x - (v + oA) = x - oA - v by abel]
    ring

/-- The doubled placement when the first copy is not kept in full: on the overlap with the second copy, the value of the glue is
given by the agreement `hagr` (the closed-path condition of the pair). -/
theorem placed_dbl_agree (P : PartialOdometer) (g : Site → ℤ) (oA aA v a2 : Site) (β0 β1 : ℤ) (K0 K1 : Set Site)
    (hK0dom : ∀ x ∈ K0, x - oA ∈ P.dom)
    (h0 : ∀ x ∈ K0, g x = P.val (x - oA) + dot2 aA x + β0)
    (h1 : ∀ x ∈ K1, g x = P.val (x - (v + oA)) + dot2 (aA + a2) x + β1)
    (hagr : ∀ x ∈ K1, x - oA ∈ P.dom → g x = P.val (x - oA) + dot2 aA x + β0) :
    ∀ x ∈ K0 ∪ K1, g x = (dblPieceA P v a2 (a2.1 * oA.1 + a2.2 * oA.2 + β1 - β0)).val (x - oA) + dot2 aA x + β0 := by
  intro x hx
  by_cases hp : x - oA ∈ P.dom
  · rcases hx with h | h
    · rw [h0 x h]
      simp only [dblPieceA, if_pos hp]
    · rw [hagr x h hp]
      simp only [dblPieceA, if_pos hp]
  · have hx1 : x ∈ K1 := by
      rcases hx with h | h
      · exact absurd (hK0dom x h) hp
      · exact h
    rw [h1 x hx1]
    simp only [dblPieceA, if_neg hp, dot2, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    rw [show x - (v + oA) = x - oA - v by abel]
    ring

/-- The kept part of copy `i`, with the copies as a set family, is unchanged when the copies agree up to `i`. -/
theorem keptPart_congr (D E : ℕ → Set (ℤ × ℤ)) (flag : ℕ → Bool) (Dbl : ℕ → ℕ → Prop) (i : ℕ)
    (hDE : ∀ j, j ≤ i → D j = E j) : keptPart D flag Dbl i = keptSet E flag Dbl i := by
  ext z
  simp only [keptPart, keptSet, Set.mem_setOf_eq, hDE i le_rfl]
  apply and_congr_right
  intro _
  apply not_congr
  constructor
  · rintro ⟨j, hj, h1, h2, h3⟩
    exact ⟨j, hj, h1, h2, by rw [← hDE j hj.le]; exact h3⟩
  · rintro ⟨j, hj, h1, h2, h3⟩
    exact ⟨j, hj, h1, h2, by rw [hDE j hj.le]; exact h3⟩

/-- Membership in a translate of the odd tile. -/
theorem mem_shiftS_odd_iff (u : Word) (a x : ℤ × ℤ) : x ∈ shiftS (tOddSet u) a ↔ x - a ∈ oddTile u := by
  rw [mem_shiftS_tOdd, Standard.mem_shift]

/-- Membership in a translate of the even tile. -/
theorem mem_shiftS_even_iff (u : Word) (a x : ℤ × ℤ) : x ∈ shiftS (tEvenSet u) a ↔ x - a ∈ evenTile u := by
  rw [mem_shiftS_tEven, Standard.mem_shift]

/-! ### The copy order `(0, 2, 3, 1)` for the odd child -/

/-- The six copies of the corrected odd child, in the order of `copies6O`. -/
abbrev oddCopies (w u1 u2 : Word) : ℕ → Set (ℤ × ℤ) :=
  copies6O (oddTile u1) (oddTile u1) (oddTile u1) (oddTile u1) (evenTile u2)
    (cofW w (altP0Coeff (phase w == 1) .dsP1Plus)) (cofW w (altP0Coeff (phase w == 1) .dsP1Minus))
    (cofW w (altP0Coeff (phase w == 1) .q1Plus)) (cofW w (altP0Coeff (phase w == 1) .q1Minus)) (shiftP w)

/-- The index of `altOddD` that holds the copy at position `i` of the copy order of `copies6O`. -/
def oddCopyIdx : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 0
  | i => i

/-- The four doubled offsets in the copy order of `copies6O`: `v + oA`, `oB`, `v + oB`, `oA`. -/
def altOddDp (w : Word) : List (ℤ × ℤ) :=
  [shiftP w + cofW w (altP0Coeff (phase w == 1) .dsP1Plus), cofW w (altP0Coeff (phase w == 1) .dsP1Minus),
    shiftP w + cofW w (altP0Coeff (phase w == 1) .dsP1Minus), cofW w (altP0Coeff (phase w == 1) .dsP1Plus)]

theorem altOddDp_length (w : Word) : (altOddDp w).length = 4 := rfl

theorem oddCopyIdx_flag (i : ℕ) (hi : i < 6) : (4 ≤ i ↔ 4 ≤ oddCopyIdx i) := by
  interval_cases i <;> simp [oddCopyIdx]

theorem oddCopyIdx_lt (i : ℕ) (hi : i < 6) : oddCopyIdx i < 6 := by
  interval_cases i <;> simp [oddCopyIdx]

theorem altOddDp_getD (w : Word) (i : ℕ) (hi : i < 4) :
    (altOddDp w).getD i 0 = (altOddD w).getD (oddCopyIdx i) 0 := by
  interval_cases i <;> rfl

theorem mem_altOddDp_iff (w : Word) (a : ℤ × ℤ) : a ∈ altOddDp w ↔ a ∈ altOddD w := by
  simp only [altOddDp, altOddD, List.mem_cons, List.mem_nil_iff, or_false]
  tauto

/-- The piece of position `i` of the copy order is the piece of the index `oddCopyIdx i` of `altOddD`. -/
theorem pieceSet_perm_odd (w : Word) (T1 T2 : Set (ℤ × ℤ)) (i : ℕ) (hi : i < 6) :
    pieceSet (altOddDp w) (altOddR w) T1 T2 i = pieceSet (altOddD w) (altOddR w) T1 T2 (oddCopyIdx i) := by
  have hl : (altOddDp w).length = 4 := rfl
  have hl' : (altOddD w).length = 4 := rfl
  unfold pieceSet
  by_cases h4 : i < 4
  · have hc : oddCopyIdx i < 4 := by interval_cases i <;> simp [oddCopyIdx]
    rw [if_pos (by rw [hl]; exact h4), if_pos (by rw [hl']; exact hc), altOddDp_getD w i h4]
  · have hc : ¬ oddCopyIdx i < 4 := by
      interval_cases i <;> simp [oddCopyIdx] at h4 ⊢
    rw [if_neg (by rw [hl]; exact h4), if_neg (by rw [hl']; exact hc)]
    interval_cases i <;> rfl

/-- The copies of the odd alternate child, as the pieces of the glue in the order `altOddDp` (for `i < 6`). -/
theorem copies6_odd (w u1 u2 : Word) (i : ℕ) (hi : i < 6) :
    oddCopies w u1 u2 i = pieceSet (altOddDp w) (altOddR w) (tOddSet u1) (tEvenSet u2) i := by
  interval_cases i <;>
    simp [oddCopies, copies6O, pieceSet, altOddDp, altOddR, shiftS, tOddSet, tEvenSet, add_comm]

/-- Membership in a doubled piece of the odd alternate child (in the copy order). -/
theorem mem_piece_oddDp (w u1 u2 : Word) (i : ℕ) (hi : i < 4) (z : ℤ × ℤ) :
    z ∈ pieceSet (altOddDp w) (altOddR w) (tOddSet u1) (tEvenSet u2) i ↔
      z - (altOddDp w).getD i 0 ∈ oddTile u1 := by
  have hlt : i < (altOddDp w).length := by simpa [altOddDp] using hi
  unfold pieceSet
  rw [if_pos hlt, mem_shiftS_odd_iff]

/-- Membership in a plain piece of the odd alternate child (in the copy order). -/
theorem mem_piece_evenRp (w u1 u2 : Word) (i : ℕ) (hi : 4 ≤ i) (z : ℤ × ℤ) :
    z ∈ pieceSet (altOddDp w) (altOddR w) (tOddSet u1) (tEvenSet u2) i ↔
      z - (altOddR w).getD (i - 4) 0 ∈ evenTile u2 := by
  have hnlt : ¬ i < (altOddDp w).length := by simp [altOddDp]; omega
  unfold pieceSet
  rw [if_neg hnlt, mem_shiftS_even_iff]
  rfl

/-- Every copy of the corrected odd child lies in its alternate tile. -/
theorem kept_sub_odd (w u1 u2 : Word) (hc : w.getLast? = some Digit.two) (hw : ¬ IsBase w)
    (h1 : (stateAt w).tOdd = oddTile u1) (h2 : (stateAt w).tEven = evenTile u2)
    (i : ℕ) (hi : i < 6) (x : ℤ × ℤ) (hx : x ∈ oddCopies w u1 u2 i) :
    x ∈ SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w := by
  rw [altOdd_cover w u1 u2 hc hw h1 h2]
  rw [copies6_odd w u1 u2 i hi] at hx
  interval_cases i
  · exact Or.inl ⟨_, by simp [altOddDp, altOddD],
      (mem_shiftS_odd_iff u1 _ x).2 ((mem_piece_oddDp w u1 u2 0 (by norm_num) x).1 hx)⟩
  · exact Or.inl ⟨_, by simp [altOddDp, altOddD],
      (mem_shiftS_odd_iff u1 _ x).2 ((mem_piece_oddDp w u1 u2 1 (by norm_num) x).1 hx)⟩
  · exact Or.inl ⟨_, by simp [altOddDp, altOddD],
      (mem_shiftS_odd_iff u1 _ x).2 ((mem_piece_oddDp w u1 u2 2 (by norm_num) x).1 hx)⟩
  · exact Or.inl ⟨_, by simp [altOddDp, altOddD],
      (mem_shiftS_odd_iff u1 _ x).2 ((mem_piece_oddDp w u1 u2 3 (by norm_num) x).1 hx)⟩
  · exact Or.inr ⟨_, by simp [altOddR],
      (mem_shiftS_even_iff u2 _ x).2 ((mem_piece_evenRp w u1 u2 4 (by norm_num) x).1 hx)⟩
  · exact Or.inr ⟨_, by simp [altOddR],
      (mem_shiftS_even_iff u2 _ x).2 ((mem_piece_evenRp w u1 u2 5 (by norm_num) x).1 hx)⟩

/-! ### The glue in the copy order -/

/-- **The glue of the six copies of the corrected odd child in the copy order of `copies6O`.** The closed-path condition of the original
order gives the constants, transported by `oddCopyIdx`; `glue_kept_pieces` applies with the partners `(0,3)`, `(1,2)`. The two partner
agreements are returned as well. -/
theorem altOdd_glue_perm (w u1 u2 : Word) (hw : ¬ IsBase w)
    (h1 : (stateAt w).tOdd = oddTile u1) (h2 : (stateAt w).tEven = evenTile u2) (oP oQ : ℤ × ℤ → ℤ) (c : ℕ → ℤ)
    (hC : AltClosedPathOdd w u1 u2 (placedAltOdd w oP oQ c)) :
    ∃ κ : ℕ → ℤ, ∃ g : ℤ × ℤ → ℤ,
      (∀ i, i < 6 → ∀ z ∈ keptSet (pieceSet (altOddDp w) (altOddR w) (tOddSet u1) (tEvenSet u2))
          (fun i => decide (4 ≤ i)) (fun i j => (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2)) i,
          g z = placedAltOdd w oP oQ c (oddCopyIdx i) z + κ i) ∧
      (∀ z, z ∈ pieceSet (altOddDp w) (altOddR w) (tOddSet u1) (tEvenSet u2) 0 →
          z ∈ pieceSet (altOddDp w) (altOddR w) (tOddSet u1) (tEvenSet u2) 3 →
          placedAltOdd w oP oQ c (oddCopyIdx 0) z + κ 0 = placedAltOdd w oP oQ c (oddCopyIdx 3) z + κ 3) ∧
      (∀ z, z ∈ pieceSet (altOddDp w) (altOddR w) (tOddSet u1) (tEvenSet u2) 1 →
          z ∈ pieceSet (altOddDp w) (altOddR w) (tOddSet u1) (tEvenSet u2) 2 →
          placedAltOdd w oP oQ c (oddCopyIdx 1) z + κ 1 = placedAltOdd w oP oQ c (oddCopyIdx 2) z + κ 2) := by
  unfold AltClosedPathOdd ClosedPathAltSum.ClosedPathGen at hC
  obtain ⟨κ0, hM, hD⟩ := hC
  have hflag : pieceFlag (altOddDp w) = fun i => decide (4 ≤ i) := by
    funext i; simp [pieceFlag, altOddDp]
  have hflagσ : ∀ i, i < 6 → pieceFlag (altOddDp w) i = pieceFlag (altOddD w) (oddCopyIdx i) := by
    intro i hi
    have hi' := oddCopyIdx_flag i hi
    simp only [pieceFlag]
    rw [decide_eq_decide, altOddDp_length, show (altOddD w).length = 4 from rfl]
    exact hi'
  have hmix : ∀ a ∈ altOddDp w, ∀ b ∈ altOddR w, ∀ z : ℤ × ℤ, z ∈ shiftS (tOddSet u1) a →
      z ∈ shiftS (tEvenSet u2) b → z ∈ shiftS (marksOdd u1) a ∧ z ∈ shiftS (marksEven u2) b :=
    fun a ha b hb z hza hzb =>
      altOdd_mixed w u1 u2 hw h1 h2 a ((mem_altOddDp_iff w a).1 ha) b hb z hza hzb
  have hagree : ∀ i j, i < (altOddDp w).length + (altOddR w).length →
      j < (altOddDp w).length + (altOddR w).length → pieceFlag (altOddDp w) i ≠ pieceFlag (altOddDp w) j →
      ∀ z, z ∈ pieceSet (altOddDp w) (altOddR w) (marksOdd u1) (marksEven u2) i →
        z ∈ pieceSet (altOddDp w) (altOddR w) (marksOdd u1) (marksEven u2) j →
        placedAltOdd w oP oQ c (oddCopyIdx i) z + κ0 (oddCopyIdx i) =
          placedAltOdd w oP oQ c (oddCopyIdx j) z + κ0 (oddCopyIdx j) := by
    intro i j hi hj hf z hzi hzj
    have hL : (altOddDp w).length + (altOddR w).length = 6 := rfl
    have hi6 : i < 6 := by omega
    have hj6 : j < 6 := by omega
    rw [pieceSet_perm_odd w _ _ i hi6] at hzi
    rw [pieceSet_perm_odd w _ _ j hj6] at hzj
    have hL' : (altOddD w).length + (altOddR w).length = 6 := rfl
    rw [hflagσ i hi6, hflagσ j hj6] at hf
    exact hM (oddCopyIdx i) (oddCopyIdx j) (by rw [hL']; exact oddCopyIdx_lt i hi6)
      (by rw [hL']; exact oddCopyIdx_lt j hj6) hf z hzi hzj
  have hp03 : ∀ z, z ∈ pieceSet (altOddDp w) (altOddR w) (tOddSet u1) (tEvenSet u2) 0 →
      z ∈ pieceSet (altOddDp w) (altOddR w) (tOddSet u1) (tEvenSet u2) 3 →
      placedAltOdd w oP oQ c (oddCopyIdx 0) z + κ0 (oddCopyIdx 0) =
        placedAltOdd w oP oQ c (oddCopyIdx 3) z + κ0 (oddCopyIdx 3) := by
    intro z hzi hzj
    rw [pieceSet_perm_odd w _ _ 0 (by norm_num)] at hzi
    rw [pieceSet_perm_odd w _ _ 3 (by norm_num)] at hzj
    exact (hD 0 1 (by simp [altOddD, altOddR]) (by simp [altOddD, altOddR]) (by norm_num)
      (by simp [pieceFlag, altOddD]) (by simp [dblEven]) z hzj hzi).symm
  have hp12 : ∀ z, z ∈ pieceSet (altOddDp w) (altOddR w) (tOddSet u1) (tEvenSet u2) 1 →
      z ∈ pieceSet (altOddDp w) (altOddR w) (tOddSet u1) (tEvenSet u2) 2 →
      placedAltOdd w oP oQ c (oddCopyIdx 1) z + κ0 (oddCopyIdx 1) =
        placedAltOdd w oP oQ c (oddCopyIdx 2) z + κ0 (oddCopyIdx 2) := by
    intro z hzi hzj
    rw [pieceSet_perm_odd w _ _ 1 (by norm_num)] at hzi
    rw [pieceSet_perm_odd w _ _ 2 (by norm_num)] at hzj
    exact hD 2 3 (by simp [altOddD, altOddR]) (by simp [altOddD, altOddR]) (by norm_num)
      (by simp [pieceFlag, altOddD]) (by simp [dblEven]) z hzi hzj
  have hdbl : ∀ i j, i < (altOddDp w).length + (altOddR w).length →
      j < (altOddDp w).length + (altOddR w).length → i < j → pieceFlag (altOddDp w) i = pieceFlag (altOddDp w) j →
      ((i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2)) → ∀ z, z ∈ pieceSet (altOddDp w) (altOddR w) (tOddSet u1) (tEvenSet u2) i →
        z ∈ pieceSet (altOddDp w) (altOddR w) (tOddSet u1) (tEvenSet u2) j →
        placedAltOdd w oP oQ c (oddCopyIdx i) z + κ0 (oddCopyIdx i) =
          placedAltOdd w oP oQ c (oddCopyIdx j) z + κ0 (oddCopyIdx j) := by
    intro i j _ _ _ _ hdb z hzi hzj
    rcases hdb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp03 z hzi hzj
    · exact hp12 z hzi hzj
  obtain ⟨g, hg⟩ := glue_kept_pieces (altOddDp w) (altOddR w) (tOddSet u1) (tEvenSet u2) (marksOdd u1) (marksEven u2)
    (fun i j => (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2))
    (fun i z => placedAltOdd w oP oQ c (oddCopyIdx i) z + κ0 (oddCopyIdx i)) hmix hagree hdbl
  rw [hflag] at hg
  refine ⟨fun i => κ0 (oddCopyIdx i), g, fun i hi z hz => ?_, fun z h0 h3 => hp03 z h0 h3,
    fun z h1 h2 => hp12 z h1 h2⟩
  have hL : (altOddDp w).length + (altOddR w).length = 6 := rfl
  exact hg i (by rw [hL]; exact hi) z hz

/-! ### The corrected odd child: the node -/

/-- **The node of the corrected alternate odd child** (copy order of `copies6O`). The odometer is the glued function on `altOddTile`; its
kept-part values are the placed values at the index `oddCopyIdx i`. -/
theorem altOddNode_core (w u1 u2 : Word) (hw : ¬ IsBase w) (hc : w.getLast? = some Digit.two)
    (hreg : regsAt w = (some u1, some u2)) (h1 : (stateAt w).tOdd = oddTile u1)
    (h2 : (stateAt w).tEven = evenTile u2)
    (pOdd pEven aOdd aEven : Word → PartialOdometer) (c : ℕ → ℤ)
    (hdP : (pOdd u1).dom = oddTile u1) (hdQ : (pEven u2).dom = evenTile u2)
    (hRP : RespectsAnchored (oddTile u1) (SiteStrings.hWordOf u1 false) (SiteStrings.vWordOf u1 false) (pOdd u1).val)
    (hC : AltClosedPathOdd w u1 u2 (placedAltOdd w (pOdd u1).val (pEven u2).val c)) :
    ∃ wao : PartialOdometer, wao.dom = SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w ∧
      AltOddNodeP paperS wao pOdd pEven aOdd aEven w ∧
      ∃ κ' : ℕ → ℤ, ∀ i < 6, ∀ x ∈ keptPart (oddCopies w u1 u2) (fun i => decide (4 ≤ i))
        (fun i j => (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2)) i,
        wao.val x = placedAltOdd w (pOdd u1).val (pEven u2).val c (oddCopyIdx i) x + κ' i := by
  have hty : altTypeOf w = some Digit.two := by simpa [altTypeOf] using hc
  have hty' : (altTypeOf w == some Digit.two) = true := by rw [hty]; rfl
  have hq1 : altQ1Coeff (phase w == 1) Digit.two = none := by cases phase w == 1 <;> rfl
  set oA := cofW w (altP0Coeff (phase w == 1) .dsP1Plus) with hoA
  set oB := cofW w (altP0Coeff (phase w == 1) .dsP1Minus) with hoB
  set oC := cofW w (altP0Coeff (phase w == 1) .q1Plus) with hoC
  set oD := cofW w (altP0Coeff (phase w == 1) .q1Minus) with hoD
  set v := shiftP w with hv
  set aA := cafW w (altP0Coeff (phase w == 1) .dsP1Plus) with haA
  set aB := cafW w (altP0Coeff (phase w == 1) .dsP1Minus) with haB
  set aC := cafW w (altP0Coeff (phase w == 1) .q1Plus) with haC
  set aD := cafW w (altP0Coeff (phase w == 1) .q1Minus) with haD
  set a2 := affS w with ha2
  -- the glue in the copy order
  obtain ⟨κ, g, hgk0, hp03, hp12⟩ := altOdd_glue_perm w u1 u2 hw h1 h2 (pOdd u1).val (pEven u2).val c hC
  set K : ℕ → Set (ℤ × ℤ) := keptPart (oddCopies w u1 u2) (fun i => decide (4 ≤ i))
    (fun i j => (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2)) with hK
  have hgk : ∀ i, i < 6 → ∀ x ∈ K i, g x = placedAltOdd w (pOdd u1).val (pEven u2).val c (oddCopyIdx i) x + κ i := by
    intro i hi x hx
    have hx' : x ∈ keptPart (oddCopies w u1 u2) (fun i => decide (4 ≤ i))
        (fun i j => (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2)) i := hx
    rw [keptPart_congr (oddCopies w u1 u2) (pieceSet (altOddDp w) (altOddR w) (tOddSet u1) (tEvenSet u2))
      (fun i => decide (4 ≤ i)) (fun i j => (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2)) i
      (fun j hj => copies6_odd w u1 u2 j (by omega))] at hx'
    exact hgk0 i hi x hx'
  have kdom : ∀ i, i < 6 → ∀ x ∈ K i, x ∈ SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w :=
    fun i hi x hx => kept_sub_odd w u1 u2 hc hw h1 h2 i hi x hx.1
  -- membership of the six copies
  have hm0 : ∀ x, x ∈ oddCopies w u1 u2 0 ↔ x - (v + oA) ∈ (pOdd u1).dom := by
    intro x; rw [copies6_odd w u1 u2 0 (by norm_num), mem_piece_oddDp w u1 u2 0 (by norm_num), hdP]; rfl
  have hm1 : ∀ x, x ∈ oddCopies w u1 u2 1 ↔ x - oB ∈ (pOdd u1).dom := by
    intro x; rw [copies6_odd w u1 u2 1 (by norm_num), mem_piece_oddDp w u1 u2 1 (by norm_num), hdP]; rfl
  have hm2 : ∀ x, x ∈ oddCopies w u1 u2 2 ↔ x - (v + oB) ∈ (pOdd u1).dom := by
    intro x; rw [copies6_odd w u1 u2 2 (by norm_num), mem_piece_oddDp w u1 u2 2 (by norm_num), hdP]; rfl
  have hm3 : ∀ x, x ∈ oddCopies w u1 u2 3 ↔ x - oA ∈ (pOdd u1).dom := by
    intro x; rw [copies6_odd w u1 u2 3 (by norm_num), mem_piece_oddDp w u1 u2 3 (by norm_num), hdP]; rfl
  have hm4 : ∀ x, x ∈ oddCopies w u1 u2 4 ↔ x - oC ∈ (pEven u2).dom := by
    intro x; rw [copies6_odd w u1 u2 4 (by norm_num), mem_piece_evenRp w u1 u2 4 (by norm_num), hdQ]; rfl
  have hm5 : ∀ x, x ∈ oddCopies w u1 u2 5 ↔ x - oD ∈ (pEven u2).dom := by
    intro x; rw [copies6_odd w u1 u2 5 (by norm_num), mem_piece_evenRp w u1 u2 5 (by norm_num), hdQ]; rfl
  -- the overlap constants of the doubled piece at oA (positions 3 and 0)
  have hov03 : ∀ z : ℤ × ℤ, z - oA ∈ (pOdd u1).dom → z - oA - v ∈ (pOdd u1).dom →
      (pOdd u1).val (z - oA) + dot2 aA z + (c 0 + κ 3) =
        (pOdd u1).val (z - oA - v) + dot2 (aA + a2) z + (c 1 + κ 0) := by
    intro z p0 p1
    have hz3 : z ∈ pieceSet (altOddDp w) (altOddR w) (tOddSet u1) (tEvenSet u2) 3 := by
      rw [← copies6_odd w u1 u2 3 (by norm_num)]; exact (hm3 z).2 p0
    have hz0 : z ∈ pieceSet (altOddDp w) (altOddR w) (tOddSet u1) (tEvenSet u2) 0 := by
      rw [← copies6_odd w u1 u2 0 (by norm_num)]
      exact (hm0 z).2 (by rw [show z - (v + oA) = z - oA - v by abel]; exact p1)
    have e := hp03 z hz0 hz3
    have e0 : placedAltOdd w (pOdd u1).val (pEven u2).val c (oddCopyIdx 0) z =
        (pOdd u1).val (z - (v + oA)) + dot2 (aA + a2) z + c 1 := by
      show (pOdd u1).val (z - (v + oA)) + dot2 (aA + a2) z + c 1 = _
      rfl
    have e3 : placedAltOdd w (pOdd u1).val (pEven u2).val c (oddCopyIdx 3) z =
        (pOdd u1).val (z - oA) + dot2 aA z + c 0 := rfl
    rw [e0, e3] at e
    rw [show z - (v + oA) = z - oA - v by abel] at e
    linarith
  have hov12 : ∀ z : ℤ × ℤ, z - oB ∈ (pOdd u1).dom → z - oB - v ∈ (pOdd u1).dom →
      (pOdd u1).val (z - oB) + dot2 aB z + (c 2 + κ 1) =
        (pOdd u1).val (z - oB - v) + dot2 (aB + a2) z + (c 3 + κ 2) := by
    intro z p0 p1
    have hz1 : z ∈ pieceSet (altOddDp w) (altOddR w) (tOddSet u1) (tEvenSet u2) 1 := by
      rw [← copies6_odd w u1 u2 1 (by norm_num)]; exact (hm1 z).2 p0
    have hz2 : z ∈ pieceSet (altOddDp w) (altOddR w) (tOddSet u1) (tEvenSet u2) 2 := by
      rw [← copies6_odd w u1 u2 2 (by norm_num)]
      exact (hm2 z).2 (by rw [show z - (v + oB) = z - oB - v by abel]; exact p1)
    have e := hp12 z hz1 hz2
    have e1 : placedAltOdd w (pOdd u1).val (pEven u2).val c (oddCopyIdx 1) z =
        (pOdd u1).val (z - oB) + dot2 aB z + c 2 := rfl
    have e2 : placedAltOdd w (pOdd u1).val (pEven u2).val c (oddCopyIdx 2) z =
        (pOdd u1).val (z - oB - v) + dot2 (aB + a2) z + c 3 := by
      show (pOdd u1).val (z - (v + oB)) + dot2 (aB + a2) z + c 3 = _
      rw [show z - (v + oB) = z - oB - v by abel]
    rw [e1, e2] at e
    linarith
  -- the doubled pieces
  have hcons03 := dbl_cons_of (pOdd u1) oA aA v a2 (c 0 + κ 3) (c 1 + κ 0) hov03
  have hcons12 := dbl_cons_of (pOdd u1) oB aB v a2 (c 2 + κ 1) (c 3 + κ 2) hov12
  have hA1 := dblAlt_false Side.hMinus (parentsAt w).odd.num (parentsAt w).odd.den true
    (SiteStrings.hWordOf u1 false) (SiteStrings.vWordOf u1 false) (pOdd u1) v
    (a2.1 * oA.1 + a2.2 * oA.2 + (c 1 + κ 0) - (c 0 + κ 3)) hcons03
    (by rw [hdP]; exact side_inside (oddTile u1) (SiteStrings.hWordOf u1 false) (SiteStrings.vWordOf u1 false) (pOdd u1).val hRP _)
  have hA2 := dblAlt_true Side.hMinus (parentsAt w).odd.num (parentsAt w).odd.den true
    (SiteStrings.hWordOf u1 false) (SiteStrings.vWordOf u1 false) (pOdd u1) v
    (a2.1 * oB.1 + a2.2 * oB.2 + (c 3 + κ 2) - (c 2 + κ 1)) hcons12
    (by rw [hdP]; exact side_inside (oddTile u1) (SiteStrings.hWordOf u1 false) (SiteStrings.vWordOf u1 false) (pOdd u1).val hRP _)
  rw [hdP] at hA1 hA2
  -- the kept parts and their membership facts
  have hK3dom : ∀ x ∈ K 3, x - oA ∈ (pOdd u1).dom := fun x hx => (hm3 x).1 hx.1
  have hK1dom : ∀ x ∈ K 1, x - oB ∈ (pOdd u1).dom := fun x hx => (hm1 x).1 hx.1
  have kept0 : ∀ x, x ∈ oddCopies w u1 u2 0 → x ∈ K 0 :=
    fun x h => ⟨h, fun hex => by
      obtain ⟨j, hj, -⟩ := hex
      exact absurd hj (Nat.not_lt_zero j)⟩
  have excl2 : ∀ x, x ∈ K 2 → x ∉ oddCopies w u1 u2 0 :=
    fun x hx hm => hx.2 ⟨0, by norm_num, by decide, by decide, hm⟩
  have kept1 : ∀ x, x ∈ oddCopies w u1 u2 1 → x ∉ oddCopies w u1 u2 0 → x ∈ K 1 :=
    fun x h h0 => ⟨h, fun hex => by
      obtain ⟨j, hj, -, -, hm⟩ := hex
      interval_cases j
      exact h0 hm⟩
  -- the values on the kept parts
  have gval3 : ∀ x ∈ K 3, g x = (pOdd u1).val (x - oA) + dot2 aA x + (c 0 + κ 3) := by
    intro x hx
    rw [hgk 3 (by norm_num) x hx]
    show (pOdd u1).val (x - oA) + dot2 aA x + c 0 + κ 3 = _
    ring
  have gval0 : ∀ x ∈ K 0, g x = (pOdd u1).val (x - (v + oA)) + dot2 (aA + a2) x + (c 1 + κ 0) := by
    intro x hx
    rw [hgk 0 (by norm_num) x hx]
    show (pOdd u1).val (x - (v + oA)) + dot2 (aA + a2) x + c 1 + κ 0 = _
    ring
  have gval1 : ∀ x ∈ K 1, g x = (pOdd u1).val (x - oB) + dot2 aB x + (c 2 + κ 1) := by
    intro x hx
    rw [hgk 1 (by norm_num) x hx]
    show (pOdd u1).val (x - oB) + dot2 aB x + c 2 + κ 1 = _
    ring
  have gval2 : ∀ x ∈ K 2, g x = (pOdd u1).val (x - (v + oB)) + dot2 (aB + a2) x + (c 3 + κ 2) := by
    intro x hx
    rw [hgk 2 (by norm_num) x hx]
    show (pOdd u1).val (x - (v + oB)) + dot2 (aB + a2) x + c 3 + κ 2 = _
    ring
  have gval4 : ∀ x ∈ K 4, g x = (pEven u2).val (x - oC) + dot2 aC x + (c 4 + κ 4) := by
    intro x hx
    rw [hgk 4 (by norm_num) x hx]
    show (pEven u2).val (x - oC) + dot2 aC x + c 4 + κ 4 = _
    ring
  have gval5 : ∀ x ∈ K 5, g x = (pEven u2).val (x - oD) + dot2 aD x + (c 5 + κ 5) := by
    intro x hx
    rw [hgk 5 (by norm_num) x hx]
    show (pEven u2).val (x - oD) + dot2 aD x + c 5 + κ 5 = _
    ring
  -- the agreement of the second copy (position 0) with the first copy (position 3), on their overlap
  have hagr : ∀ x ∈ K 0, x - oA ∈ (pOdd u1).dom → g x = (pOdd u1).val (x - oA) + dot2 aA x + (c 0 + κ 3) := by
    intro x hx hp
    have hz0 : x ∈ pieceSet (altOddDp w) (altOddR w) (tOddSet u1) (tEvenSet u2) 0 := by
      rw [← copies6_odd w u1 u2 0 (by norm_num)]; exact hx.1
    have hz3 : x ∈ pieceSet (altOddDp w) (altOddR w) (tOddSet u1) (tEvenSet u2) 3 := by
      rw [← copies6_odd w u1 u2 3 (by norm_num)]; exact (hm3 x).2 hp
    have eg := hgk 0 (by norm_num) x hx
    have E := hp03 x hz0 hz3
    rw [eg, E]
    show (pOdd u1).val (x - oA) + dot2 aA x + c 0 + κ 3 = _
    ring
  -- the doubled pieces are placed on their kept parts
  have hpl03 := placed_dbl_agree (pOdd u1) g oA aA v a2 (c 0 + κ 3) (c 1 + κ 0) (K 3) (K 0) hK3dom gval3 gval0 hagr
  have hpl12 := placed_dbl (pOdd u1) g oB aB v a2 (c 2 + κ 1) (c 3 + κ 2) (K 1) (K 2) hK1dom gval1 gval2
    (fun x hx hp => by
      rcases hx with h | h
      · exact h
      · exact kept1 x ((hm1 x).2 hp) (excl2 x h))
  -- the odometer: the glued function on the alternate tile
  refine ⟨⟨SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w, g⟩, rfl, ?_, κ, fun i hi x hx => hgk i hi x hx⟩
  unfold AltOddNodeP
  dsimp only
  have hQe : (regOdo paperS pOdd pEven (some u1, some u2).2 false).dom = evenTile u2 := hdQ
  rw [hty', hreg, hty, hQe]
  refine ⟨dblPieceA (pOdd u1) v a2 (a2.1 * oA.1 + a2.2 * oA.2 + (c 1 + κ 0) - (c 0 + κ 3)),
    dblPieceA (pOdd u1) v a2 (a2.1 * oB.1 + a2.2 * oB.2 + (c 3 + κ 2) - (c 2 + κ 1)), hA1, hA2, ?_, ?_, ?_, ?_, ?_⟩
  · unfold PlacedOn
    have hd30 : ∀ x ∈ K 3 ∪ K 0, x ∈ SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w := by
      intro x hx
      rcases hx with h | h
      · exact kdom 3 (by norm_num) x h
      · exact kdom 0 (by norm_num) x h
    exact ⟨c 0 + κ 3, hd30, hpl03⟩
  · unfold PlacedOn
    have hd12 : ∀ x ∈ K 1 ∪ K 2, x ∈ SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w := by
      intro x hx
      rcases hx with h | h
      · exact kdom 1 (by norm_num) x h
      · exact kdom 2 (by norm_num) x h
    exact ⟨c 2 + κ 1, hd12, hpl12⟩
  · unfold PlacedOn
    have hv4 : ∀ x ∈ K 4, g x = (pEven u2).val (x - oC) + dot2 aC x + (c 4 + κ 4) := gval4
    exact ⟨c 4 + κ 4, fun x hx => kdom 4 (by norm_num) x hx, hv4⟩
  · unfold PlacedOn
    have hv5 : ∀ x ∈ K 5, g x = (pEven u2).val (x - oD) + dot2 aD x + (c 5 + κ 5) := gval5
    exact ⟨c 5 + κ 5, fun x hx => kdom 5 (by norm_num) x hx, hv5⟩
  · dsimp only
    rw [hq1]
    trivial

/-- **The node of the corrected alternate odd child, for the paper data** (copy order of `copies6O`). -/
theorem altOddNode_corrected (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (w : Word)
    (hg : GoodBelow D f w.length) (hw : ¬ IsBase w) (hc : w.getLast? = some Digit.two) :
    ∃ wao : PartialOdometer, wao.dom = SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w ∧
      AltOddNodeP D.S wao (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven)
        (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) w ∧
      ∃ (u1 u2 : Word) (κ : ℕ → ℤ), regsAt w = (some u1, some u2) ∧
        ∀ i < 6, ∀ x ∈ keptPart (oddCopies w u1 u2) (fun i => decide (4 ≤ i))
          (fun i j => (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2)) i,
          wao.val x = placedAltOdd w (below f w u1).tOdd.val (below f w u2).tEven.val (fun _ => 0) (oddCopyIdx i) x + κ i := by
  obtain ⟨u1, u2, hreg⟩ := WeakStepAssembly.regsAt_nonbase w hw
  have hl1 : u1.length < w.length := JointInduction.regsAt_lt w u1 (Or.inl (by rw [hreg]))
  have hl2 : u2.length < w.length := JointInduction.regsAt_lt w u2 (Or.inr (by rw [hreg]))
  have hb1 := JointRot.below_of_lt f w u1 hl1
  have hb2 := JointRot.below_of_lt f w u2 hl2
  obtain ⟨hS1, -⟩ := hg u1 hl1
  obtain ⟨hS2, -⟩ := hg u2 hl2
  have hdO : (f u1).tOdd.dom = oddTile u1 := by
    rw [(WeakStepAssembly.slice_domains D f u1 hS1).1, hS]; rfl
  have hdE : (f u2).tEven.dom = evenTile u2 := by
    rw [(WeakStepAssembly.slice_domains D f u2 hS2).2, hS]; rfl
  have hRPf : RespectsAnchored (f u1).tOdd.dom (SiteStrings.hWordOf u1 false) (SiteStrings.vWordOf u1 false)
      (f u1).tOdd.val := (WeakStepAssembly.slice_respects D f u1 hS1).1
  have hRQf : RespectsAnchored (f u2).tEven.dom (SiteStrings.hWordOf u2 true) (SiteStrings.vWordOf u2 true)
      (f u2).tEven.val := (WeakStepAssembly.slice_respects D f u2 hS2).2
  have h1 : (stateAt w).tOdd = oddTile u1 := (WeakStepPaper.regsAt_tiles w).1 u1 (by rw [hreg])
  have h2 : (stateAt w).tEven = evenTile u2 := (WeakStepPaper.regsAt_tiles w).2.2.1 u2 (by rw [hreg])
  have hp : (parentsAt w).odd = fracOdd u1 := (WeakStepAssembly.regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (WeakStepAssembly.regsAt_parents w).2 u2 (by rw [hreg])
  obtain ⟨⟨k, hk⟩, -⟩ := AltShiftFamily.altShiftCompatInput_paper D hS hA f w u1 u2 hg hw hreg
  have hkk : ∃ k : ℤ, ∀ x, x ∈ tOddSet u1 → x + shiftP w ∈ tOddSet u1 →
      (below f w u1).tOdd.val (x + shiftP w) - (below f w u1).tOdd.val x - dot2 (affS w) x = k := by
    refine ⟨k, fun x hx hx' => ?_⟩
    have e := hk x (by rw [hdO]; exact hx) (by rw [hdO]; exact hx')
    rw [hb1]
    simpa [dot2, dotS] using e
  have hcomp : AltMixedCompatOdd w u1 u2
      (placedAltOdd w (below f w u1).tOdd.val (below f w u2).tEven.val (fun _ => 0)) := by
    rw [hb1, hb2]
    exact AltMixedCompat.odd_of_standard w u1 u2 hp hq (f u1).tOdd.val (f u2).tEven.val (fun _ => 0)
      (MixedCompatGeneral.mixedCompatInput D hS hA f w u1 u2 hg hw hreg).1
  have hRP : RespectsAnchored (oddTile u1) (SiteStrings.hWordOf u1 false) (SiteStrings.vWordOf u1 false)
      (below f w u1).tOdd.val := by
    rw [hb1, ← hdO]; exact hRPf
  have hRQ : RespectsAnchored (evenTile u2) (SiteStrings.hWordOf u2 true) (SiteStrings.vWordOf u2 true)
      (below f w u2).tEven.val := by
    rw [hb2, ← hdE]; exact hRQf
  have hC := altClosedPathOdd_all w u1 u2 hp hq (below f w u1).tOdd.val (below f w u2).tEven.val (fun _ => 0)
    hRP hRQ hkk hcomp
  have hdP : (below f w u1).tOdd.dom = oddTile u1 := by rw [hb1, hdO]
  have hdQ : (below f w u2).tEven.dom = evenTile u2 := by rw [hb2, hdE]
  obtain ⟨wao, hd, hn, κ', hk'⟩ := altOddNode_core w u1 u2 hw hc hreg h1 h2 (fun u => (below f w u).tOdd)
    (fun u => (below f w u).tEven) (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun _ => 0)
    hdP hdQ hRP hC
  exact ⟨wao, hd, by rw [hS]; exact hn, u1, u2, κ', hreg, hk'⟩

end FLatticePaper.Tiles.AltCorrectedNodeOdd
