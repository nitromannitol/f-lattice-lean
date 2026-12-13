import FLatticePaper.Tiles.AltCorrectedNodeOdd
import FLatticePaper.Tiles.AltCorrectedGlueEven
import FLatticePaper.Tiles.AltMixedCompat
import FLatticePaper.Tiles.MixedCompatGeneral
import FLatticePaper.Tiles.AltShiftFamily

/-! # The node of a corrected alternate even child (route (B), even child), in the copy order of `copies6E`

At a corrected word `w` (`w` ends in `three`) the alternate even child is the union of six standard copies (`altEven_cover`): the
four copies of the doubled even register and the two plain copies of the odd register. The copies are taken in the order of
`SurgicalAlt.copies6E`: position `0 = oA`, `1 = oB`, `2 = v + oB`, `3 = v + oA`, `4`, `5` (the odd register), with the doubled
partners at positions `(0,3)` and `(1,2)`. The glue of the six copies is the glue over the list `altEvenDp` in this order, obtained from
the closed-path condition of the original order `altEvenD` by the re-indexing `evenCopyIdx`.

Its odometer is the glued function `g`. The doubled pieces are placed with `dblAlt_true` (positions 0,3) and `dblAlt_false` (positions
1,2), and the plain pieces on their kept parts. -/

namespace FLatticePaper.Tiles.AltCorrectedNodeEven

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles FLatticePaper.Tiles.Standard
open FLatticePaper.Tiles.ChildGlue FLatticePaper.Tiles.ClosedPathAlt FLatticePaper.Tiles.SiteInduction
open FLatticePaper.Tiles.AltRotStep FLatticePaper.Tiles.AltCorrectedGlueOdd FLatticePaper.Tiles.AltCorrectedGlueEven
open FLatticePaper.Tiles.AltCorrectedNodeOdd FLatticePaper.Tiles.ClosedPathAltSum
open FLatticePaper.Tiles.SurgicalAlt FLatticePaper.Tiles.SurgicalWeak FLatticePaper.Tiles.WeakAltNode
open FLatticePaper.Tiles.WeakStepPaper FLatticePaper.Tiles.ClosedPathSum
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.JointInduction
open FLatticePaper.Tiles.StandardClause (fracOdd fracEven)

/-! ### The copy order `(0, 2, 3, 1)` -/

/-- The index of `altEvenD` that holds the copy at position `i` of the copy order of `copies6E`. -/
def evenCopyIdx : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | 3 => 1
  | i => i

/-- The four doubled offsets in the copy order of `copies6E`: `oA`, `oB`, `v + oB`, `v + oA`. -/
def altEvenDp (w : Word) : List (ℤ × ℤ) :=
  [cofW w (altQ0Coeff (phase w == 1) .dsQ1Plus), cofW w (altQ0Coeff (phase w == 1) .dsQ1Minus),
    shiftQ w + cofW w (altQ0Coeff (phase w == 1) .dsQ1Minus), shiftQ w + cofW w (altQ0Coeff (phase w == 1) .dsQ1Plus)]

theorem altEvenDp_length (w : Word) : (altEvenDp w).length = 4 := rfl

theorem evenCopyIdx_flag (i : ℕ) (hi : i < 6) : (4 ≤ i ↔ 4 ≤ evenCopyIdx i) := by
  interval_cases i <;> simp [evenCopyIdx]

theorem evenCopyIdx_lt (i : ℕ) (hi : i < 6) : evenCopyIdx i < 6 := by
  interval_cases i <;> simp [evenCopyIdx]

theorem altEvenDp_getD (w : Word) (i : ℕ) (hi : i < 4) :
    (altEvenDp w).getD i 0 = (altEvenD w).getD (evenCopyIdx i) 0 := by
  interval_cases i <;> rfl

theorem mem_altEvenDp_iff (w : Word) (a : ℤ × ℤ) : a ∈ altEvenDp w ↔ a ∈ altEvenD w := by
  simp only [altEvenDp, altEvenD, List.mem_cons, List.mem_nil_iff, or_false]
  tauto

/-- The piece of position `i` of the copy order is the piece of the index `evenCopyIdx i` of `altEvenD`. -/
theorem pieceSet_perm (w : Word) (T1 T2 : Set (ℤ × ℤ)) (i : ℕ) (hi : i < 6) :
    pieceSet (altEvenDp w) (altEvenR w) T1 T2 i = pieceSet (altEvenD w) (altEvenR w) T1 T2 (evenCopyIdx i) := by
  have hl : (altEvenDp w).length = 4 := rfl
  have hl' : (altEvenD w).length = 4 := rfl
  unfold pieceSet
  by_cases h4 : i < 4
  · have hc : evenCopyIdx i < 4 := by interval_cases i <;> simp [evenCopyIdx]
    rw [if_pos (by rw [hl]; exact h4), if_pos (by rw [hl']; exact hc), altEvenDp_getD w i h4]
  · have hc : ¬ evenCopyIdx i < 4 := by
      interval_cases i <;> simp [evenCopyIdx] at h4 ⊢
    rw [if_neg (by rw [hl]; exact h4), if_neg (by rw [hl']; exact hc)]
    interval_cases i <;> rfl

/-! ### The six copies and their pieces -/

/-- The six copies of the corrected even child, in the order of `copies6E`. -/
abbrev evenCopies (w u1 u2 : Word) : ℕ → Set (ℤ × ℤ) :=
  copies6E (evenTile u2) (evenTile u2) (evenTile u2) (evenTile u2) (oddTile u1)
    (cofW w (altQ0Coeff (phase w == 1) .dsQ1Plus)) (cofW w (altQ0Coeff (phase w == 1) .dsQ1Minus))
    (cofW w (altQ0Coeff (phase w == 1) .p1Plus)) (cofW w (altQ0Coeff (phase w == 1) .p1Minus)) (shiftQ w)

/-- The copies of the even alternate child, as the pieces of the glue in the order `altEvenDp` (for `i < 6`). -/
theorem copies6_even (w u1 u2 : Word) (i : ℕ) (hi : i < 6) :
    evenCopies w u1 u2 i = pieceSet (altEvenDp w) (altEvenR w) (tEvenSet u2) (tOddSet u1) i := by
  interval_cases i <;>
    simp [evenCopies, copies6E, pieceSet, altEvenDp, altEvenR, shiftS, tOddSet, tEvenSet, add_comm]

/-- Membership in a doubled piece of the even alternate child (in the copy order). -/
theorem mem_piece_evenDp (w u1 u2 : Word) (i : ℕ) (hi : i < 4) (z : ℤ × ℤ) :
    z ∈ pieceSet (altEvenDp w) (altEvenR w) (tEvenSet u2) (tOddSet u1) i ↔
      z - (altEvenDp w).getD i 0 ∈ evenTile u2 := by
  have hlt : i < (altEvenDp w).length := by simpa [altEvenDp] using hi
  unfold pieceSet
  rw [if_pos hlt, mem_shiftS_even_iff]

/-- Membership in a plain piece of the even alternate child (in the copy order). -/
theorem mem_piece_oddRp (w u1 u2 : Word) (i : ℕ) (hi : 4 ≤ i) (z : ℤ × ℤ) :
    z ∈ pieceSet (altEvenDp w) (altEvenR w) (tEvenSet u2) (tOddSet u1) i ↔
      z - (altEvenR w).getD (i - 4) 0 ∈ oddTile u1 := by
  have hnlt : ¬ i < (altEvenDp w).length := by simp [altEvenDp]; omega
  unfold pieceSet
  rw [if_neg hnlt, mem_shiftS_odd_iff]
  rfl

/-- Every copy of the corrected even child lies in its alternate tile. -/
theorem kept_sub_even (w u1 u2 : Word) (hc : w.getLast? = some Digit.three) (hw : ¬ IsBase w)
    (h1 : (stateAt w).tOdd = oddTile u1) (h2 : (stateAt w).tEven = evenTile u2)
    (i : ℕ) (hi : i < 6) (x : ℤ × ℤ) (hx : x ∈ evenCopies w u1 u2 i) :
    x ∈ SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w := by
  rw [altEven_cover w u1 u2 hc hw h1 h2]
  rw [copies6_even w u1 u2 i hi] at hx
  interval_cases i
  · exact Or.inl ⟨_, by simp [altEvenDp, altEvenD],
      (mem_shiftS_even_iff u2 _ x).2 ((mem_piece_evenDp w u1 u2 0 (by norm_num) x).1 hx)⟩
  · exact Or.inl ⟨_, by simp [altEvenDp, altEvenD],
      (mem_shiftS_even_iff u2 _ x).2 ((mem_piece_evenDp w u1 u2 1 (by norm_num) x).1 hx)⟩
  · exact Or.inl ⟨_, by simp [altEvenDp, altEvenD],
      (mem_shiftS_even_iff u2 _ x).2 ((mem_piece_evenDp w u1 u2 2 (by norm_num) x).1 hx)⟩
  · exact Or.inl ⟨_, by simp [altEvenDp, altEvenD],
      (mem_shiftS_even_iff u2 _ x).2 ((mem_piece_evenDp w u1 u2 3 (by norm_num) x).1 hx)⟩
  · exact Or.inr ⟨_, by simp [altEvenR],
      (mem_shiftS_odd_iff u1 _ x).2 ((mem_piece_oddRp w u1 u2 4 (by norm_num) x).1 hx)⟩
  · exact Or.inr ⟨_, by simp [altEvenR],
      (mem_shiftS_odd_iff u1 _ x).2 ((mem_piece_oddRp w u1 u2 5 (by norm_num) x).1 hx)⟩

/-! ### The glue in the copy order `(0, 2, 3, 1)` -/

/-- **The glue of the six copies in the copy order of `copies6E`.** The closed-path condition of the original order gives the
constants, transported by `evenCopyIdx`; `glue_kept_pieces` applies with the partners `(0,3)`, `(1,2)`. The two partner agreements
are returned as well, since the doubled pieces need them. -/
theorem altEven_glue_perm (w u1 u2 : Word) (hw : ¬ IsBase w)
    (h1 : (stateAt w).tOdd = oddTile u1) (h2 : (stateAt w).tEven = evenTile u2) (oP oQ : ℤ × ℤ → ℤ) (c : ℕ → ℤ)
    (hC : AltClosedPathEven w u1 u2 (placedAltEven w oP oQ c)) :
    ∃ κ : ℕ → ℤ, ∃ g : ℤ × ℤ → ℤ,
      (∀ i, i < 6 → ∀ z ∈ keptSet (pieceSet (altEvenDp w) (altEvenR w) (tEvenSet u2) (tOddSet u1))
          (fun i => decide (4 ≤ i)) (fun i j => (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2)) i,
          g z = placedAltEven w oP oQ c (evenCopyIdx i) z + κ i) ∧
      (∀ z, z ∈ pieceSet (altEvenDp w) (altEvenR w) (tEvenSet u2) (tOddSet u1) 0 →
          z ∈ pieceSet (altEvenDp w) (altEvenR w) (tEvenSet u2) (tOddSet u1) 3 →
          placedAltEven w oP oQ c (evenCopyIdx 0) z + κ 0 = placedAltEven w oP oQ c (evenCopyIdx 3) z + κ 3) ∧
      (∀ z, z ∈ pieceSet (altEvenDp w) (altEvenR w) (tEvenSet u2) (tOddSet u1) 1 →
          z ∈ pieceSet (altEvenDp w) (altEvenR w) (tEvenSet u2) (tOddSet u1) 2 →
          placedAltEven w oP oQ c (evenCopyIdx 1) z + κ 1 = placedAltEven w oP oQ c (evenCopyIdx 2) z + κ 2) := by
  unfold AltClosedPathEven ClosedPathAltSum.ClosedPathGen at hC
  obtain ⟨κ0, hM, hD⟩ := hC
  have hflag : pieceFlag (altEvenDp w) = fun i => decide (4 ≤ i) := by
    funext i; simp [pieceFlag, altEvenDp]
  have hflagσ : ∀ i, i < 6 → pieceFlag (altEvenDp w) i = pieceFlag (altEvenD w) (evenCopyIdx i) := by
    intro i hi
    have hi' := evenCopyIdx_flag i hi
    simp only [pieceFlag]
    rw [decide_eq_decide, altEvenDp_length, show (altEvenD w).length = 4 from rfl]
    exact hi'
  have hmix : ∀ a ∈ altEvenDp w, ∀ b ∈ altEvenR w, ∀ z : ℤ × ℤ, z ∈ shiftS (tEvenSet u2) a →
      z ∈ shiftS (tOddSet u1) b → z ∈ shiftS (marksEven u2) a ∧ z ∈ shiftS (marksOdd u1) b :=
    fun a ha b hb z hza hzb =>
      altEven_mixed w u1 u2 hw h1 h2 a ((mem_altEvenDp_iff w a).1 ha) b hb z hza hzb
  have hagree : ∀ i j, i < (altEvenDp w).length + (altEvenR w).length →
      j < (altEvenDp w).length + (altEvenR w).length → pieceFlag (altEvenDp w) i ≠ pieceFlag (altEvenDp w) j →
      ∀ z, z ∈ pieceSet (altEvenDp w) (altEvenR w) (marksEven u2) (marksOdd u1) i →
        z ∈ pieceSet (altEvenDp w) (altEvenR w) (marksEven u2) (marksOdd u1) j →
        placedAltEven w oP oQ c (evenCopyIdx i) z + κ0 (evenCopyIdx i) =
          placedAltEven w oP oQ c (evenCopyIdx j) z + κ0 (evenCopyIdx j) := by
    intro i j hi hj hf z hzi hzj
    have hL : (altEvenDp w).length + (altEvenR w).length = 6 := rfl
    have hi6 : i < 6 := by omega
    have hj6 : j < 6 := by omega
    rw [pieceSet_perm w _ _ i hi6] at hzi
    rw [pieceSet_perm w _ _ j hj6] at hzj
    have hL' : (altEvenD w).length + (altEvenR w).length = 6 := rfl
    rw [hflagσ i hi6, hflagσ j hj6] at hf
    exact hM (evenCopyIdx i) (evenCopyIdx j) (by rw [hL']; exact evenCopyIdx_lt i hi6)
      (by rw [hL']; exact evenCopyIdx_lt j hj6) hf z hzi hzj
  have hp03 : ∀ z, z ∈ pieceSet (altEvenDp w) (altEvenR w) (tEvenSet u2) (tOddSet u1) 0 →
      z ∈ pieceSet (altEvenDp w) (altEvenR w) (tEvenSet u2) (tOddSet u1) 3 →
      placedAltEven w oP oQ c (evenCopyIdx 0) z + κ0 (evenCopyIdx 0) =
        placedAltEven w oP oQ c (evenCopyIdx 3) z + κ0 (evenCopyIdx 3) := by
    intro z hzi hzj
    rw [pieceSet_perm w _ _ 0 (by norm_num)] at hzi
    rw [pieceSet_perm w _ _ 3 (by norm_num)] at hzj
    exact hD 0 1 (by simp [altEvenD, altEvenR]) (by simp [altEvenD, altEvenR]) (by norm_num)
      (by simp [pieceFlag, altEvenD]) (by simp [dblEven]) z hzi hzj
  have hp12 : ∀ z, z ∈ pieceSet (altEvenDp w) (altEvenR w) (tEvenSet u2) (tOddSet u1) 1 →
      z ∈ pieceSet (altEvenDp w) (altEvenR w) (tEvenSet u2) (tOddSet u1) 2 →
      placedAltEven w oP oQ c (evenCopyIdx 1) z + κ0 (evenCopyIdx 1) =
        placedAltEven w oP oQ c (evenCopyIdx 2) z + κ0 (evenCopyIdx 2) := by
    intro z hzi hzj
    rw [pieceSet_perm w _ _ 1 (by norm_num)] at hzi
    rw [pieceSet_perm w _ _ 2 (by norm_num)] at hzj
    exact hD 2 3 (by simp [altEvenD, altEvenR]) (by simp [altEvenD, altEvenR]) (by norm_num)
      (by simp [pieceFlag, altEvenD]) (by simp [dblEven]) z hzi hzj
  have hdbl : ∀ i j, i < (altEvenDp w).length + (altEvenR w).length →
      j < (altEvenDp w).length + (altEvenR w).length → i < j → pieceFlag (altEvenDp w) i = pieceFlag (altEvenDp w) j →
      ((i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2)) → ∀ z, z ∈ pieceSet (altEvenDp w) (altEvenR w) (tEvenSet u2) (tOddSet u1) i →
        z ∈ pieceSet (altEvenDp w) (altEvenR w) (tEvenSet u2) (tOddSet u1) j →
        placedAltEven w oP oQ c (evenCopyIdx i) z + κ0 (evenCopyIdx i) =
          placedAltEven w oP oQ c (evenCopyIdx j) z + κ0 (evenCopyIdx j) := by
    intro i j _ _ _ _ hdb z hzi hzj
    rcases hdb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp03 z hzi hzj
    · exact hp12 z hzi hzj
  obtain ⟨g, hg⟩ := glue_kept_pieces (altEvenDp w) (altEvenR w) (tEvenSet u2) (tOddSet u1) (marksEven u2) (marksOdd u1)
    (fun i j => (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2))
    (fun i z => placedAltEven w oP oQ c (evenCopyIdx i) z + κ0 (evenCopyIdx i)) hmix hagree hdbl
  rw [hflag] at hg
  refine ⟨fun i => κ0 (evenCopyIdx i), g, fun i hi z hz => ?_, fun z h0 h3 => hp03 z h0 h3,
    fun z h1 h2 => hp12 z h1 h2⟩
  have hL : (altEvenDp w).length + (altEvenR w).length = 6 := rfl
  exact hg i (by rw [hL]; exact hi) z hz

/-! ### The corrected even child: the node -/

/-- **The node of the corrected alternate even child** (in the copy order), from the closed-path condition of the six copies. The
odometer is the glued function on `altEvenTile`; its kept-part values are the placed values at the index `evenCopyIdx i`. -/
theorem altEvenNode_core (w u1 u2 : Word) (hw : ¬ IsBase w) (hc : w.getLast? = some Digit.three)
    (hreg : regsAt w = (some u1, some u2)) (h1 : (stateAt w).tOdd = oddTile u1)
    (h2 : (stateAt w).tEven = evenTile u2)
    (pOdd pEven aOdd aEven : Word → PartialOdometer) (c : ℕ → ℤ)
    (hdP : (pOdd u1).dom = oddTile u1) (hdQ : (pEven u2).dom = evenTile u2)
    (hRQ : RespectsAnchored (evenTile u2) (SiteStrings.hWordOf u2 true) (SiteStrings.vWordOf u2 true) (pEven u2).val)
    (hC : AltClosedPathEven w u1 u2 (placedAltEven w (pOdd u1).val (pEven u2).val c)) :
    ∃ wae : PartialOdometer, wae.dom = SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w ∧
      AltEvenNodeP paperS wae pOdd pEven aOdd aEven w ∧
      ∃ κ' : ℕ → ℤ, ∀ i < 6, ∀ x ∈ keptPart (evenCopies w u1 u2) (fun i => decide (4 ≤ i))
        (fun i j => (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2)) i,
        wae.val x = placedAltEven w (pOdd u1).val (pEven u2).val c (evenCopyIdx i) x + κ' i := by
  have hty : altTypeOf w = some Digit.three := by simpa [altTypeOf] using hc
  have hty' : (altTypeOf w == some Digit.three) = true := by rw [hty]; rfl
  have hp1 : altP1Coeff (phase w == 1) Digit.three = none := by cases phase w == 1 <;> rfl
  set oA := cofW w (altQ0Coeff (phase w == 1) .dsQ1Plus) with hoA
  set oB := cofW w (altQ0Coeff (phase w == 1) .dsQ1Minus) with hoB
  set oC := cofW w (altQ0Coeff (phase w == 1) .p1Plus) with hoC
  set oD := cofW w (altQ0Coeff (phase w == 1) .p1Minus) with hoD
  set v := shiftQ w with hv
  set aA := cafW w (altQ0Coeff (phase w == 1) .dsQ1Plus) with haA
  set aB := cafW w (altQ0Coeff (phase w == 1) .dsQ1Minus) with haB
  set aC := cafW w (altQ0Coeff (phase w == 1) .p1Plus) with haC
  set aD := cafW w (altQ0Coeff (phase w == 1) .p1Minus) with haD
  set a2 := affS w with ha2
  -- the glue in the copy order
  obtain ⟨κ, g, hgk0, hp03, hp12⟩ := altEven_glue_perm w u1 u2 hw h1 h2 (pOdd u1).val (pEven u2).val c hC
  set K : ℕ → Set (ℤ × ℤ) := keptPart (evenCopies w u1 u2) (fun i => decide (4 ≤ i))
    (fun i j => (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2)) with hK
  have hgk : ∀ i, i < 6 → ∀ x ∈ K i, g x = placedAltEven w (pOdd u1).val (pEven u2).val c (evenCopyIdx i) x + κ i := by
    intro i hi x hx
    have hx' : x ∈ keptPart (evenCopies w u1 u2) (fun i => decide (4 ≤ i))
        (fun i j => (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2)) i := hx
    rw [keptPart_congr (evenCopies w u1 u2) (pieceSet (altEvenDp w) (altEvenR w) (tEvenSet u2) (tOddSet u1))
      (fun i => decide (4 ≤ i)) (fun i j => (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2)) i
      (fun j hj => copies6_even w u1 u2 j (by omega))] at hx'
    exact hgk0 i hi x hx'
  have kdom : ∀ i, i < 6 → ∀ x ∈ K i, x ∈ SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w :=
    fun i hi x hx => kept_sub_even w u1 u2 hc hw h1 h2 i hi x hx.1
  -- membership of the six copies
  have hm0 : ∀ x, x ∈ evenCopies w u1 u2 0 ↔ x - oA ∈ (pEven u2).dom := by
    intro x; rw [copies6_even w u1 u2 0 (by norm_num), mem_piece_evenDp w u1 u2 0 (by norm_num), hdQ]; rfl
  have hm1 : ∀ x, x ∈ evenCopies w u1 u2 1 ↔ x - oB ∈ (pEven u2).dom := by
    intro x; rw [copies6_even w u1 u2 1 (by norm_num), mem_piece_evenDp w u1 u2 1 (by norm_num), hdQ]; rfl
  have hm2 : ∀ x, x ∈ evenCopies w u1 u2 2 ↔ x - (v + oB) ∈ (pEven u2).dom := by
    intro x; rw [copies6_even w u1 u2 2 (by norm_num), mem_piece_evenDp w u1 u2 2 (by norm_num), hdQ]; rfl
  have hm3 : ∀ x, x ∈ evenCopies w u1 u2 3 ↔ x - (v + oA) ∈ (pEven u2).dom := by
    intro x; rw [copies6_even w u1 u2 3 (by norm_num), mem_piece_evenDp w u1 u2 3 (by norm_num), hdQ]; rfl
  -- the overlap constants of the two doubled pieces (positions (0,3) and (1,2))
  have hov03 : ∀ z : ℤ × ℤ, z - oA ∈ (pEven u2).dom → z - oA - v ∈ (pEven u2).dom →
      (pEven u2).val (z - oA) + dot2 aA z + (c 0 + κ 0) =
        (pEven u2).val (z - oA - v) + dot2 (aA + a2) z + (c 1 + κ 3) := by
    intro z p0 p1
    have hz0 : z ∈ pieceSet (altEvenDp w) (altEvenR w) (tEvenSet u2) (tOddSet u1) 0 := by
      rw [← copies6_even w u1 u2 0 (by norm_num)]; exact (hm0 z).2 p0
    have hz3 : z ∈ pieceSet (altEvenDp w) (altEvenR w) (tEvenSet u2) (tOddSet u1) 3 := by
      rw [← copies6_even w u1 u2 3 (by norm_num)]
      exact (hm3 z).2 (by rw [show z - (v + oA) = z - oA - v by abel]; exact p1)
    have e := hp03 z hz0 hz3
    have e0 : placedAltEven w (pOdd u1).val (pEven u2).val c (evenCopyIdx 0) z =
        (pEven u2).val (z - oA) + dot2 aA z + c 0 := rfl
    have e3 : placedAltEven w (pOdd u1).val (pEven u2).val c (evenCopyIdx 3) z =
        (pEven u2).val (z - oA - v) + dot2 (aA + a2) z + c 1 := by
      show (pEven u2).val (z - (v + oA)) + dot2 (aA + a2) z + c 1 = _
      rw [show z - (v + oA) = z - oA - v by abel]
    rw [e0, e3] at e
    linarith
  have hov12 : ∀ z : ℤ × ℤ, z - oB ∈ (pEven u2).dom → z - oB - v ∈ (pEven u2).dom →
      (pEven u2).val (z - oB) + dot2 aB z + (c 2 + κ 1) =
        (pEven u2).val (z - oB - v) + dot2 (aB + a2) z + (c 3 + κ 2) := by
    intro z p0 p1
    have hz1 : z ∈ pieceSet (altEvenDp w) (altEvenR w) (tEvenSet u2) (tOddSet u1) 1 := by
      rw [← copies6_even w u1 u2 1 (by norm_num)]; exact (hm1 z).2 p0
    have hz2 : z ∈ pieceSet (altEvenDp w) (altEvenR w) (tEvenSet u2) (tOddSet u1) 2 := by
      rw [← copies6_even w u1 u2 2 (by norm_num)]
      exact (hm2 z).2 (by rw [show z - (v + oB) = z - oB - v by abel]; exact p1)
    have e := hp12 z hz1 hz2
    have e1 : placedAltEven w (pOdd u1).val (pEven u2).val c (evenCopyIdx 1) z =
        (pEven u2).val (z - oB) + dot2 aB z + c 2 := rfl
    have e2 : placedAltEven w (pOdd u1).val (pEven u2).val c (evenCopyIdx 2) z =
        (pEven u2).val (z - oB - v) + dot2 (aB + a2) z + c 3 := by
      show (pEven u2).val (z - (v + oB)) + dot2 (aB + a2) z + c 3 = _
      rw [show z - (v + oB) = z - oB - v by abel]
    rw [e1, e2] at e
    linarith
  -- the doubled pieces
  have hcons03 := dbl_cons_of (pEven u2) oA aA v a2 (c 0 + κ 0) (c 1 + κ 3) hov03
  have hcons12 := dbl_cons_of (pEven u2) oB aB v a2 (c 2 + κ 1) (c 3 + κ 2) hov12
  have hA1 := dblAlt_true (FLatticePaper.Tiles.DoublingRespect.doublingSide false (phase w == 1))
    (parentsAt w).odd.num (parentsAt w).odd.den true
    (SiteStrings.hWordOf u2 true) (SiteStrings.vWordOf u2 true) (pEven u2) v
    (a2.1 * oA.1 + a2.2 * oA.2 + (c 1 + κ 3) - (c 0 + κ 0)) hcons03
    (by rw [hdQ]; exact side_inside (evenTile u2) (SiteStrings.hWordOf u2 true) (SiteStrings.vWordOf u2 true) (pEven u2).val hRQ _)
  have hA2 := dblAlt_false (FLatticePaper.Tiles.DoublingRespect.doublingSide false (phase w == 1))
    (parentsAt w).odd.num (parentsAt w).odd.den true
    (SiteStrings.hWordOf u2 true) (SiteStrings.vWordOf u2 true) (pEven u2) v
    (a2.1 * oB.1 + a2.2 * oB.2 + (c 3 + κ 2) - (c 2 + κ 1)) hcons12
    (by rw [hdQ]; exact side_inside (evenTile u2) (SiteStrings.hWordOf u2 true) (SiteStrings.vWordOf u2 true) (pEven u2).val hRQ _)
  rw [hdQ] at hA1 hA2
  -- the kept parts of the positions 0, 1, 2 and the membership facts
  have hK0dom : ∀ x ∈ K 0, x - oA ∈ (pEven u2).dom := fun x hx => (hm0 x).1 hx.1
  have hK1dom : ∀ x ∈ K 1, x - oB ∈ (pEven u2).dom := fun x hx => (hm1 x).1 hx.1
  have kept0 : ∀ x, x ∈ evenCopies w u1 u2 0 → x ∈ K 0 :=
    fun x h => ⟨h, fun hex => by
      obtain ⟨j, hj, -⟩ := hex
      exact absurd hj (Nat.not_lt_zero j)⟩
  have excl2 : ∀ x, x ∈ K 2 → x ∉ evenCopies w u1 u2 0 :=
    fun x hx hm => hx.2 ⟨0, by norm_num, by decide, by decide, hm⟩
  have kept1 : ∀ x, x ∈ evenCopies w u1 u2 1 → x ∉ evenCopies w u1 u2 0 → x ∈ K 1 :=
    fun x h h0 => ⟨h, fun hex => by
      obtain ⟨j, hj, -, -, hm⟩ := hex
      interval_cases j
      exact h0 hm⟩
  -- the values on the kept parts
  have gval0 : ∀ x ∈ K 0, g x = (pEven u2).val (x - oA) + dot2 aA x + (c 0 + κ 0) := by
    intro x hx
    rw [hgk 0 (by norm_num) x hx]
    show (pEven u2).val (x - oA) + dot2 aA x + c 0 + κ 0 = _
    ring
  have gval1 : ∀ x ∈ K 1, g x = (pEven u2).val (x - oB) + dot2 aB x + (c 2 + κ 1) := by
    intro x hx
    rw [hgk 1 (by norm_num) x hx]
    show (pEven u2).val (x - oB) + dot2 aB x + c 2 + κ 1 = _
    ring
  have gval2 : ∀ x ∈ K 2, g x = (pEven u2).val (x - (v + oB)) + dot2 (aB + a2) x + (c 3 + κ 2) := by
    intro x hx
    rw [hgk 2 (by norm_num) x hx]
    show (pEven u2).val (x - (v + oB)) + dot2 (aB + a2) x + c 3 + κ 2 = _
    ring
  have gval3 : ∀ x ∈ K 3, g x = (pEven u2).val (x - (v + oA)) + dot2 (aA + a2) x + (c 1 + κ 3) := by
    intro x hx
    rw [hgk 3 (by norm_num) x hx]
    show (pEven u2).val (x - (v + oA)) + dot2 (aA + a2) x + c 1 + κ 3 = _
    ring
  have gval4 : ∀ x ∈ K 4, g x = (pOdd u1).val (x - oC) + dot2 aC x + (c 4 + κ 4) := by
    intro x hx
    rw [hgk 4 (by norm_num) x hx]
    show (pOdd u1).val (x - oC) + dot2 aC x + c 4 + κ 4 = _
    ring
  have gval5 : ∀ x ∈ K 5, g x = (pOdd u1).val (x - oD) + dot2 aD x + (c 5 + κ 5) := by
    intro x hx
    rw [hgk 5 (by norm_num) x hx]
    show (pOdd u1).val (x - oD) + dot2 aD x + c 5 + κ 5 = _
    ring
  -- the doubled pieces are placed on their kept parts
  have hpl03 := placed_dbl (pEven u2) g oA aA v a2 (c 0 + κ 0) (c 1 + κ 3) (K 0) (K 3) hK0dom gval0 gval3
    (fun x hx hp => by
      rcases hx with h | h
      · exact h
      · exact kept0 x ((hm0 x).2 hp))
  have hpl12 := placed_dbl (pEven u2) g oB aB v a2 (c 2 + κ 1) (c 3 + κ 2) (K 1) (K 2) hK1dom gval1 gval2
    (fun x hx hp => by
      rcases hx with h | h
      · exact h
      · exact kept1 x ((hm1 x).2 hp) (excl2 x h))
  -- the odometer: the glued function on the alternate tile
  refine ⟨⟨SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w, g⟩, rfl, ?_, κ, fun i hi x hx => hgk i hi x hx⟩
  unfold AltEvenNodeP
  dsimp only
  have hQo : (regOdo paperS pOdd pEven (some u1, some u2).1 true).dom = oddTile u1 := hdP
  rw [hty', hreg, hty, hQo]
  refine ⟨dblPieceA (pEven u2) v a2 (a2.1 * oA.1 + a2.2 * oA.2 + (c 1 + κ 3) - (c 0 + κ 0)),
    dblPieceA (pEven u2) v a2 (a2.1 * oB.1 + a2.2 * oB.2 + (c 3 + κ 2) - (c 2 + κ 1)), hA1, hA2, ?_, ?_, ?_, ?_, ?_⟩
  · unfold PlacedOn
    have hd03 : ∀ x ∈ K 0 ∪ K 3, x ∈ SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w := by
      intro x hx
      rcases hx with h | h
      · exact kdom 0 (by norm_num) x h
      · exact kdom 3 (by norm_num) x h
    exact ⟨c 0 + κ 0, hd03, hpl03⟩
  · unfold PlacedOn
    have hd12 : ∀ x ∈ K 1 ∪ K 2, x ∈ SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w := by
      intro x hx
      rcases hx with h | h
      · exact kdom 1 (by norm_num) x h
      · exact kdom 2 (by norm_num) x h
    exact ⟨c 2 + κ 1, hd12, hpl12⟩
  · unfold PlacedOn
    have hv4 : ∀ x ∈ K 4, g x = (pOdd u1).val (x - oC) + dot2 aC x + (c 4 + κ 4) := gval4
    exact ⟨c 4 + κ 4, fun x hx => kdom 4 (by norm_num) x hx, hv4⟩
  · unfold PlacedOn
    have hv5 : ∀ x ∈ K 5, g x = (pOdd u1).val (x - oD) + dot2 aD x + (c 5 + κ 5) := gval5
    exact ⟨c 5 + κ 5, fun x hx => kdom 5 (by norm_num) x hx, hv5⟩
  · dsimp only
    rw [hp1]
    trivial

/-- **The node of the corrected alternate even child, for the paper data** (copy order of `copies6E`). The register consistency comes
from `altShiftCompatInput_paper`, the mixed compatibility from `mixedCompatInput`; the respects clause `RespectsHalfH` is not part of it. -/
theorem altEvenNode_corrected (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (w : Word)
    (hg : GoodBelow D f w.length) (hw : ¬ IsBase w) (hc : w.getLast? = some Digit.three) :
    ∃ wae : PartialOdometer, wae.dom = SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w ∧
      AltEvenNodeP D.S wae (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven)
        (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) w ∧
      ∃ (u1 u2 : Word) (κ : ℕ → ℤ), regsAt w = (some u1, some u2) ∧
        ∀ i < 6, ∀ x ∈ keptPart (evenCopies w u1 u2) (fun i => decide (4 ≤ i))
          (fun i j => (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2)) i,
          wae.val x = placedAltEven w (below f w u1).tOdd.val (below f w u2).tEven.val (fun _ => 0) (evenCopyIdx i) x + κ i := by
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
  -- the register consistency along the even shift (from the shift input of the paper data)
  obtain ⟨-, ⟨k, hk⟩⟩ := AltShiftFamily.altShiftCompatInput_paper D hS hA f w u1 u2 hg hw hreg
  have hkk : ∃ k : ℤ, ∀ x, x ∈ tEvenSet u2 → x + shiftQ w ∈ tEvenSet u2 →
      (below f w u2).tEven.val (x + shiftQ w) - (below f w u2).tEven.val x - dot2 (affS w) x = k := by
    refine ⟨k, fun x hx hx' => ?_⟩
    have e := hk x (by rw [hdE]; exact hx) (by rw [hdE]; exact hx')
    rw [hb2]
    simpa [dot2, dotS] using e
  -- the mixed compatibility and the closed-path condition of the six copies
  have hcomp : AltMixedCompatEven w u1 u2
      (placedAltEven w (below f w u1).tOdd.val (below f w u2).tEven.val (fun _ => 0)) := by
    rw [hb1, hb2]
    exact AltMixedCompat.even_of_standard w u1 u2 hp hq (f u1).tOdd.val (f u2).tEven.val (fun _ => 0)
      (MixedCompatGeneral.mixedCompatInput D hS hA f w u1 u2 hg hw hreg).1
  have hRP : RespectsAnchored (oddTile u1) (SiteStrings.hWordOf u1 false) (SiteStrings.vWordOf u1 false)
      (below f w u1).tOdd.val := by
    rw [hb1, ← hdO]; exact hRPf
  have hRQ : RespectsAnchored (evenTile u2) (SiteStrings.hWordOf u2 true) (SiteStrings.vWordOf u2 true)
      (below f w u2).tEven.val := by
    rw [hb2, ← hdE]; exact hRQf
  have hC := altClosedPathEven_all w u1 u2 hp hq (below f w u1).tOdd.val (below f w u2).tEven.val (fun _ => 0)
    hRP hRQ hkk hcomp
  have hdP : (below f w u1).tOdd.dom = oddTile u1 := by rw [hb1, hdO]
  have hdQ : (below f w u2).tEven.dom = evenTile u2 := by rw [hb2, hdE]
  obtain ⟨wae, hd, hn, κ', hk'⟩ := altEvenNode_core w u1 u2 hw hc hreg h1 h2 (fun u => (below f w u).tOdd)
    (fun u => (below f w u).tEven) (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun _ => 0)
    hdP hdQ hRQ hC
  exact ⟨wae, hd, by rw [hS]; exact hn, u1, u2, κ', hreg, hk'⟩

end FLatticePaper.Tiles.AltCorrectedNodeEven
