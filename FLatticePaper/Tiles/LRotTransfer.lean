import FLatticePaper.Tiles.LAdjacency
import FLatticePaper.Tiles.JointRot

/-! # The rotation of the L-corrected decompositions, geometrically

`lemma:l_correc_properties` (1) pairs the pieces of the even L-correction of `w` with those of the odd L-correction of `swapW w`
index by index (and the odd of `w` with the even of `swapW w`): `evenL_pairing`, `oddL_pairing`, the pairings of
`JointRot.evenL_rawRot` and `JointRot.oddL_rawRot` without the glued odometers. Each paired piece of the second correction is
mapped into its partner by `z ↦ i z + c`, one `c` for all pieces (`placed_map`), so pieces of the second correction that meet
are paired with pieces of the first that meet (`overlap_transfer`). -/

namespace FLatticePaper.Tiles.LRotTransfer

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.JointGlue FLatticePaper.Tiles.JointRot
open FLatticePaper.Tiles.Standard (swapW IsBase)
open FLatticePaper.Tiles.SurgicalWeak (regsAt regRun regStep regOdo WeakData)
open FLatticePaper.Tiles.SurgicalDict (offsetP0 offsetQ0 altShifts)
open FLatticePaper.Tiles.SurgicalAlt (AltCoeff altTypeOf altQ1Coeff altP1Coeff altP0Coeff altQ0Coeff coeffOff coeffAffine)

set_option maxHeartbeats 400000 in
theorem evenL_pairing (S : WeakData) (pO pE aO aE : Word → PartialOdometer) (w : Word) (plus elong : Bool)
    (hd : (!(stripTrailing Digit.three w).isEmpty && (stripTrailing Digit.three w).all (fun d => decide (d = Digit.two))) = false)
    (hlast : (stripTrailing Digit.three w).getLast? = some Digit.one ∨ (stripTrailing Digit.three w).getLast? = some Digit.two)
    (hS : RawRot (regOdo S pO pE (regsAt (stripTrailing Digit.three w)).1 true) (regOdo S pO pE (regsAt (swapW (stripTrailing Digit.three w))).2 false)
      (vP1 (stripTrailing Digit.three w) - ((0 : ℤ), (1 : ℤ))) 0)
    (hB : RawRot (regOdo S pO pE (regsAt (stripTrailing Digit.three w)).2 false) (regOdo S pO pE (regsAt (swapW (stripTrailing Digit.three w))).1 true)
      (vQ1 (stripTrailing Digit.three w) - ((0 : ℤ), (1 : ℤ))) 0)
    (hH : RawRot (regOdo S aO aE (regsAt (stripTrailing Digit.three w)).1 true) (regOdo S aO aE (regsAt (swapW (stripTrailing Digit.three w))).2 false)
      (altParP (stripTrailing Digit.three w)).1 (altParP (stripTrailing Digit.three w)).2) :
    List.Forall₂ (PairCond (texV1Even ((parentsAt w).current .even) - ((0 : ℤ), (1 : ℤ))) 0)
      (oddLPieces S pO pE aO aE (swapW w) (plus != W1Odd w) elong) (evenLPieces S pO pE aO aE w plus elong) := by
  obtain ⟨hsw1, hsw2⟩ := swapW_strip_three w
  have hWw := W1Odd_swapW w
  have htrip : (!(swapW (stripTrailing Digit.three w)).isEmpty && (swapW (stripTrailing Digit.three w)).all (fun d => decide (d = Digit.three))) = false := by
    rw [isEmpty_swapW, all_swapW_three]; exact hd
  have hpw : parentsAt w = ⟨(parentsAt (stripTrailing Digit.three w)).odd, ⟨(parentsAt (stripTrailing Digit.three w)).even.num +
      2 * (trailingCount Digit.three w : ℕ) * (parentsAt (stripTrailing Digit.three w)).odd.num,
      (parentsAt (stripTrailing Digit.three w)).even.den + 2 * (trailingCount Digit.three w : ℕ) * (parentsAt (stripTrailing Digit.three w)).odd.den⟩⟩ := by
    conv_lhs => rw [← strip_append_replicate Digit.three w]
    exact parents_append_threes _ _
  have hpsw : parentsAt (swapW w) = ⟨⟨(parentsAt (swapW (stripTrailing Digit.three w))).odd.num +
      (trailingCount Digit.three w : ℕ) * (parentsAt (swapW (stripTrailing Digit.three w))).even.num,
      (parentsAt (swapW (stripTrailing Digit.three w))).odd.den + (trailingCount Digit.three w : ℕ) * (parentsAt (swapW (stripTrailing Digit.three w))).even.den⟩,
      (parentsAt (swapW (stripTrailing Digit.three w))).even⟩ := by
    conv_lhs => rw [← strip_append_replicate Digit.three w, swapW_append, swapW_replicate]
    exact parents_append_twos _ _
  have hWo : W1Odd w = W1Odd (stripTrailing Digit.three w) := by
    conv_lhs => rw [← strip_append_replicate Digit.three w]
    exact W1Odd_append_replicate _ _ _ (by decide)
  obtain ⟨-, -, -, -, e5, e6⟩ := vecs_swapW (stripTrailing Digit.three w)
  have hq : ((parentsAt (stripTrailing Digit.three w)).even.num + (parentsAt (stripTrailing Digit.three w)).even.den) % 2 = 0 := (parentsAt_valid _).even_parity
  obtain ⟨a, hdq⟩ : ∃ a : ℤ, (parentsAt (stripTrailing Digit.three w)).even.den = 2 * a + (parentsAt (stripTrailing Digit.three w)).even.num :=
    ⟨((parentsAt (stripTrailing Digit.three w)).even.den - (parentsAt (stripTrailing Digit.three w)).even.num) / 2, by omega⟩
  have hA : (2 * a + (parentsAt (stripTrailing Digit.three w)).even.num - (parentsAt (stripTrailing Digit.three w)).even.num) / 2 = a := by omega
  have hB' : (2 * a + (parentsAt (stripTrailing Digit.three w)).even.num + (parentsAt (stripTrailing Digit.three w)).even.num) / 2 = a + (parentsAt (stripTrailing Digit.three w)).even.num := by omega
  simp only [evenLPieces, oddLPieces, hsw1, hsw2, hWw, hd, htrip, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    List.append_nil]
  refine List.rel_append (List.rel_append ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)) ?_
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro j _
    refine ⟨vP1 (stripTrailing Digit.three w) - ((0 : ℤ), (1 : ℤ)), 0, hS, ?_, ?_, ?_, fun x _ _ => by simp [stdPiece]⟩ <;>
    rcases hlast with hl | hl <;> cases hWs : W1Odd (stripTrailing Digit.three w) <;> cases plus <;> l_unfold <;> simp only [hdq] <;>
      simp only [hA, hB'] <;> l_ring
  · refine ⟨vQ1 (stripTrailing Digit.three w) - ((0 : ℤ), (1 : ℤ)), 0, hB, ?_, ?_, ?_, fun x _ _ => by simp [stdPiece]⟩ <;>
    rcases hlast with hl | hl <;> cases hWs : W1Odd (stripTrailing Digit.three w) <;> cases plus <;> l_unfold <;> simp only [hdq] <;>
      simp only [hA, hB'] <;> l_ring
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro i _
    refine ⟨(altParP (stripTrailing Digit.three w)).1, (altParP (stripTrailing Digit.three w)).2, hH, ?_, ?_, ?_, fun x _ _ => by simp⟩ <;>
    rcases hlast with hl | hl <;> cases hWs : W1Odd (stripTrailing Digit.three w) <;> cases plus <;> l_unfold <;> simp only [hdq] <;>
      simp only [hA, hB'] <;> l_ring

set_option maxHeartbeats 400000 in
theorem oddL_pairing (S : WeakData) (pO pE aO aE : Word → PartialOdometer) (w : Word) (plus elong : Bool)
    (hd : (!(stripTrailing Digit.two w).isEmpty && (stripTrailing Digit.two w).all (fun d => decide (d = Digit.three))) = false)
    (hlast : (stripTrailing Digit.two w).getLast? = some Digit.one ∨ (stripTrailing Digit.two w).getLast? = some Digit.three)
    (hS : RawRot (regOdo S pO pE (regsAt (stripTrailing Digit.two w)).2 false) (regOdo S pO pE (regsAt (swapW (stripTrailing Digit.two w))).1 true)
      (vQ1 (stripTrailing Digit.two w) - ((0 : ℤ), (1 : ℤ))) 0)
    (hB : RawRot (regOdo S pO pE (regsAt (stripTrailing Digit.two w)).1 true) (regOdo S pO pE (regsAt (swapW (stripTrailing Digit.two w))).2 false)
      (vP1 (stripTrailing Digit.two w) - ((0 : ℤ), (1 : ℤ))) 0)
    (hH : RawRot (regOdo S aO aE (regsAt (stripTrailing Digit.two w)).2 false) (regOdo S aO aE (regsAt (swapW (stripTrailing Digit.two w))).1 true)
      (altParQ (stripTrailing Digit.two w)).1 (altParQ (stripTrailing Digit.two w)).2) :
    List.Forall₂ (PairCond (texV1Odd ((parentsAt w).current .odd) - ((0 : ℤ), (1 : ℤ))) 0)
      (evenLPieces S pO pE aO aE (swapW w) (plus == W1Odd w) elong) (oddLPieces S pO pE aO aE w plus elong) := by
  obtain ⟨hsw1, hsw2⟩ := swapW_strip_two w
  have hWw := W1Odd_swapW w
  have hdbl : (!(swapW (stripTrailing Digit.two w)).isEmpty && (swapW (stripTrailing Digit.two w)).all (fun d => decide (d = Digit.two))) = false := by
    rw [isEmpty_swapW, all_swapW_two]; exact hd
  have hpw : parentsAt w = ⟨⟨(parentsAt (stripTrailing Digit.two w)).odd.num + (trailingCount Digit.two w : ℕ) * (parentsAt (stripTrailing Digit.two w)).even.num,
      (parentsAt (stripTrailing Digit.two w)).odd.den + (trailingCount Digit.two w : ℕ) * (parentsAt (stripTrailing Digit.two w)).even.den⟩, (parentsAt (stripTrailing Digit.two w)).even⟩ := by
    conv_lhs => rw [← strip_append_replicate Digit.two w]
    exact parents_append_twos _ _
  have hpsw : parentsAt (swapW w) = ⟨(parentsAt (swapW (stripTrailing Digit.two w))).odd, ⟨(parentsAt (swapW (stripTrailing Digit.two w))).even.num +
      2 * (trailingCount Digit.two w : ℕ) * (parentsAt (swapW (stripTrailing Digit.two w))).odd.num,
      (parentsAt (swapW (stripTrailing Digit.two w))).even.den + 2 * (trailingCount Digit.two w : ℕ) * (parentsAt (swapW (stripTrailing Digit.two w))).odd.den⟩⟩ := by
    conv_lhs => rw [← strip_append_replicate Digit.two w, swapW_append, swapW_replicate]
    exact parents_append_threes _ _
  have hWo : W1Odd w = W1Odd (stripTrailing Digit.two w) := by
    conv_lhs => rw [← strip_append_replicate Digit.two w]
    exact W1Odd_append_replicate _ _ _ (by decide)
  obtain ⟨-, -, -, -, e5, e6⟩ := vecs_swapW (stripTrailing Digit.two w)
  have hq : ((parentsAt (stripTrailing Digit.two w)).even.num + (parentsAt (stripTrailing Digit.two w)).even.den) % 2 = 0 := (parentsAt_valid _).even_parity
  obtain ⟨a, hdq⟩ : ∃ a : ℤ, (parentsAt (stripTrailing Digit.two w)).even.den = 2 * a + (parentsAt (stripTrailing Digit.two w)).even.num :=
    ⟨((parentsAt (stripTrailing Digit.two w)).even.den - (parentsAt (stripTrailing Digit.two w)).even.num) / 2, by omega⟩
  have hA : (2 * a + (parentsAt (stripTrailing Digit.two w)).even.num - (parentsAt (stripTrailing Digit.two w)).even.num) / 2 = a := by omega
  have hB' : (2 * a + (parentsAt (stripTrailing Digit.two w)).even.num + (parentsAt (stripTrailing Digit.two w)).even.num) / 2 = a + (parentsAt (stripTrailing Digit.two w)).even.num := by omega
  simp only [evenLPieces, oddLPieces, hsw1, hsw2, hWw, hd, hdbl, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    List.append_nil]
  refine List.rel_append (List.rel_append ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)) ?_
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro j _
    refine ⟨vQ1 (stripTrailing Digit.two w) - ((0 : ℤ), (1 : ℤ)), 0, hS, ?_, ?_, ?_, fun x _ _ => by simp [stdPiece]⟩ <;>
    rcases hlast with hl | hl <;> cases hWs : W1Odd (stripTrailing Digit.two w) <;> cases plus <;> l_unfold <;> simp only [hdq] <;>
      simp only [hA, hB'] <;> l_ring
  · refine ⟨vP1 (stripTrailing Digit.two w) - ((0 : ℤ), (1 : ℤ)), 0, hB, ?_, ?_, ?_, fun x _ _ => by simp [stdPiece]⟩ <;>
    rcases hlast with hl | hl <;> cases hWs : W1Odd (stripTrailing Digit.two w) <;> cases plus <;> l_unfold <;> simp only [hdq] <;>
      simp only [hA, hB'] <;> l_ring
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro i _
    refine ⟨(altParQ (stripTrailing Digit.two w)).1, (altParQ (stripTrailing Digit.two w)).2, hH, ?_, ?_, ?_, fun x _ _ => by simp⟩ <;>
    rcases hlast with hl | hl <;> cases hWs : W1Odd (stripTrailing Digit.two w) <;> cases plus <;> l_unfold <;> simp only [hdq] <;>
      simp only [hA, hB'] <;> l_ring

/-! ### The L-rotation at one level -/

/-- A paired piece is mapped into its partner. -/
theorem placed_map (c γ : Site) (pR p : Piece) (h : PairCond c γ pR p) :
    ∀ y ∈ pR.placed, mulI y + c ∈ p.placed := by
  obtain ⟨cr, γr, ⟨C, hC⟩, hoff, -⟩ := h
  intro y hy
  simp only [Piece.placed, Finset.mem_image] at hy ⊢
  obtain ⟨x, hx, rfl⟩ := hy
  refine ⟨mulI x + cr, (hC x hx).1, ?_⟩
  have e : mulI (x + pR.off) = mulI x + mulI pR.off := by simp [mulI]; abel
  rw [e, hoff]; abel

/-- **Overlaps transfer along a pairing.** -/
theorem overlap_transfer (c γ : Site) (psR ps : List Piece) (h : List.Forall₂ (PairCond c γ) psR ps) (i j : ℕ)
    (pR qR : Piece) (hi : psR[i]? = some pR) (hj : psR[j]? = some qR) (y : Site) (hy1 : y ∈ pR.placed)
    (hy2 : y ∈ qR.placed) :
    ∃ p q : Piece, ps[i]? = some p ∧ ps[j]? = some q ∧ mulI y + c ∈ p.placed ∧ mulI y + c ∈ q.placed := by
  have get : ∀ (m : ℕ) (r : Piece), psR[m]? = some r → ∃ p, ps[m]? = some p ∧ PairCond c γ r p := by
    intro m r hm
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hm
    have hlt' : m < ps.length := h.length_eq ▸ hlt
    exact ⟨ps[m], List.getElem?_eq_getElem hlt', h.get hlt hlt'⟩
  obtain ⟨p, hp, hpc⟩ := get i pR hi
  obtain ⟨q, hq, hqc⟩ := get j qR hj
  exact ⟨p, q, hp, hq, placed_map c γ pR p hpc y hy1, placed_map c γ qR q hqc y hy2⟩

end FLatticePaper.Tiles.LRotTransfer
