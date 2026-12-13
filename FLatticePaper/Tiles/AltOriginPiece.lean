import FLatticePaper.Tiles.JointRot

/-! # The origin piece of an alternate tile odometer

At a non-base word, each alternate tile odometer agrees, after subtracting its value at zero, with the piece placed at the origin
with zero affine factor. The piece can be an elongated L-correction.
-/

namespace FLatticePaper.Tiles.AltOriginPiece

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.SurgicalWeak
open FLatticePaper.Tiles.JointRot
open FLatticePaper.Tiles.SurgicalDict (offsetP0 offsetQ0)
open FLatticePaper.Tiles.SurgicalAlt (coeffOff coeffAffine altP0Coeff altQ0Coeff)

/-- A piece at zero with zero affine factor, on which the odometer agrees with the normalized piece. -/
def HasOriginPiece (o : PartialOdometer) (ps : List Piece) : Prop :=
  ∃ p ∈ ps, p.off = 0 ∧ p.aff = 0 ∧ p.exc = ∅ ∧ 0 ∈ p.odo.dom ∧
    ∀ x ∈ p.odo.dom, x ∈ o.dom ∧ o.val x - o.val 0 = p.odo.val x - p.odo.val 0

private theorem origin_piece_of_slope (o : PartialOdometer) (ps : List Piece) (ho : RespectsPieces o ps) (p : Piece)
    (hp : p ∈ ps) (hoff : p.off = 0) (haff : p.aff = 0) (hexc : p.exc = ∅) (hs : SlopeZero p.odo) :
    HasOriginPiece o ps := by
  obtain ⟨β, hβ⟩ := hs
  have hz : (0 : Site) ∈ p.odo.dom := (hβ 0 tileShape_one_zero).1
  obtain ⟨b, hb⟩ := ho.2 p hp
  have hplaced : ∀ x ∈ p.odo.dom, x ∈ p.placed := by
    intro x hx
    rw [mem_placed, hoff, sub_zero]
    exact hx
  have hval : ∀ x ∈ p.odo.dom, o.val x = p.odo.val x + b := by
    intro x hx
    have h := hb x (hplaced x hx) (by rw [hexc]; exact Set.notMem_empty x)
    simpa [hoff, haff, dotS] using h
  refine ⟨p, hp, hoff, haff, hexc, hz, fun x hx => ⟨?_, ?_⟩⟩
  · rw [ho.1]
    exact JointGlue.mem_pieceUnion.mpr ⟨p, hp, hplaced x hx⟩
  · rw [hval x hx, hval 0 hz]
    omega

private theorem alt_odd_origin (S : WeakData) (pO pE aO aE : Word → PartialOdometer)
    (lO : Word → Bool → Bool → PartialOdometer) (w : Word) (o : PartialOdometer)
    (ho : RespectsPieces o (tileAltOddPieces S pO pE aO aE lO w))
    (hP : SlopeZero (regOdo S pO pE (regsAt w).1 true))
    (hQ : SlopeZero (regOdo S pO pE (regsAt w).2 false)) :
    HasOriginPiece o (tileAltOddPieces S pO pE aO aE lO w) := by
  cases hW : W1Odd w
  · refine origin_piece_of_slope o _ ho ((tileAltOddPieces S pO pE aO aE lO w)[4]'(by simp [tileAltOddPieces]))
      (List.getElem_mem _) ?_ ?_ ?_ ?_ <;> first_piece
    exact hQ
  · refine origin_piece_of_slope o _ ho ((tileAltOddPieces S pO pE aO aE lO w)[0]'(by simp [tileAltOddPieces]))
      (List.getElem_mem _) ?_ ?_ ?_ ?_ <;> first_piece
    exact hP

private theorem alt_even_origin (S : WeakData) (pO pE aO aE : Word → PartialOdometer)
    (lE : Word → Bool → Bool → PartialOdometer) (w : Word) (o : PartialOdometer)
    (ho : RespectsPieces o (tileAltEvenPieces S pO pE aO aE lE w))
    (hP : SlopeZero (regOdo S pO pE (regsAt w).1 true))
    (hQ : SlopeZero (regOdo S pO pE (regsAt w).2 false))
    (hL : W1Odd w = false → w.getLast? = some Digit.three → SlopeZero (lE w.dropLast true true)) :
    HasOriginPiece o (tileAltEvenPieces S pO pE aO aE lE w) := by
  cases hW : W1Odd w
  · refine origin_piece_of_slope o _ ho ((tileAltEvenPieces S pO pE aO aE lE w)[0]'(by simp [tileAltEvenPieces]))
      (List.getElem_mem _) ?_ ?_ ?_ ?_ <;> first_piece
    by_cases hc : w.getLast? = some Digit.three
    · simp only [hc, ↓reduceIte]
      exact hL hW hc
    · simp only [hc, ↓reduceIte]
      exact hQ
  · refine origin_piece_of_slope o _ ho ((tileAltEvenPieces S pO pE aO aE lE w)[4]'(by simp [tileAltEvenPieces]))
      (List.getElem_mem _) ?_ ?_ ?_ ?_ <;> first_piece
    exact hP

/-- Each alternate child at a non-base word has a zero-affine piece at the origin, with agreement on the entire piece. -/
theorem alt_origin_pieces_of_family (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (hf : IsJointFamily D f)
    (w : Word) (hw : ¬ Standard.IsBase w) :
    HasOriginPiece (f w).aOdd
        (tileAltOddPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven)
          (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lOdd) w) ∧
      HasOriginPiece (f w).aEven
        (tileAltEvenPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven)
          (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lEven) w) := by
  have hB := baseSlopes_paper D hS hA
  have hs : ∀ u : Word, SlopeZero (f u).tOdd ∧ SlopeZero (f u).tEven ∧
      SlopeZero (f u).aOdd ∧ SlopeZero (f u).aEven := fun u =>
    family_slopes D f u.length (fun v _ => (hf v).1) hB u le_rfl
  obtain ⟨⟨u1, h1⟩, ⟨u2, h2⟩⟩ := regs_some w hw
  have l1 := JointInduction.regsAt_lt w u1 (Or.inl h1)
  have l2 := JointInduction.regsAt_lt w u2 (Or.inr h2)
  have hP : SlopeZero (regOdo D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) (regsAt w).1 true) := by
    rw [h1]
    show SlopeZero (below f w u1).tOdd
    rw [below_of_lt f w u1 l1]
    exact (hs u1).1
  have hQ : SlopeZero (regOdo D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) (regsAt w).2 false) := by
    rw [h2]
    show SlopeZero (below f w u2).tEven
    rw [below_of_lt f w u2 l2]
    exact (hs u2).2.1
  have hL : W1Odd w = false → w.getLast? = some Digit.three → SlopeZero ((below f w w.dropLast).lEven true true) := by
    intro hW hl
    have hw' : w = w.dropLast ++ [Digit.three] := (List.dropLast_append_getLast? _ hl).symm
    have hlen : w.dropLast.length < w.length := by
      rw [List.length_dropLast]
      have : w ≠ [] := fun h => by simp [h] at hl
      have := List.length_pos_of_ne_nil this
      omega
    rw [below_of_lt f w _ hlen]
    have hdef : EvenLDefined w.dropLast := by
      refine evenLDefined_of_mem _ ?_
      by_contra hc
      refine hw (Or.inr (Or.inl fun d hd => ?_))
      rw [hw'] at hd
      simp only [List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl
      · by_contra hne
        exact hc ⟨d, hd, hne⟩
      · rfl
    have hRL := ((hf w.dropLast).1.2.2.2.2 true true hdef).1
    have hW' : W1Odd w.dropLast = false := by
      have hph := phase_snoc_three w.dropLast
      rw [← hw'] at hph
      unfold W1Odd at hW ⊢
      rw [← hph]
      exact hW
    refine slope_evenL _ _ _ _ _ w.dropLast _ hRL hW' ?_
    cases h : (regsAt (stripTrailing Digit.three w.dropLast)).2 with
    | none => exact hB.2
    | some v =>
      have lv := JointInduction.regsAt_lt _ v (Or.inr h)
      have lp := stripTrailing_length_le Digit.three w.dropLast
      show SlopeZero (below f w.dropLast v).tEven
      rw [below_of_lt f w.dropLast v (by omega)]
      exact (hs v).2.1
  obtain ⟨_, _, hodd, heven⟩ := (hf w).1.2.2.1.2.1 hw
  exact ⟨alt_odd_origin _ _ _ _ _ _ w _ hodd hP hQ, alt_even_origin _ _ _ _ _ _ w _ heven hP hQ hL⟩

end FLatticePaper.Tiles.AltOriginPiece
