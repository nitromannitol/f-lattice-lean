import FLatticePaper.Tiles.WeakAltCentralContacts
import FLatticePaper.Tiles.TileHalfTurnGlue
import FLatticePaper.Tiles.TileHalfTurnStd
import FLatticePaper.Construction.QuarterTurnCorrection
import FLatticePaper.Tiles.AltGlueEven

/-! # Coherent half-turn constants for the even alternate six-copy family

The exact doubled constants determine the remaining parity comparison of the six half-turn intercepts. -/

namespace FLatticePaper.Tiles.WeakAltCoherentHalfTurn

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.ClosedPathAlt
open FLatticePaper.Tiles.ClosedPathSum (dot2)
open FLatticePaper.Tiles.StandardClause

/-- The correction at the odd parent's second vector in terms of its affine factor. -/
theorem twice_h0_texV2 (p : Fraction) :
    2 * h0 (texV2 p) = dotS (p.num, -p.den) (((1 : ℤ), (-1 : ℤ)) - texV2 p) := by
  have hp : ((texV2 p).1 + (texV2 p).2) % 2 = 0 := by
    simp only [texV2]
    omega
  have hc := four_mul_centeredQuarterTurnCorrection (texV2 p)
  rw [hp] at hc
  simp only [texV2, h0, dotS, Prod.fst_sub, Prod.snd_sub] at hc ⊢
  nlinarith

/-- The algebraic constant governing the two classes of half-turn intercepts vanishes in both phases. -/
theorem phase_intercept_obstruction_vanishes (w : Word) :
    dotS (affS w + JointFamily.aQ2 w) (shiftQ w) - dotS (affS w) (AltGlueOdd.Cq w) -
      2 * AltShiftValues.shiftQConstant w = 0 := by
  have hh := twice_h0_texV2 (parentsAt w).odd
  by_cases hph : phase w = 1
  · rw [AltShiftValues.shiftQConstant_odd_first w hph, (altEven_of w hph).2.2.2]
    simp only [affS, JointFamily.aQ2, offsetA, AltGlueOdd.Cq, texV1Even, texV2, dotS,
      Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hh ⊢
    nlinarith
  · rw [AltShiftValues.shiftQConstant_even_first w hph, (altEven_ef w hph).2.2.2]
    simp only [affS, JointFamily.aQ2, offsetA, AltGlueOdd.Cq, texV1Even, texV2, dotS,
      Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
      Prod.fst_sub, Prod.snd_sub] at hh ⊢
    nlinarith

/-- The difference of the two basic half-turn intercepts uses the prescribed doubled constants only. -/
theorem doubled_intercept_gap (Cq o0 o2 S a b D : Site) (κ : ℕ → ℤ) (k : ℤ)
    (hD : D = Cq + o0 + o2 + S)
    (h01 : κ 1 - κ 0 = k - dotS a (S + o0))
    (h23 : κ 3 - κ 2 = k - dotS a (S + o2)) :
    (dotS b Cq + 2 * dotS b (o0 + S) + 2 * dotS a D + 2 * (κ 2 - κ 1)) -
        (dotS b Cq + 2 * dotS b o0 + 2 * dotS (a + a) D + 2 * (κ 3 - κ 0)) =
      2 * (dotS (a + b) S - dotS a Cq - 2 * k) := by
  subst D
  simp only [dotS, Prod.fst_add, Prod.snd_add] at h01 h23 ⊢
  nlinarith

/-- Equalities at a contact and its reflected contact force the two half-turn intercepts to coincide. -/
theorem intercept_eq_of_two_contacts (F G F' G' : Site → ℤ) (D E z : Site) (M N : ℤ)
    (hF : 2 * (F' (D - z) - F z) = M - 2 * dotS E z)
    (hG : 2 * (G' (D - z) - G z) = N - 2 * dotS E z)
    (hcontact : F z = G z) (hreflected : F' (D - z) = G' (D - z)) : M = N := by
  linarith

/-- A common intercept for a reflected pair is fixed by applying the relation twice. -/
theorem intercept_eq_dot_centre (F G : Site → ℤ) (D E z : Site) (M : ℤ)
    (hF : 2 * (G (D - z) - F z) = M - 2 * dotS E z)
    (hG : 2 * (F (D - (D - z)) - G (D - z)) = M - 2 * dotS E (D - z)) :
    M = dotS E D := by
  rw [sub_sub_cancel] at hG
  simp only [dotS, Prod.fst_sub, Prod.snd_sub] at hF hG ⊢
  linarith

/-- The half-turn partner of a copy in the original offset order. -/
def turnIndex : ℕ → ℕ
  | 0 => 3
  | 1 => 2
  | 2 => 1
  | 3 => 0
  | 4 => 5
  | 5 => 4
  | i => i

/-- The original-order offset of a standard copy. -/
def placedOffset (w : Word) (i : ℕ) : Site :=
  if i < 4 then (altEvenD w).getD i 0 else (altEvenR w).getD (i - 4) 0

/-- The original-order affine factor of a standard copy. -/
def placedAffine (w : Word) (i : ℕ) : Site := (altEvenAff w).getD i 0

/-- The standard parent used by a copy. -/
def placedParent (P Q : PartialOdometer) (i : ℕ) : PartialOdometer := if i < 4 then Q else P

/-- The half-turn centre of the standard parent used by a copy. -/
def parentCentre (w : Word) (i : ℕ) : Site := if i < 4 then AltGlueOdd.Cq w else AltGlueOdd.Cp w

/-- The second affine factor of the standard parent used by a copy. -/
def parentSlope (w : Word) (i : ℕ) : Site := if i < 4 then aQ2 w else aP2 w

/-- The placed field with the exact closed-path constant. -/
def placedField (w : Word) (P Q : PartialOdometer) (κ : ℕ → ℤ) (i : ℕ) (z : Site) : ℤ :=
  placedAltEven w P.val Q.val (fun _ => 0) i z + κ i

/-- The constant in the half-turn relation of a placed field and its partner. -/
def intercept (w : Word) (κ : ℕ → ℤ) (i : ℕ) : ℤ :=
  dotS (parentSlope w i) (parentCentre w i) + 2 * dotS (parentSlope w i) (placedOffset w i) +
    2 * dotS (placedAffine w (turnIndex i)) (AltGlueEven.De w) + 2 * (κ (turnIndex i) - κ i)

private theorem turnIndex_lt (i : ℕ) (hi : i < 6) : turnIndex i < 6 := by
  interval_cases i <;> decide

/-- The six-copy pairing is an involution. -/
theorem turnIndex_involutive (i : ℕ) (hi : i < 6) : turnIndex (turnIndex i) = i := by
  interval_cases i <;> rfl

private theorem parent_turn (P Q : PartialOdometer) (i : ℕ) (hi : i < 6) :
    placedParent P Q (turnIndex i) = placedParent P Q i := by
  interval_cases i <;> rfl

/-- Reflected offsets agree with the actual parent half-turn centres. -/
theorem paired_offsets (w : Word) (i : ℕ) (hi : i < 6) :
    placedOffset w (turnIndex i) = AltGlueEven.De w - parentCentre w i - placedOffset w i := by
  have h03 : placedOffset w 3 = AltGlueEven.De w - AltGlueOdd.Cq w - placedOffset w 0 := by
    simpa [placedOffset, altEvenD, shiftQ, JointFamily.altOff, JointFamily.W1Odd,
      JointFamily.vP1, JointFamily.vP2, JointFamily.vQ1, JointFamily.vQ2, add_comm] using AltGlueEven.off_03e w
  have h12 : placedOffset w 2 = AltGlueEven.De w - AltGlueOdd.Cq w - placedOffset w 1 := by
    simpa [placedOffset, altEvenD, shiftQ, JointFamily.altOff, JointFamily.W1Odd,
      JointFamily.vP1, JointFamily.vP2, JointFamily.vQ1, JointFamily.vQ2, add_comm] using AltGlueEven.off_12e w
  have h45 : placedOffset w 5 = AltGlueEven.De w - AltGlueOdd.Cp w - placedOffset w 4 := by
    simpa [placedOffset, altEvenR, JointFamily.altOff, JointFamily.W1Odd,
      JointFamily.vP1, JointFamily.vP2, JointFamily.vQ1, JointFamily.vQ2] using AltGlueEven.off_45e w
  have h30 : placedOffset w 0 = AltGlueEven.De w - AltGlueOdd.Cq w - placedOffset w 3 := by rw [h03]; abel
  have h21 : placedOffset w 1 = AltGlueEven.De w - AltGlueOdd.Cq w - placedOffset w 2 := by rw [h12]; abel
  have h54 : placedOffset w 4 = AltGlueEven.De w - AltGlueOdd.Cp w - placedOffset w 5 := by rw [h45]; abel
  interval_cases i
  · simpa [turnIndex, parentCentre] using h03
  · simpa [turnIndex, parentCentre] using h12
  · simpa [turnIndex, parentCentre] using h21
  · simpa [turnIndex, parentCentre] using h30
  · simpa [turnIndex, parentCentre] using h45
  · simpa [turnIndex, parentCentre] using h54

/-- The paired affine factors sum to the child factor minus the parent's factor. -/
theorem paired_affines (w : Word) (i : ℕ) (hi : i < 6) :
    placedAffine w i + placedAffine w (turnIndex i) = altE w - parentSlope w i := by
  have h03 : placedAffine w 0 + placedAffine w 3 = altE w - aQ2 w := by
    simpa [placedAffine, altEvenAff, affS, JointFamily.altAff, JointFamily.W1Odd, aP2] using AltGlueEven.aff_03e w
  have h12 : placedAffine w 1 + placedAffine w 2 = altE w - aQ2 w := by
    simpa [placedAffine, altEvenAff, affS, JointFamily.altAff, JointFamily.W1Odd, aP2] using AltGlueEven.aff_12e w
  have h45 : placedAffine w 4 + placedAffine w 5 = altE w - aP2 w := by
    simpa [placedAffine, altEvenAff, JointFamily.altAff, JointFamily.W1Odd] using AltGlueEven.aff_45e w
  interval_cases i
  · simpa [turnIndex, parentSlope] using h03
  · simpa [turnIndex, parentSlope] using h12
  · simpa [turnIndex, parentSlope, add_comm] using h12
  · simpa [turnIndex, parentSlope, add_comm] using h03
  · simpa [turnIndex, parentSlope] using h45
  · simpa [turnIndex, parentSlope, add_comm] using h45

/-- The child centre equals the even parent centre plus both base offsets and the shift. -/
theorem centre_eq_parent_offsets (w : Word) :
    AltGlueEven.De w = AltGlueOdd.Cq w + placedOffset w 0 + placedOffset w 2 + shiftQ w := by
  have h := paired_offsets w 0 (by decide)
  have h3 : placedOffset w 3 = placedOffset w 2 + shiftQ w := by
    simp [placedOffset, altEvenD, add_comm]
  simp only [turnIndex, parentCentre, Nat.reduceLT, if_true] at h
  rw [h3] at h
  calc
    AltGlueEven.De w = AltGlueOdd.Cq w + (placedOffset w 0 + (placedOffset w 2 + shiftQ w)) := by
      rw [h]
      abel
    _ = _ := by abel

private theorem field_eq_piece (w : Word) (P Q : PartialOdometer) (κ : ℕ → ℤ)
    (i : ℕ) (hi : i < 6) (z : Site) :
    placedField w P Q κ i z = JointGlue.pieceVal
      (stdPiece (placedParent P Q i) (placedOffset w i) (placedAffine w i)) z + κ i := by
  interval_cases i <;> simp [placedField, placedAltEven, placedParent, placedOffset, placedAffine,
    JointGlue.pieceVal, stdPiece, dot2, dotS]

/-- Every placed field satisfies the explicit half-turn formula against its actual partner. -/
theorem paired_field_halfTurn (w : Word) (P Q : PartialOdometer) (κ : ℕ → ℤ)
    (hP : TileHalfTurnStd.RawHT P (AltGlueOdd.Cp w) (aP2 w))
    (hQ : TileHalfTurnStd.RawHT Q (AltGlueOdd.Cq w) (aQ2 w))
    (i : ℕ) (hi : i < 6) (z : Site)
    (hz : z - placedOffset w i ∈ (placedParent P Q i).dom) :
    (AltGlueEven.De w - z) - placedOffset w (turnIndex i) ∈ (placedParent P Q i).dom ∧
    2 * (placedField w P Q κ (turnIndex i) (AltGlueEven.De w - z) - placedField w P Q κ i z) =
      intercept w κ i - 2 * dotS (altE w) z := by
  have hri := turnIndex_lt i hi
  have hT : TileHalfTurnStd.RawHT (placedParent P Q i) (parentCentre w i) (parentSlope w i) := by
    unfold placedParent parentCentre parentSlope
    split_ifs <;> assumption
  have hy : z ∈ (stdPiece (placedParent P Q i) (placedOffset w i) (placedAffine w i)).placed := by
    rw [AltGlueHalfTurn.mem_placed_iff]
    exact hz
  obtain ⟨hm, hv⟩ := AltGlueHalfTurn.piece_halfTurn (placedParent P Q i) (parentCentre w i) (parentSlope w i)
    hT (AltGlueEven.De w) (placedOffset w i) (placedOffset w (turnIndex i))
    (placedAffine w i) (placedAffine w (turnIndex i)) (altE w) (paired_offsets w i hi) (paired_affines w i hi) z hy
  constructor
  · exact (AltGlueHalfTurn.mem_placed_iff _ _).1 hm
  · rw [field_eq_piece w P Q κ (turnIndex i) hri, field_eq_piece w P Q κ i hi, parent_turn P Q i hi]
    simp only [intercept, dotS, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hv ⊢
    linarith

private theorem offset_one (w : Word) : placedOffset w 1 = placedOffset w 0 + shiftQ w := by
  simp [placedOffset, altEvenD, add_comm]

private theorem affine_two_three (w : Word) :
    placedAffine w 2 = affS w ∧ placedAffine w 3 = affS w + affS w := by
  by_cases hph : phase w = 1
  · obtain ⟨-, -, hAf, -⟩ := altEven_of w hph
    simp [placedAffine, hAf, affS, offsetA]
  · obtain ⟨-, -, hAf, -⟩ := altEven_ef w hph
    simp [placedAffine, hAf, affS, offsetA]

/-- The `0,1` half-turn intercept gap is controlled by the explicit doubled constants. -/
theorem field_intercept_gap (w : Word) (κ : ℕ → ℤ)
    (h01 : κ 1 - κ 0 = AltShiftValues.shiftQConstant w - dotS (affS w) (shiftQ w + placedOffset w 0))
    (h23 : κ 3 - κ 2 = AltShiftValues.shiftQConstant w - dotS (affS w) (shiftQ w + placedOffset w 2)) :
    intercept w κ 1 - intercept w κ 0 =
      2 * (dotS (affS w + aQ2 w) (shiftQ w) - dotS (affS w) (AltGlueOdd.Cq w) -
        2 * AltShiftValues.shiftQConstant w) := by
  obtain ⟨ha2, ha3⟩ := affine_two_three w
  have h := doubled_intercept_gap (AltGlueOdd.Cq w) (placedOffset w 0) (placedOffset w 2) (shiftQ w)
    (affS w) (aQ2 w) (AltGlueEven.De w) κ (AltShiftValues.shiftQConstant w)
    (centre_eq_parent_offsets w) h01 h23
  simpa [intercept, turnIndex, parentSlope, parentCentre, offset_one, ha2, ha3, affS, aP2] using h

/-- The two parity classes have the same basic half-turn intercept, without a doubled-overlap point. -/
theorem basic_intercepts_equal (w : Word) (κ : ℕ → ℤ)
    (h01 : κ 1 - κ 0 = AltShiftValues.shiftQConstant w - dotS (affS w) (shiftQ w + placedOffset w 0))
    (h23 : κ 3 - κ 2 = AltShiftValues.shiftQConstant w - dotS (affS w) (shiftQ w + placedOffset w 2)) :
    intercept w κ 1 = intercept w κ 0 := by
  have h := field_intercept_gap w κ h01 h23
  rw [phase_intercept_obstruction_vanishes] at h
  omega

/-- A mixed contact and its reflected contact, with membership in the two standard parent copies. -/
def MatchedContact (w : Word) (P Q : PartialOdometer) (κ : ℕ → ℤ) (i j : ℕ) (z : Site) : Prop :=
  z - placedOffset w i ∈ (placedParent P Q i).dom ∧ z - placedOffset w j ∈ (placedParent P Q j).dom ∧
  placedField w P Q κ i z = placedField w P Q κ j z ∧
  placedField w P Q κ (turnIndex i) (AltGlueEven.De w - z) =
    placedField w P Q κ (turnIndex j) (AltGlueEven.De w - z)

/-- Two reflected mixed contacts propagate equality to all six half-turn intercepts. -/
theorem coherent_from_matched_contacts (w : Word) (P Q : PartialOdometer) (κ : ℕ → ℤ)
    (hP : TileHalfTurnStd.RawHT P (AltGlueOdd.Cp w) (aP2 w))
    (hQ : TileHalfTurnStd.RawHT Q (AltGlueOdd.Cq w) (aQ2 w))
    (h01 : κ 1 - κ 0 = AltShiftValues.shiftQConstant w - dotS (affS w) (shiftQ w + placedOffset w 0))
    (h23 : κ 3 - κ 2 = AltShiftValues.shiftQConstant w - dotS (affS w) (shiftQ w + placedOffset w 2))
    (z04 z24 : Site) (hc04 : MatchedContact w P Q κ 0 4 z04) (hc24 : MatchedContact w P Q κ 2 4 z24) :
    ∀ i < 6, ∀ z, z - placedOffset w i ∈ (placedParent P Q i).dom →
      (AltGlueEven.De w - z) - placedOffset w (turnIndex i) ∈ (placedParent P Q i).dom ∧
      2 * (placedField w P Q κ (turnIndex i) (AltGlueEven.De w - z) - placedField w P Q κ i z) =
        dotS (altE w) (AltGlueEven.De w) - 2 * dotS (altE w) z := by
  obtain ⟨hd0, hd4, he04, he35⟩ := hc04
  obtain ⟨hd2, hd4', he24, he15⟩ := hc24
  have h0 := paired_field_halfTurn w P Q κ hP hQ 0 (by decide) z04 hd0
  have h4 := paired_field_halfTurn w P Q κ hP hQ 4 (by decide) z04 hd4
  have h2 := paired_field_halfTurn w P Q κ hP hQ 2 (by decide) z24 hd2
  have h4' := paired_field_halfTurn w P Q κ hP hQ 4 (by decide) z24 hd4'
  have h3 := paired_field_halfTurn w P Q κ hP hQ 3 (by decide) (AltGlueEven.De w - z04)
    (by simpa [turnIndex, placedParent] using h0.1)
  have h5 := paired_field_halfTurn w P Q κ hP hQ 5 (by decide) (AltGlueEven.De w - z04)
    (by simpa [turnIndex, placedParent] using h4.1)
  have h1 := paired_field_halfTurn w P Q κ hP hQ 1 (by decide) (AltGlueEven.De w - z24)
    (by simpa [turnIndex, placedParent] using h2.1)
  have h5' := paired_field_halfTurn w P Q κ hP hQ 5 (by decide) (AltGlueEven.De w - z24)
    (by simpa [turnIndex, placedParent] using h4'.1)
  have hm04 : intercept w κ 0 = intercept w κ 4 := by
    exact intercept_eq_of_two_contacts _ _ _ _ _ _ _ _ _ h0.2 h4.2 he04 he35
  have hm24 : intercept w κ 2 = intercept w κ 4 := by
    exact intercept_eq_of_two_contacts _ _ _ _ _ _ _ _ _ h2.2 h4'.2 he24 he15
  have hm35 : intercept w κ 3 = intercept w κ 5 := by
    apply intercept_eq_of_two_contacts _ _ _ _ _ _ _ _ _ h3.2 h5.2
    · simpa [turnIndex] using he35
    · simpa [turnIndex] using he04
  have hm15 : intercept w κ 1 = intercept w κ 5 := by
    apply intercept_eq_of_two_contacts _ _ _ _ _ _ _ _ _ h1.2 h5'.2
    · simpa [turnIndex] using he15
    · simpa [turnIndex] using he24
  have hm10 := basic_intercepts_equal w κ h01 h23
  have hm30 : intercept w κ 3 = intercept w κ 0 := by omega
  have h3' := h3.2
  rw [hm30] at h3'
  have hM : intercept w κ 0 = dotS (altE w) (AltGlueEven.De w) := by
    exact intercept_eq_dot_centre _ _ _ _ _ _ h0.2 h3'
  have hall (i : ℕ) (hi : i < 6) : intercept w κ i = intercept w κ 0 := by
    interval_cases i
    · rfl
    · exact hm10
    · omega
    · exact hm30
    · omega
    · omega
  intro i hi z hz
  obtain ⟨hmem, hrel⟩ := paired_field_halfTurn w P Q κ hP hQ i hi z hz
  rw [hall i hi, hM] at hrel
  exact ⟨hmem, hrel⟩

/-- The marked subset of an original-order copy. -/
def markedCopy (w u1 u2 : Word) (i : ℕ) : Set Site :=
  ChildGlue.pieceSet (altEvenD w) (altEvenR w) (SiteInduction.marksEven u2) (SiteInduction.marksOdd u1) i

/-- A marked point lies in its placed standard parent. -/
theorem markedCopy_in_parent (w u1 u2 : Word) (P Q : PartialOdometer)
    (hPdom : P.dom = Standard.oddTile u1) (hQdom : Q.dom = Standard.evenTile u2)
    (i : ℕ) (z : Site) (hz : z ∈ markedCopy w u1 u2 i) :
    z - placedOffset w i ∈ (placedParent P Q i).dom := by
  have hlen : (altEvenD w).length = 4 := rfl
  unfold markedCopy ChildGlue.pieceSet at hz
  rw [hlen] at hz
  by_cases hi : i < 4
  · simp only [if_pos hi] at hz
    have hm := ClosedPathAssembly.sub_mem_of_shift (SiteInduction.marksEven u2) ((altEvenD w).getD i 0) z hz
    have ht := MarksIn.marksEven_sub u2 hm
    simpa [placedParent, placedOffset, hi, hQdom] using ht
  · simp only [if_neg hi] at hz
    have hm := ClosedPathAssembly.sub_mem_of_shift (SiteInduction.marksOdd u1) ((altEvenR w).getD (i - 4) 0) z hz
    have ht := MarksIn.marksOdd_sub u1 hm
    simpa [placedParent, placedOffset, hi, hPdom] using ht

/-- Marked mixed agreements at a contact and its reflected contact provide a matched contact. -/
theorem matchedContact_of_marks (w u1 u2 : Word) (P Q : PartialOdometer) (κ : ℕ → ℤ)
    (hPdom : P.dom = Standard.oddTile u1) (hQdom : Q.dom = Standard.evenTile u2)
    (hA : WeakAltCentralContacts.EvenAgreement w u1 u2 P Q κ)
    (i : ℕ) (hi : i = 0 ∨ i = 2) (z : Site)
    (hzi : z ∈ markedCopy w u1 u2 i) (hz4 : z ∈ markedCopy w u1 u2 4)
    (hri : AltGlueEven.De w - z ∈ markedCopy w u1 u2 (turnIndex i))
    (hr5 : AltGlueEven.De w - z ∈ markedCopy w u1 u2 5) :
    MatchedContact w P Q κ i 4 z := by
  have hi6 : i < 6 := by rcases hi with rfl | rfl <;> decide
  have hr6 := turnIndex_lt i hi6
  have hflags : ChildGlue.pieceFlag (altEvenD w) i ≠ ChildGlue.pieceFlag (altEvenD w) 4 := by
    rcases hi with rfl | rfl <;> simp [ChildGlue.pieceFlag, altEvenD]
  have hrflags : ChildGlue.pieceFlag (altEvenD w) (turnIndex i) ≠ ChildGlue.pieceFlag (altEvenD w) 5 := by
    rcases hi with rfl | rfl <;> simp [ChildGlue.pieceFlag, altEvenD, turnIndex]
  have h0 := hA.1 i 4 (by simpa [altEvenD, altEvenR] using hi6) (by simp [altEvenD, altEvenR]) hflags z hzi hz4
  have hr := hA.1 (turnIndex i) 5 (by simpa [altEvenD, altEvenR] using hr6)
    (by simp [altEvenD, altEvenR]) hrflags (AltGlueEven.De w - z) hri hr5
  refine ⟨markedCopy_in_parent w u1 u2 P Q hPdom hQdom i z hzi,
    markedCopy_in_parent w u1 u2 P Q hPdom hQdom 4 z hz4, ?_, ?_⟩
  · simpa [placedField] using h0
  · simpa [placedField, turnIndex] using hr

/-- Exact mixed marked agreement at the two contacts and their images gives a common half-turn. -/
theorem coherent_from_marked_contacts (w u1 u2 : Word) (P Q : PartialOdometer) (κ : ℕ → ℤ)
    (hPdom : P.dom = Standard.oddTile u1) (hQdom : Q.dom = Standard.evenTile u2)
    (hP : TileHalfTurnStd.RawHT P (AltGlueOdd.Cp w) (aP2 w))
    (hQ : TileHalfTurnStd.RawHT Q (AltGlueOdd.Cq w) (aQ2 w))
    (hA : WeakAltCentralContacts.EvenAgreement w u1 u2 P Q κ)
    (h01 : κ 1 - κ 0 = AltShiftValues.shiftQConstant w - dotS (affS w) (shiftQ w + placedOffset w 0))
    (h23 : κ 3 - κ 2 = AltShiftValues.shiftQConstant w - dotS (affS w) (shiftQ w + placedOffset w 2))
    (z04 z24 : Site)
    (m04 : z04 ∈ markedCopy w u1 u2 0 ∧ z04 ∈ markedCopy w u1 u2 4)
    (m24 : z24 ∈ markedCopy w u1 u2 2 ∧ z24 ∈ markedCopy w u1 u2 4)
    (m35 : AltGlueEven.De w - z04 ∈ markedCopy w u1 u2 3 ∧
      AltGlueEven.De w - z04 ∈ markedCopy w u1 u2 5)
    (m15 : AltGlueEven.De w - z24 ∈ markedCopy w u1 u2 1 ∧
      AltGlueEven.De w - z24 ∈ markedCopy w u1 u2 5) :
    ∀ i < 6, ∀ z, z - placedOffset w i ∈ (placedParent P Q i).dom →
      (AltGlueEven.De w - z) - placedOffset w (turnIndex i) ∈ (placedParent P Q i).dom ∧
      2 * (placedField w P Q κ (turnIndex i) (AltGlueEven.De w - z) - placedField w P Q κ i z) =
        dotS (altE w) (AltGlueEven.De w) - 2 * dotS (altE w) z := by
  apply coherent_from_matched_contacts w P Q κ hP hQ h01 h23 z04 z24
  · exact matchedContact_of_marks w u1 u2 P Q κ hPdom hQdom hA 0 (Or.inl rfl) z04 m04.1 m04.2 m35.1 m35.2
  · exact matchedContact_of_marks w u1 u2 P Q κ hPdom hQdom hA 2 (Or.inr rfl) z24 m24.1 m24.2 m15.1 m15.2

/-- In the even-first phase the two marked mixed contacts reflect to the other two marked mixed contacts. -/
theorem reflected_contact_coordinates_even_first (w : Word) (hph : phase w ≠ 1) :
    let A := texV1Odd (parentsAt w).odd
    let B := texV2 (parentsAt w).odd
    let U := texV1Even (parentsAt w).even
    let V := texV2 (parentsAt w).even
    AltGlueEven.De w - U = B - U + V + (A + B + ClosedPathSum.e₁ - ClosedPathSum.e₂) ∧
    AltGlueEven.De w - (U + (A + B - ClosedPathSum.e₂)) = B - U + V + ClosedPathSum.e₁ := by
  dsimp only
  constructor <;> ext <;>
    simp [AltGlueEven.De, JointFamily.W1Odd, AltPieces.centreEven, hph, texV1Odd, texV1Even, texV2,
      ClosedPathSum.e₁, ClosedPathSum.e₂] <;> ring

/-- In the odd-first phase the two marked mixed contacts reflect to the other two marked mixed contacts. -/
theorem reflected_contact_coordinates_odd_first (w : Word) (hph : phase w = 1) :
    let A := texV1Odd (parentsAt w).odd
    let B := texV2 (parentsAt w).odd
    let U := texV1Even (parentsAt w).even
    let V := texV2 (parentsAt w).even
    AltGlueEven.De w - A = B + U + U + V + (B + ClosedPathSum.e₁ - ClosedPathSum.e₂) ∧
    AltGlueEven.De w - (B + ClosedPathSum.e₁) = B + U + U + V + (A - ClosedPathSum.e₂) := by
  dsimp only
  constructor <;> ext <;>
    simp [AltGlueEven.De, JointFamily.W1Odd, AltPieces.centreEven, hph, texV1Odd, texV1Even, texV2,
      ClosedPathSum.e₁, ClosedPathSum.e₂] <;> ring

/-- Both phases provide the two mixed marked contacts and their half-turn images. -/
theorem exists_reflected_marked_contacts (w u1 u2 : Word)
    (hp : (parentsAt w).odd = fracOdd u1) (hq : (parentsAt w).even = fracEven u2) :
    ∃ z04 z24 : Site,
      (z04 ∈ markedCopy w u1 u2 0 ∧ z04 ∈ markedCopy w u1 u2 4) ∧
      (z24 ∈ markedCopy w u1 u2 2 ∧ z24 ∈ markedCopy w u1 u2 4) ∧
      (AltGlueEven.De w - z04 ∈ markedCopy w u1 u2 3 ∧
        AltGlueEven.De w - z04 ∈ markedCopy w u1 u2 5) ∧
      (AltGlueEven.De w - z24 ∈ markedCopy w u1 u2 1 ∧
        AltGlueEven.De w - z24 ∈ markedCopy w u1 u2 5) := by
  by_cases hph : phase w = 1
  · obtain ⟨hD, hR, -, hSh⟩ := altEven_of w hph
    obtain ⟨-, -, cPA', cPA, cPB1, cPB1', -, -⟩ := ClosedPathContacts.corner_marks_odd u1
    obtain ⟨cQ0, cQ1, -, -, -, -, cQD, cQD'⟩ := ClosedPathContacts.corner_marks_even u2
    rw [← hp] at cPA' cPA cPB1 cPB1'
    rw [← hq] at cQD cQD'
    let A := texV1Odd (parentsAt w).odd
    let B := texV2 (parentsAt w).odd
    let U := texV1Even (parentsAt w).even
    let V := texV2 (parentsAt w).even
    let S := shiftQ w
    have hm0 : markedCopy w u1 u2 0 = SiteInduction.shiftS (SiteInduction.marksEven u2) A := by
      simp [markedCopy, ChildGlue.pieceSet, hD, A]
    have hm1 : markedCopy w u1 u2 1 = SiteInduction.shiftS (SiteInduction.marksEven u2) (S + A) := by
      simp [markedCopy, ChildGlue.pieceSet, hD, A, S]
    have hm2 : markedCopy w u1 u2 2 = SiteInduction.shiftS (SiteInduction.marksEven u2) B := by
      simp [markedCopy, ChildGlue.pieceSet, hD, B]
    have hm3 : markedCopy w u1 u2 3 = SiteInduction.shiftS (SiteInduction.marksEven u2) (S + B) := by
      simp [markedCopy, ChildGlue.pieceSet, hD, B, S]
    have hm4 : markedCopy w u1 u2 4 = SiteInduction.shiftS (SiteInduction.marksOdd u1) 0 := by
      simp [markedCopy, ChildGlue.pieceSet, hD, hR]
    have hm5 : markedCopy w u1 u2 5 = SiteInduction.shiftS (SiteInduction.marksOdd u1) (B + U + U + V) := by
      simp [markedCopy, ChildGlue.pieceSet, hD, hR, B, U, V]
    refine ⟨A, B + ClosedPathSum.e₁, ?_, ?_, ?_, ?_⟩
    · rw [hm0, hm4]
      exact ⟨ClosedPathAssembly.mem_shift _ _ _ 0 cQ0 (by abel), ClosedPathAssembly.mem_shift _ _ _ A cPA (by abel)⟩
    · rw [hm2, hm4]
      exact ⟨ClosedPathAssembly.mem_shift _ _ _ ClosedPathSum.e₁ cQ1 (by abel),
        ClosedPathAssembly.mem_shift _ _ _ (B + ClosedPathSum.e₁) cPB1 (by abel)⟩
    · rw [(reflected_contact_coordinates_odd_first w hph).1, hm3, hm5]
      exact ⟨ClosedPathAssembly.mem_shift _ _ _ (U + V + ClosedPathSum.e₁ - ClosedPathSum.e₂) cQD (by dsimp [S]; rw [hSh]; abel),
        ClosedPathAssembly.mem_shift _ _ _ (B + ClosedPathSum.e₁ - ClosedPathSum.e₂) cPB1' (by abel)⟩
    · rw [(reflected_contact_coordinates_odd_first w hph).2, hm1, hm5]
      exact ⟨ClosedPathAssembly.mem_shift _ _ _ (U + V - ClosedPathSum.e₂) cQD' (by dsimp [S]; rw [hSh]; abel),
        ClosedPathAssembly.mem_shift _ _ _ (A - ClosedPathSum.e₂) cPA' (by abel)⟩
  · obtain ⟨hD, hR, -, hSh⟩ := altEven_ef w hph
    obtain ⟨cP0, cP1, -, -, -, -, cPD, cPD'⟩ := ClosedPathContacts.corner_marks_odd u1
    obtain ⟨-, -, cQU', cQU, cQV1, cQV1', -, -⟩ := ClosedPathContacts.corner_marks_even u2
    rw [← hp] at cPD cPD'
    rw [← hq] at cQU' cQU cQV1 cQV1'
    let A := texV1Odd (parentsAt w).odd
    let B := texV2 (parentsAt w).odd
    let U := texV1Even (parentsAt w).even
    let V := texV2 (parentsAt w).even
    let S := shiftQ w
    have hm0 : markedCopy w u1 u2 0 = SiteInduction.shiftS (SiteInduction.marksEven u2) 0 := by
      simp [markedCopy, ChildGlue.pieceSet, hD]
    have hm1 : markedCopy w u1 u2 1 = SiteInduction.shiftS (SiteInduction.marksEven u2) (S + 0) := by
      simp [markedCopy, ChildGlue.pieceSet, hD, S]
    have hm2 : markedCopy w u1 u2 2 = SiteInduction.shiftS (SiteInduction.marksEven u2) (A + B) := by
      simp [markedCopy, ChildGlue.pieceSet, hD, A, B]
    have hm3 : markedCopy w u1 u2 3 = SiteInduction.shiftS (SiteInduction.marksEven u2) (S + (A + B)) := by
      simp [markedCopy, ChildGlue.pieceSet, hD, A, B, S]
    have hm4 : markedCopy w u1 u2 4 = SiteInduction.shiftS (SiteInduction.marksOdd u1) U := by
      simp [markedCopy, ChildGlue.pieceSet, hD, hR, U]
    have hm5 : markedCopy w u1 u2 5 = SiteInduction.shiftS (SiteInduction.marksOdd u1) (B - U + V) := by
      simp [markedCopy, ChildGlue.pieceSet, hD, hR, B, U, V]
    refine ⟨U, U + (A + B - ClosedPathSum.e₂), ?_, ?_, ?_, ?_⟩
    · rw [hm0, hm4]
      exact ⟨ClosedPathAssembly.mem_shift _ _ _ U cQU (by abel), ClosedPathAssembly.mem_shift _ _ _ 0 cP0 (by abel)⟩
    · rw [hm2, hm4]
      exact ⟨ClosedPathAssembly.mem_shift _ _ _ (U - ClosedPathSum.e₂) cQU' (by abel),
        ClosedPathAssembly.mem_shift _ _ _ (A + B - ClosedPathSum.e₂) cPD' (by abel)⟩
    · rw [(reflected_contact_coordinates_even_first w hph).1, hm3, hm5]
      exact ⟨ClosedPathAssembly.mem_shift _ _ _ (V + ClosedPathSum.e₁ - ClosedPathSum.e₂) cQV1' (by dsimp [S]; rw [hSh]; abel),
        ClosedPathAssembly.mem_shift _ _ _ (A + B + ClosedPathSum.e₁ - ClosedPathSum.e₂) cPD (by abel)⟩
    · rw [(reflected_contact_coordinates_even_first w hph).2, hm1, hm5]
      exact ⟨ClosedPathAssembly.mem_shift _ _ _ (V + ClosedPathSum.e₁) cQV1 (by dsimp [S]; rw [hSh]; abel),
        ClosedPathAssembly.mem_shift _ _ _ ClosedPathSum.e₁ cP1 (by abel)⟩

/-- Exact closed-path agreement and standard parent half-turns give one half-turn for all six placed fields. -/
theorem coherent_from_exact_agreement (w u1 u2 : Word) (P Q : PartialOdometer) (κ : ℕ → ℤ)
    (hp : (parentsAt w).odd = fracOdd u1) (hq : (parentsAt w).even = fracEven u2)
    (hPdom : P.dom = Standard.oddTile u1) (hQdom : Q.dom = Standard.evenTile u2)
    (hP : TileHalfTurnStd.RawHT P (AltGlueOdd.Cp w) (aP2 w))
    (hQ : TileHalfTurnStd.RawHT Q (AltGlueOdd.Cq w) (aQ2 w))
    (hA : WeakAltCentralContacts.EvenAgreement w u1 u2 P Q κ)
    (h01 : κ 1 - κ 0 = AltShiftValues.shiftQConstant w - dotS (affS w) (shiftQ w + placedOffset w 0))
    (h23 : κ 3 - κ 2 = AltShiftValues.shiftQConstant w - dotS (affS w) (shiftQ w + placedOffset w 2)) :
    ∀ i < 6, ∀ z, z - placedOffset w i ∈ (placedParent P Q i).dom →
      (AltGlueEven.De w - z) - placedOffset w (turnIndex i) ∈ (placedParent P Q i).dom ∧
      2 * (placedField w P Q κ (turnIndex i) (AltGlueEven.De w - z) - placedField w P Q κ i z) =
        dotS (altE w) (AltGlueEven.De w) - 2 * dotS (altE w) z := by
  obtain ⟨z04, z24, m04, m24, m35, m15⟩ := exists_reflected_marked_contacts w u1 u2 hp hq
  exact coherent_from_marked_contacts w u1 u2 P Q κ hPdom hQdom hP hQ hA h01 h23 z04 z24 m04 m24 m35 m15

/-- A common half-turn transports an equality or an inequality between placed fields to their reflected partners. -/
theorem reflected_comparison_of_common_halfTurn (F G F' G' : Site → ℤ) (D E z : Site)
    (hF : 2 * (F' (D - z) - F z) = dotS E D - 2 * dotS E z)
    (hG : 2 * (G' (D - z) - G z) = dotS E D - 2 * dotS E z) :
    (F z = G z → F' (D - z) = G' (D - z)) ∧
      (F z ≤ G z → F' (D - z) ≤ G' (D - z)) := by
  constructor <;> intro h <;> linarith

end FLatticePaper.Tiles.WeakAltCoherentHalfTurn
