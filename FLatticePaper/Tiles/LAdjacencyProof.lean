import FLatticePaper.Tiles.LAdjacencyDirect

/-! # The adjacency of the L pieces

Each pair of L pieces that is not an edge of the chain and triangle is separated directly in one parity
(`LAdjacencyDirect.lo_direct`, `LAdjacencyDirect.le_direct`). The other parity follows by the rotation, which pairs the pieces
of the even L-correction of `w` with those of the odd L-correction of `swapW w` and maps paired pieces that meet to paired pieces
that meet (`LRotTransfer.overlap_transfer`). The rotations of the register odometers come from the family (`evenL_pairing_fam`,
`oddL_pairing_fam`). -/

namespace FLatticePaper.Tiles.LAdjacencyProof

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.JointGlue FLatticePaper.Tiles.JointRot
open FLatticePaper.Tiles.JointInduction (GoodBelow)
open FLatticePaper.Tiles.Standard (swapW IsBase)
open FLatticePaper.Tiles.SurgicalWeak (regsAt regRun regStep regOdo WeakData)

set_option maxHeartbeats 400000 in
/-- The pairing of the even L-correction of `w` with the odd L-correction of `swapW w`, for the family. -/
theorem evenL_pairing_fam (D : JointData) (hS0 : D.S = WeakStepPaper.paperS)
    (hA0 : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (w : Word) (hgood : GoodBelow D f w.length)
    (hdef : EvenLDefined w) (hpre0 : ¬ IsBase (stripTrailing Digit.three w)) (plus elong : Bool) :
    List.Forall₂ (PairCond (texV1Even ((parentsAt w).current .even) - ((0 : ℤ), (1 : ℤ))) 0)
      (oddLPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) (fun u => (below f w u).aOdd)
        (fun u => (below f w u).aEven) (swapW w) (plus != W1Odd w) elong)
      (evenLPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) (fun u => (below f w u).aOdd)
        (fun u => (below f w u).aEven) w plus elong) := by
  have hd := LTriangle.not_all _ hpre0 Digit.two (Or.inr rfl)
  have hsp : ¬ (stripTrailing Digit.three w ≠ [] ∧ ∀ d ∈ stripTrailing Digit.three w, d = Digit.two) :=
    fun h => hpre0 (Or.inr (Or.inr h.2))
  obtain ⟨v, s, k, hs, hwv⟩ := hdef
  have hwl : 1 ≤ w.length := by rw [hwv]; simp; omega
  have hsl := family_slopes D f (w.length - 1) (fun u hu => (hgood u (by omega)).1) (baseSlopes_paper D hS0 hA0)
  have hpre : stripTrailing Digit.three w = v ++ [s] := by rw [hwv]; exact strip_of_defined _ _ hs v k
  have hlen : (v ++ [s]).length ≤ w.length := by
    rw [← hpre]; exact stripTrailing_length_le _ _
  have hvlen : v.length < w.length := by simp at hlen; omega
  have hlast : (stripTrailing Digit.three w).getLast? = some Digit.one ∨
      (stripTrailing Digit.three w).getLast? = some Digit.two := by
    rw [hpre]; cases s <;> simp_all
  have hr1 : (regsAt (stripTrailing Digit.three w)).1 = some v := by
    rw [hpre, regsAt_append_singleton]; cases s <;> simp_all [regStep]
  obtain ⟨u2, hr2⟩ : ∃ u2, (regsAt (stripTrailing Digit.three w)).2 = some u2 := by
    cases h : (regsAt (stripTrailing Digit.three w)).2 with
    | none => exact absurd ⟨by rw [hpre]; simp, (regs_none _).2 h⟩ hsp
    | some u2 => exact ⟨u2, rfl⟩
  have l2 := FLatticePaper.Tiles.JointInduction.regsAt_lt _ u2 (Or.inr hr2)
  have l2' : u2.length < w.length := by have := stripTrailing_length_le Digit.three w; omega
  obtain ⟨pr1, pr2⟩ := parents_of_regs (stripTrailing Digit.three w)
  have J1 := (hgood v hvlen).2.2.2.1
  have J2 := (hgood u2 l2').2.2.2.1
  have hS : RawRot (regOdo D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven)
      (regsAt (stripTrailing Digit.three w)).1 true) (regOdo D.S (fun u => (below f w u).tOdd)
      (fun u => (below f w u).tEven) (regsAt (swapW (stripTrailing Digit.three w))).2 false)
      (vP1 (stripTrailing Digit.three w) - ((0 : ℤ), (1 : ℤ))) 0 := by
    rw [regsAt_swapW, hr1]
    show RawRot (below f w v).tOdd (below f w (swapW v)).tEven _ _
    rw [below_of_lt f w v hvlen, below_of_lt f w (swapW v) (by rw [length_swapW]; exact hvlen)]
    have h := J1.1
    rw [pr1 v hr1] at h
    exact rawRot_of_tileRotation_slopes _ _ _ h (hsl v (by omega)).1 (hsl (swapW v) (by rw [length_swapW]; omega)).2.1
  have hBr : RawRot (regOdo D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven)
      (regsAt (stripTrailing Digit.three w)).2 false) (regOdo D.S (fun u => (below f w u).tOdd)
      (fun u => (below f w u).tEven) (regsAt (swapW (stripTrailing Digit.three w))).1 true)
      (vQ1 (stripTrailing Digit.three w) - ((0 : ℤ), (1 : ℤ))) 0 := by
    rw [regsAt_swapW, hr2]
    show RawRot (below f w u2).tEven (below f w (swapW u2)).tOdd _ _
    rw [below_of_lt f w u2 l2', below_of_lt f w (swapW u2) (by rw [length_swapW]; exact l2')]
    have h := J2.2.1
    rw [pr2 u2 hr2] at h
    exact rawRot_of_tileRotation_slopes _ _ _ h (hsl u2 (by omega)).2.1 (hsl (swapW u2) (by rw [length_swapW]; omega)).1
  have hH : RawRot (regOdo D.S (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven)
      (regsAt (stripTrailing Digit.three w)).1 true) (regOdo D.S (fun u => (below f w u).aOdd)
      (fun u => (below f w u).aEven) (regsAt (swapW (stripTrailing Digit.three w))).2 false)
      (altParP (stripTrailing Digit.three w)).1 (altParP (stripTrailing Digit.three w)).2 := by
    rw [regsAt_swapW, hr1]
    show RawRot (below f w v).aOdd (below f w (swapW v)).aEven _ _
    rw [below_of_lt f w v hvlen, below_of_lt f w (swapW v) (by rw [length_swapW]; exact hvlen)]
    have h := J1.2.2.1
    have hcf := altCf_odd_reg v s (by cases s <;> simp_all)
    rw [← hpre] at hcf
    rw [hcf] at h
    exact rawRot_of_altRotation_slopes _ _ _ _ h (hsl v (by omega)).2.2.1
      (hsl (swapW v) (by rw [length_swapW]; omega)).2.2.2
  exact LRotTransfer.evenL_pairing D.S _ _ _ _ w plus elong hd hlast hS hBr hH

set_option maxHeartbeats 400000 in
/-- The pairing of the odd L-correction of `w` with the even L-correction of `swapW w`, for the family. -/
theorem oddL_pairing_fam (D : JointData) (hS0 : D.S = WeakStepPaper.paperS)
    (hA0 : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (w : Word) (hgood : GoodBelow D f w.length)
    (hdef : OddLDefined w) (hpre0 : ¬ IsBase (stripTrailing Digit.two w)) (plus elong : Bool) :
    List.Forall₂ (PairCond (texV1Odd ((parentsAt w).current .odd) - ((0 : ℤ), (1 : ℤ))) 0)
      (evenLPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) (fun u => (below f w u).aOdd)
        (fun u => (below f w u).aEven) (swapW w) (plus == W1Odd w) elong)
      (oddLPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) (fun u => (below f w u).aOdd)
        (fun u => (below f w u).aEven) w plus elong) := by
  have hd := LTriangle.not_all _ hpre0 Digit.three (Or.inl rfl)
  have hsp : ¬ (stripTrailing Digit.two w ≠ [] ∧ ∀ d ∈ stripTrailing Digit.two w, d = Digit.three) :=
    fun h => hpre0 (Or.inr (Or.inl h.2))
  obtain ⟨v, s, k, hs, hwv⟩ := hdef
  have hwl : 1 ≤ w.length := by rw [hwv]; simp; omega
  have hsl := family_slopes D f (w.length - 1) (fun u hu => (hgood u (by omega)).1) (baseSlopes_paper D hS0 hA0)
  have hpre : stripTrailing Digit.two w = v ++ [s] := by rw [hwv]; exact strip_of_defined _ _ hs v k
  have hlen : (v ++ [s]).length ≤ w.length := by
    rw [← hpre]; exact stripTrailing_length_le _ _
  have hvlen : v.length < w.length := by simp at hlen; omega
  have hlast : (stripTrailing Digit.two w).getLast? = some Digit.one ∨
      (stripTrailing Digit.two w).getLast? = some Digit.three := by
    rw [hpre]; cases s <;> simp_all
  have hr2 : (regsAt (stripTrailing Digit.two w)).2 = some v := by
    rw [hpre, regsAt_append_singleton]; cases s <;> simp_all [regStep]
  obtain ⟨u1, hr1⟩ : ∃ u1, (regsAt (stripTrailing Digit.two w)).1 = some u1 := by
    cases h : (regsAt (stripTrailing Digit.two w)).1 with
    | none => exact absurd ⟨by rw [hpre]; simp, (regs_none _).1 h⟩ hsp
    | some u1 => exact ⟨u1, rfl⟩
  have l1 := FLatticePaper.Tiles.JointInduction.regsAt_lt _ u1 (Or.inl hr1)
  have l1' : u1.length < w.length := by have := stripTrailing_length_le Digit.two w; omega
  obtain ⟨pr1, pr2⟩ := parents_of_regs (stripTrailing Digit.two w)
  have J1 := (hgood u1 l1').2.2.2.1
  have J2 := (hgood v hvlen).2.2.2.1
  have hS : RawRot (regOdo D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven)
      (regsAt (stripTrailing Digit.two w)).2 false) (regOdo D.S (fun u => (below f w u).tOdd)
      (fun u => (below f w u).tEven) (regsAt (swapW (stripTrailing Digit.two w))).1 true)
      (vQ1 (stripTrailing Digit.two w) - ((0 : ℤ), (1 : ℤ))) 0 := by
    rw [regsAt_swapW, hr2]
    show RawRot (below f w v).tEven (below f w (swapW v)).tOdd _ _
    rw [below_of_lt f w v hvlen, below_of_lt f w (swapW v) (by rw [length_swapW]; exact hvlen)]
    have h := J2.2.1
    rw [pr2 v hr2] at h
    exact rawRot_of_tileRotation_slopes _ _ _ h (hsl v (by omega)).2.1 (hsl (swapW v) (by rw [length_swapW]; omega)).1
  have hBr : RawRot (regOdo D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven)
      (regsAt (stripTrailing Digit.two w)).1 true) (regOdo D.S (fun u => (below f w u).tOdd)
      (fun u => (below f w u).tEven) (regsAt (swapW (stripTrailing Digit.two w))).2 false)
      (vP1 (stripTrailing Digit.two w) - ((0 : ℤ), (1 : ℤ))) 0 := by
    rw [regsAt_swapW, hr1]
    show RawRot (below f w u1).tOdd (below f w (swapW u1)).tEven _ _
    rw [below_of_lt f w u1 l1', below_of_lt f w (swapW u1) (by rw [length_swapW]; exact l1')]
    have h := J1.1
    rw [pr1 u1 hr1] at h
    exact rawRot_of_tileRotation_slopes _ _ _ h (hsl u1 (by omega)).1 (hsl (swapW u1) (by rw [length_swapW]; omega)).2.1
  have hH : RawRot (regOdo D.S (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven)
      (regsAt (stripTrailing Digit.two w)).2 false) (regOdo D.S (fun u => (below f w u).aOdd)
      (fun u => (below f w u).aEven) (regsAt (swapW (stripTrailing Digit.two w))).1 true)
      (altParQ (stripTrailing Digit.two w)).1 (altParQ (stripTrailing Digit.two w)).2 := by
    rw [regsAt_swapW, hr2]
    show RawRot (below f w v).aEven (below f w (swapW v)).aOdd _ _
    rw [below_of_lt f w v hvlen, below_of_lt f w (swapW v) (by rw [length_swapW]; exact hvlen)]
    have h := J2.2.2.2
    have hcf := altCf_even_reg v s (by cases s <;> simp_all)
    rw [← hpre] at hcf
    rw [hcf] at h
    exact rawRot_of_altRotation_slopes _ _ _ _ h (hsl v (by omega)).2.2.2
      (hsl (swapW v) (by rw [length_swapW]; omega)).2.2.1
  exact LRotTransfer.oddL_pairing D.S _ _ _ _ w plus elong hd hlast hS hBr hH

theorem bne_bne (a b : Bool) : ((a != b) != b) = a := by cases a <;> cases b <;> rfl

theorem beq_beq (a b : Bool) : ((a == b) == b) = a := by cases a <;> cases b <;> rfl

set_option maxHeartbeats 400000 in
/-- **The adjacency of the L pieces** (`LAdjacency.LAdjacencyInput`), from the heads at the prefixes `2^j 1`. -/
theorem lAdjacency_of (D : JointData) (hbh : LAdjacency.LAdjacencyBaseHeadsInput D) : LAdjacency.LAdjacencyInput D := by
  intro hS hA hAB f w hg plus elong
  have hk2 := swapW_strip_two w
  have hk3 := swapW_strip_three w
  have hgs : GoodBelow D f (swapW w).length := by rw [length_swapW]; exact hg
  have hbs : below f (swapW w) = below f w := below_swapW f w
  have hWs := W1Odd_swapW w
  refine ⟨fun hdef hpre i j p q hij hp hq x hx1 hx2 => ?_, fun hdef hpre i j p q hij hp hq x hx1 hx2 => ?_⟩
  · -- the odd L-correction
    by_contra hne
    unfold LAgree.LEdge at hne
    rcases Nat.lt_or_ge i (trailingCount Digit.two w) with hik | hik
    · exact LAdjacencyDirect.lo_direct D hS hA hAB f w hg plus elong hpre i j p q hik (by omega) hij hp hq x hx1 hx2
    · have hdefE : EvenLDefined (swapW w) := evenLDefined_swapW hdef
      have hpreE : ¬ IsBase (stripTrailing Digit.three (swapW w)) := by
        rw [hk2.1]
        intro hb
        have := isBase_swapW hb
        rw [swapW_swapW'] at this
        exact hpre this
      have hpair := evenL_pairing_fam D hS hA f (swapW w) hgs hdefE hpreE (plus != W1Odd w) elong
      rw [swapW_swapW', hWs, bne_bne, hbs] at hpair
      obtain ⟨p', q', hp', hq', hy1, hy2⟩ := LRotTransfer.overlap_transfer _ _ _ _ hpair i j p q hp hq x hx1 hx2
      exact LAdjacencyDirect.le_direct D hS hA hAB hbh f (swapW w) hgs (plus != W1Odd w) elong hdefE hpreE i j p' q'
        (by rw [hk2.2]; omega) (by omega) (by rw [hk2.2]; omega) (by simp only [LStepAssembly.evenPs, hbs]; exact hp')
        (by simp only [LStepAssembly.evenPs, hbs]; exact hq') _ hy1 hy2
  · -- the even L-correction
    by_contra hne
    unfold LAgree.LEdge at hne
    rcases Nat.lt_or_ge i (trailingCount Digit.three w) with hik | hik
    · have hdefO : OddLDefined (swapW w) := oddLDefined_swapW hdef
      have hpreO : ¬ IsBase (stripTrailing Digit.two (swapW w)) := by
        rw [hk3.1]
        intro hb
        have := isBase_swapW hb
        rw [swapW_swapW'] at this
        exact hpre this
      have hpair := oddL_pairing_fam D hS hA f (swapW w) hgs hdefO hpreO (plus == W1Odd w) elong
      rw [swapW_swapW', hWs, beq_beq, hbs] at hpair
      obtain ⟨p', q', hp', hq', hy1, hy2⟩ := LRotTransfer.overlap_transfer _ _ _ _ hpair i j p q hp hq x hx1 hx2
      exact LAdjacencyDirect.lo_direct D hS hA hAB f (swapW w) hgs (plus == W1Odd w) elong hpreO i j p' q'
        (by rw [hk3.2]; exact hik) (by rw [hk3.2]; omega) hij (by simp only [LStepAssembly.oddPs, hbs]; exact hp')
        (by simp only [LStepAssembly.oddPs, hbs]; exact hq') _ hy1 hy2
    · exact LAdjacencyDirect.le_direct D hS hA hAB hbh f w hg plus elong hdef hpre i j p q hik (by omega) (by omega) hp hq x
        hx1 hx2

end FLatticePaper.Tiles.LAdjacencyProof
