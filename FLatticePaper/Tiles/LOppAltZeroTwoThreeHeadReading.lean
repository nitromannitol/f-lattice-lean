import FLatticePaper.Tiles.LOppAltZeroTwoThreeFrame

/-! # The added ladder-head reading

The contact between the first and added heads determines the added-head
normalization from the short correction.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoThreeHeadReading

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open CorrectedHeadHeights CorrectedLQOppStd2ThreeSelect

set_option maxHeartbeats 400000 in
/-- The added head uses the first-head normalization and the explicit
base-ladder increment at their contact. -/
theorem added_head_values (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (f : Word → JSlice) (n m : ℕ)
    (hg : GoodBelow D f n) (hm : m + 2 < n) :
    let v := List.replicate (m + 1) Digit.three
    let u := v ++ [Digit.two]
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    let H := head D f u true true 1
    let z0 : Site := (2, 2 * d + 3)
    ∃ c δ : ℤ,
      (∀ z ∈ (f v).tOdd.dom, z + U d 0 ∈ ((f u).lEven true false).dom ∧
        ((f u).lEven true false).val (z + U d 0) = paperLadderValue d z + c) ∧
      (∀ z ∈ H.placed,
        pieceVal (outer f u true true) z =
          paperLadderAltValue d (z - H.off - (1, 1)) +
            dotS (((1, 1 - d) : Site) + (1, -d)) z +
            (c + (d * (d - 1) / 2 - 1) + δ +
              (paperLadderAltValue d (d - 1, d + 2) -
                paperLadderAltValue d (2 * d - 2, 1) - dotS (1, -d) z0))) ∧
      (∀ y ∈ ((f u).lEven true false).dom,
        ((f u).lEven true true).val y = ((f u).lEven true false).val y + δ) := by
  dsimp only
  let v := List.replicate (m + 1) Digit.three
  let u := v ++ [Digit.two]
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  let H0 := head D f u true true 0
  let H := head D f u true true 1
  let L := outer f u true true
  let h : Site := ((1, -1) : Site) + B d
  let z0 : Site := (2, 2 * d + 3)
  have hd : 4 ≤ d := by dsimp [d]; omega
  have hlen : u.length < n := by simp [u, v]; omega
  have hdef : EvenLDefined u := ⟨v, Digit.two, 0, by decide, by simp [u]⟩
  obtain ⟨c, hstem, hfirst⟩ :=
    CorrectedLQOppTwoBaseThreePositiveFrame.local_values D hS hA f n m hg hm
  simp only [CorrectedLQOppStd2ThreeRegisters.word, List.replicate_zero, List.append_nil] at hstem hfirst
  obtain ⟨δ, hδ⟩ := CorrectedEdges.elong_const D hS hA f n hg u hlen hdef true
  obtain ⟨k, hk⟩ := LOppAltZeroTwoBaseHead.added_head_reading D f v (hg u hlen).1
  have hf := LOppAltZeroTwoThreeFrame.frame D f m
  change H.odo = (f v).aOdd ∧ H.off = h + B d ∧
    H.aff = ((1, 1 - d) : Site) + (1, -d) ∧
    CorrectedHeadColumn.evenOff u true true = 0 ∧ outerAff u true true = 0 ∧ _ at hf
  obtain ⟨hodo, hoff, haff, hO, hA0, _, _⟩ := hf
  have houter (z : Site) : pieceVal L z = ((f u).lEven true true).val z := by
    simp [L, outer, stdPiece, pieceVal, hO, hA0, dotS]
  have hcontact := LOppAltZeroTwoThreeFrame.heads_contact D hS hA f n m hg (by omega)
  change z0 ∈ H0.placed ∧ z0 ∈ H.placed at hcontact
  have hs := LOppAltZeroTwoThirdTransport.first_heads_stride D f v
  change H.odo = H0.odo ∧ H.off = H0.off + vP2 u ∧ _ at hs
  have hB : vP2 u = B d := by
    have hp := (CorrectedLQOppStd2ThreeRegisters.periods m 0).2.1
    simpa [CorrectedLQOppStd2ThreeRegisters.word, u, v, B, d] using hp
  have h0off : H0.off = h := by
    rw [hB, hoff] at hs
    have hh := hs.2.1
    exact add_right_cancel hh.symm
  have h0odo : H0.odo = (f v).aOdd := hs.1.symm.trans hodo
  have hlocal : z0 - h ∈ (f v).aOdd.dom := by
    have hh := JointRot.mem_placed.mp hcontact.1
    rwa [h0off, h0odo] at hh
  have hb := CorrectedLQOppTwoBaseThreeValues.family_base_values D hS hA f n m hg (by omega)
  have hfirst0 := hfirst (z0 - h) hlocal
  have he0 : z0 - h + h = z0 := by abel
  have hc0 : z0 - h - (1, 1) = ((d - 1, d + 2) : Site) := by
    apply Prod.ext <;> simp [z0, h, B] <;> ring
  rw [he0, hc0] at hfirst0
  have hel0 := (hδ z0 hfirst0.1).2
  have hval0 : pieceVal L z0 = paperLadderAltValue d (d - 1, d + 2) +
      dotS (1, 1 - d) z0 + (c + (d * (d - 1) / 2 - 1)) + δ := by
    rw [houter, hel0, hfirst0.2]
  have hlocal1 : z0 - H.off ∈ (f v).aOdd.dom := by
    have hh := JointRot.mem_placed.mp hcontact.2
    rwa [hodo] at hh
  have hc1 : z0 - H.off - (1, 1) = ((2 * d - 2, 1) : Site) := by
    rw [hoff]
    apply Prod.ext <;> simp [z0, h, B] <;> ring
  have hval1 := hb.2.2.2.2.2 (z0 - H.off) hlocal1
  rw [hc1] at hval1
  have hk0 := hk z0 hcontact.2
  have hH0 : pieceVal H z0 = paperLadderAltValue d (2 * d - 2, 1) +
      dotS (((1, 1 - d) : Site) + (1, -d)) z0 := by
    change H.odo.val (z0 - H.off) + dotS H.aff z0 = _
    rw [hodo, haff, hval1]
  have htie : k = c + (d * (d - 1) / 2 - 1) + δ +
      (paperLadderAltValue d (d - 1, d + 2) - paperLadderAltValue d (2 * d - 2, 1) -
        dotS (1, -d) z0) := by
    simp only [dotS, Prod.fst_add, Prod.snd_add, add_mul] at hval0 hH0 ⊢
    linarith [hk0, hval0, hH0]
  refine ⟨c, δ, hstem, ?_, ?_⟩
  · intro z hz
    have hlocalz : z - H.off ∈ (f v).aOdd.dom := by
      have hh := JointRot.mem_placed.mp hz
      rwa [hodo] at hh
    have hval := hb.2.2.2.2.2 (z - H.off) hlocalz
    have hread := hk z hz
    change pieceVal L z = H.odo.val (z - H.off) + dotS H.aff z + k at hread
    rw [hodo, haff, hval, htie] at hread
    exact hread
  · intro y hy
    exact (hδ y hy).2

end FLatticePaper.Tiles.LOppAltZeroTwoThreeHeadReading
