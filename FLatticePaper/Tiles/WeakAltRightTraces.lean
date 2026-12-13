import FLatticePaper.Tiles.WeakAltFirstVectorGeometry
import FLatticePaper.Tiles.AltLatticeOddWWrap
import FLatticePaper.Tiles.CorrectedCellRotation
import FLatticePaper.Tiles.JointFamilyPaper
import FLatticePaper.Tiles.WeakAltReflectedUse

/-! Right boundary traces and mixed period comparisons. -/

namespace FLatticePaper.Tiles.WeakAltMixedSeams

open FLatticePaper.Farey FLatticePaper.Construction
open JointFamily JointFamilyPaper JointInduction
open Standard (oddTile evenTile swapW)
open StandardClause (fracOdd fracEven)
open AltLatticeOddWWrap
open WeakAltCentralContacts WeakAltReflectedUse WeakAltCoherentHalfTurn
open ClosedPathAlt SurgicalWeak

private theorem shift_rot_of_cells {T R : Standard.Tile} {c : Site}
    (h : CorrectedCellRotation.CellsRot T R c) : Standard.rot R = Standard.shift T (-c) := by
  ext x
  rw [Standard.mem_rot, h, Standard.mem_shift, sub_neg_eq_add]
  have hx : mulI (x.2, -x.1) = x := by ext <;> simp [mulI]
  rw [hx]

/-- A right period-overlap trace with its standard origin value. -/
def RightTrace (o : PartialOdometer) (X : Site) (β : ℤ) : Prop :=
  o.val 0 = β ∧ o.val X = β ∧
    ∀ x ∈ o.dom, x + X ∈ o.dom → o.val (x + X) + h0 x = β

/-- The actual odd standard register has the right trace coming from its
rotated standard even bottom walk. -/
theorem odd_right_trace (f : Word → JSlice) (n : ℕ)
    (hg : GoodBelow paperJointData f n) (u : Word) (hu : u.length < n) :
    ∃ β, RightTrace (f u).tOdd (texV1Odd (fracOdd u)) β := by
  let r := swapW u
  have hr : r.length < n := by simpa [r, JointRot.length_swapW] using hu
  obtain ⟨β, hd, hc, -⟩ := AltSevenFamily.regOdd_data paperJointData paper_S paper_altBase f n hg u hu
  obtain ⟨βr, hdr, hcr, -⟩ := AltSevenFamily.regEven_data paperJointData paper_S paper_altBase f n hg r hr
  obtain ⟨⟨β', hn⟩, -⟩ := TileSlopeZeroPaper.tileSlopeZero_paper paperJointData paper_S paper_altBase f n hg u hu
  obtain ⟨-, ⟨βr', hnr⟩⟩ := TileSlopeZeroPaper.tileSlopeZero_paper paperJointData paper_S paper_altBase f n hg r hr
  have ht := (hg u hu).2.2.2.1.1
  have hX : (f u).tOdd.val (texV1Odd (fracOdd u)) = β := by
    have h := hc.2.2.2.1.2
    simp [normed, dotS] at h
    omega
  have hzero : (f u).tOdd.val 0 = β := by
    have h := hc.1.2
    simp [normed, dotS] at h
    omega
  have hframe := shift_rot_of_cells (CorrectedCellRotation.odd u)
  have hR : Standard.rot (f r).tEven.dom = Standard.shift (f u).tOdd.dom
      ((0,1) - texV1Odd (fracOdd u)) := by
    rw [hd, hdr]
    convert hframe using 2; abel
  have hvec : mulI (texV2 (fracEven r)) = -texV1Odd (fracOdd u) := by
    have hq : fracEven r = (fracOdd u).rotate := (SeamSymm.current_swap u).1
    have hp : Fraction.Odd (fracOdd u) := (parentsAt_valid u).current_odd_parity
    rw [hq, Fraction.rotate_of_odd hp]
    ext <;> simp [mulI, texV2, texV1Odd] <;> ring
  have hbot := std_bottom_even paperJointData paper_S paper_altBase f n hg r hr βr hcr
  refine ⟨β, hzero, hX, right_overlap_value _ _ _ _ β βr hR hvec ht
    (first_normal_of_corners _ β β' _ _ _ hc hn)
    (first_normal_of_corners _ βr βr' _ _ _ hcr hnr) hX ?_⟩
  intro y hy hyv
  rw [hdr] at hy hyv
  exact hbot y hy hyv

/-- The actual even standard register has the right trace coming from its
rotated standard odd bottom walk. -/
theorem even_right_trace (f : Word → JSlice) (n : ℕ)
    (hg : GoodBelow paperJointData f n) (u : Word) (hu : u.length < n) :
    ∃ β, RightTrace (f u).tEven (texV1Even (fracEven u)) β := by
  let r := swapW u
  have hr : r.length < n := by simpa [r, JointRot.length_swapW] using hu
  obtain ⟨β, hd, hc, -⟩ := AltSevenFamily.regEven_data paperJointData paper_S paper_altBase f n hg u hu
  obtain ⟨βr, hdr, hcr, -⟩ := AltSevenFamily.regOdd_data paperJointData paper_S paper_altBase f n hg r hr
  obtain ⟨-, ⟨β', hn⟩⟩ := TileSlopeZeroPaper.tileSlopeZero_paper paperJointData paper_S paper_altBase f n hg u hu
  obtain ⟨⟨βr', hnr⟩, -⟩ := TileSlopeZeroPaper.tileSlopeZero_paper paperJointData paper_S paper_altBase f n hg r hr
  have ht := (hg u hu).2.2.2.1.2.1
  have hX : (f u).tEven.val (texV1Even (fracEven u)) = β := by
    have h := hc.2.2.2.1.2
    simp [normed, dotS] at h
    omega
  have hzero : (f u).tEven.val 0 = β := by
    have h := hc.1.2
    simp [normed, dotS] at h
    omega
  have hframe := shift_rot_of_cells (CorrectedCellRotation.even u)
  have hR : Standard.rot (f r).tOdd.dom = Standard.shift (f u).tEven.dom
      ((0,1) - texV1Even (fracEven u)) := by
    rw [hd, hdr]
    convert hframe using 2; abel
  have hvec : mulI (texV2 (fracOdd r)) = -texV1Even (fracEven u) := by
    have hq : fracOdd r = (fracEven u).rotate := (SeamSymm.current_swap u).2
    have hp : Fraction.Even (fracEven u) := (parentsAt_valid u).current_even_parity
    rw [hq, Fraction.rotate_of_even hp]
    unfold Fraction.Even at hp
    ext <;> simp [mulI, texV2, texV1Even] <;> omega
  have hbot := std_bottom_odd paperJointData paper_S paper_altBase f n hg r hr βr hcr
  refine ⟨β, hzero, hX, right_overlap_value _ _ _ _ β βr hR hvec ht
    (first_normal_of_corners _ β β' _ _ _ hc hn)
    (first_normal_of_corners _ βr βr' _ _ _ hcr hnr) hX ?_⟩
  intro y hy hyv
  rw [hdr] at hy hyv
  exact hbot y hy hyv


/-- The first period equality in first-tile normalization. -/
private theorem first_period_raw (o : PartialOdometer) (X Y a : Site) (β : ℤ)
    (h : TileTranslation o X Y a) (hN : FirstTileNormal o 0 β) :
    ∀ z ∈ o.dom, z + X ∈ o.dom → o.val (z + X) = o.val z := by
  obtain ⟨α, β', hn, hX, -⟩ := h
  obtain ⟨rfl, rfl⟩ := JointRot.firstTileNormal_unique _ _ _ _ _ hn hN
  intro z hz hzX
  have hv := hX z hz hzX
  simp only [normed, dotS, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero, sub_zero] at hv
  omega

/-- The first-vector mixed comparison uses the actual lower parent fields
and the same exact closed-path constants as the central comparison. -/
theorem forward_mixed_period (f : Word → JSlice) (w u1 u2 : Word)
    (hg : GoodBelow paperJointData f w.length) (hw : ¬ Standard.IsBase w)
    (hr : regsAt w = (some u1, some u2)) (κ : ℕ → ℤ)
    (hA : EvenAgreement w u1 u2 (f u1).tOdd (f u2).tEven κ) :
    let P := (f u1).tOdd
    let Q := (f u2).tEven
    let A := texV1Odd (parentsAt w).odd
    let U := texV1Even (parentsAt w).even
    ((phase w ≠ 1) → ∀ x ∈ Q.dom, x + A ∈ P.dom →
      keptField w P Q κ 0 x = keptField w P Q κ 4 (x + (A + U))) ∧
    ((phase w = 1) → ∀ x ∈ P.dom, x + U ∈ Q.dom →
      keptField w P Q κ 4 x = keptField w P Q κ 0 (x + (A + U))) := by
  let P := (f u1).tOdd
  let Q := (f u2).tEven
  let A := texV1Odd (parentsAt w).odd
  let U := texV1Even (parentsAt w).even
  have hp := (WeakStepAssembly.regsAt_parents w).1 u1 (by rw [hr])
  have hq := (WeakStepAssembly.regsAt_parents w).2 u2 (by rw [hr])
  have hlP := regsAt_lt w u1 (Or.inl (by rw [hr]))
  have hlQ := regsAt_lt w u2 (Or.inr (by rw [hr]))
  have hdP : P.dom = (Standard.stateAt w).tOdd := by
    rw [(WeakStepAssembly.slice_domains paperJointData f u1 (hg u1 hlP).1).1, paper_S]
    exact ((WeakStepPaper.regsAt_tiles w).1 u1 (by rw [hr])).symm
  have hdQ : Q.dom = (Standard.stateAt w).tEven := by
    rw [(WeakStepAssembly.slice_domains paperJointData f u2 (hg u2 hlQ).1).2, paper_S]
    exact ((WeakStepPaper.regsAt_tiles w).2.2.1 u2 (by rw [hr])).symm
  obtain ⟨βP, hRP⟩ := odd_right_trace f _ hg u1 hlP
  obtain ⟨βQ, hRQ⟩ := even_right_trace f _ hg u2 hlQ
  change RightTrace P (texV1Odd (fracOdd u1)) βP at hRP
  change RightTrace Q (texV1Even (fracEven u2)) βQ at hRQ
  rw [← hp] at hRP
  rw [← hq] at hRQ
  obtain ⟨⟨γP, hnP⟩, -⟩ := TileSlopeZeroPaper.tileSlopeZero_paper paperJointData paper_S paper_altBase f w.length hg u1 hlP
  obtain ⟨-, ⟨γQ, hnQ⟩⟩ := TileSlopeZeroPaper.tileSlopeZero_paper paperJointData paper_S paper_altBase f w.length hg u2 hlQ
  have hperP := first_period_raw _ _ _ _ γP (hg u1 hlP).2.2.1.1 hnP
  have hperQ := first_period_raw _ _ _ _ γQ (hg u2 hlQ).2.2.1.2.1 hnQ
  change ∀ z ∈ P.dom, z + texV1Odd (fracOdd u1) ∈ P.dom →
    P.val (z + texV1Odd (fracOdd u1)) = P.val z at hperP
  change ∀ z ∈ Q.dom, z + texV1Even (fracEven u2) ∈ Q.dom →
    Q.val (z + texV1Even (fracEven u2)) = Q.val z at hperQ
  rw [← hp] at hperP
  rw [← hq] at hperQ
  constructor
  · intro hph x hx hxA
    obtain ⟨hxP, hxU⟩ := (mixed_parent_periods w hw x).1 hph (hdQ ▸ hx) (hdP ▸ hxA)
    rw [← hdP] at hxP
    rw [← hdQ] at hxU
    have hbeta := (even_first_contacts w u1 u2 hph hp hq P Q κ hA).1
    change Q.val U + κ 0 = P.val 0 + κ 4 at hbeta
    rw [hRQ.2.1, hRP.1] at hbeta
    have he := mixed_seam_value P Q A U x βP βQ (κ 4) (κ 0)
      (hRP.2.2 x hxP hxA) (hRQ.2.2 x hx hxU) (hperQ x hx hxU) hbeta.symm
    obtain ⟨hD, hR, hAff, -⟩ := altEven_ef w hph
    have hshift : x + (A + U) - U = x + A := by abel
    change keptField w P Q κ 0 x = keptField w P Q κ 4 (x + (A + U))
    simpa [keptField, placedField, placedAltEven, AltCorrectedNodeEven.evenCopyIdx,
      hD, hR, hAff, A, U, hshift, ClosedPathSum.dot2] using he.symm
  · intro hph x hx hxU
    obtain ⟨hxQ, hxA⟩ := (mixed_parent_periods w hw x).2 hph (hdP ▸ hx) (hdQ ▸ hxU)
    rw [← hdQ] at hxQ
    rw [← hdP] at hxA
    have hbeta := (odd_first_contacts w u1 u2 hph hp P Q κ hA).1
    change Q.val 0 + κ 0 = P.val A + κ 4 at hbeta
    rw [hRQ.1, hRP.2.1] at hbeta
    have eP := hRP.2.2 x hx hxA
    have eQ := hRQ.2.2 x hxQ hxU
    have hraw := hperP x hx hxA
    change Q.val (x + U) + h0 x = βQ at eQ
    have he : P.val x + κ 4 = Q.val (x + U) + κ 0 := by omega
    obtain ⟨hD, hR, hAff, -⟩ := altEven_of w hph
    have hshift : x + (A + U) - A = x + U := by abel
    change keptField w P Q κ 4 x = keptField w P Q κ 0 (x + (A + U))
    simpa [keptField, placedField, placedAltEven, AltCorrectedNodeEven.evenCopyIdx,
      hD, hR, hAff, A, U, hshift, ClosedPathSum.dot2] using he

end FLatticePaper.Tiles.WeakAltMixedSeams
