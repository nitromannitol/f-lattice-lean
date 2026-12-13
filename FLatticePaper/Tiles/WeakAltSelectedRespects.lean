import FLatticePaper.Tiles.WeakAltReflectedUse
import FLatticePaper.Tiles.AltCorrectedRespects
import FLatticePaper.Tiles.GlueColumns

/-! # Selected horizontal strings of corrected even alternate copies

The two selected forward blocks and two selected reverse blocks suffice for anchored horizontal respects. -/

namespace FLatticePaper.Tiles.WeakAltSelectedRespects

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.JointInduction FLatticePaper.Tiles.JointFamilyPaper
open FLatticePaper.Tiles.ClosedPathAlt FLatticePaper.Tiles.WeakAltCoherentHalfTurn
open FLatticePaper.Tiles.WeakAltReflectedUse FLatticePaper.Tiles.AltCorrectedNodeEven
open FLatticePaper.Tiles.SurgicalWeak (regsAt)
open FLatticePaper.Tiles.SurgicalAlt (RespectsHalfH)
open FLatticePaper.Tiles.SiteStrings (hWordOf vWordOf)
open FLatticePaper.Tiles.StandardClause (fracOdd fracEven)
open FLatticePaper.Tiles.Standard (IsBase evenTile)

/-- The selected forward horizontal sites of the even parent, in the physical copy at index zero. -/
def qForward (w u : Word) : Set Site :=
  {x | x ∈ placedSites (hStringAt (hWordOf u true) (keptOffset w 0))}

/-- The selected forward horizontal sites of the odd parent, in the physical copy at index four. -/
def pForward (w u : Word) : Set Site :=
  {x | x ∈ placedSites (hStringAt (hWordOf u false) (keptOffset w 4))}

/-- The selected reverse horizontal sites of the even parent, in the physical copy at index two. -/
def qReverse (w u : Word) : Set Site :=
  {x | x ∈ placedSites (hRevStringAt (hWordOf u true).reverse
    (texV2 (fracEven u) + (1, -2) + keptOffset w 2))}

/-- The selected reverse horizontal sites of the odd parent, in the physical copy at index five. -/
def pReverse (w u : Word) : Set Site :=
  {x | x ∈ placedSites (hRevStringAt (hWordOf u false).reverse
    (texV2 (fracOdd u) + (1, -2) + keptOffset w 5))}

/-- The four selected boundary-value equalities, all with the same original-order constants. -/
def SelectedValues (w u1 u2 : Word) (P Q : PartialOdometer) (κ : ℕ → ℤ) (g : Site → ℤ) : Prop :=
  (∀ x ∈ qForward w u2, g x = keptField w P Q κ 0 x) ∧
  (∀ x ∈ pForward w u1, g x = keptField w P Q κ 4 x) ∧
  (∀ x ∈ qReverse w u2, g x = keptField w P Q κ 2 x) ∧
  (∀ x ∈ pReverse w u1, g x = keptField w P Q κ 5 x)

/-- A selected even-parent field in the original affine notation. -/
theorem keptField_even (w : Word) (P Q : PartialOdometer) (κ : ℕ → ℤ)
    (i j : ℕ) (hj : evenCopyIdx i = j) (hj4 : j < 4) (off aff : Site)
    (ho : (altEvenD w).getD j 0 = off) (ha : (altEvenAff w).getD j 0 = aff) (x : Site) :
    keptField w P Q κ i x = GlueRespectsStd.pl Q.val off aff (κ j) x := by
  unfold keptField placedField
  rw [hj]
  simp only [placedAltEven, if_pos hj4, ho, ha, GlueRespectsStd.pl, ClosedPathSum.dot2]
  ring

/-- A selected odd-parent field in the original affine notation. -/
theorem keptField_odd (w : Word) (P Q : PartialOdometer) (κ : ℕ → ℤ)
    (i j : ℕ) (hj : evenCopyIdx i = j) (hj4 : 4 ≤ j) (off aff : Site)
    (ho : (altEvenR w).getD (j - 4) 0 = off) (ha : (altEvenAff w).getD j 0 = aff) (x : Site) :
    keptField w P Q κ i x = GlueRespectsStd.pl P.val off aff (κ j) x := by
  unfold keptField placedField
  rw [hj]
  simp only [placedAltEven, if_neg (show ¬ j < 4 by omega), ho, ha, GlueRespectsStd.pl, ClosedPathSum.dot2]
  ring

/-- The local even-parent mask used for the selected first copy. -/
def qFirstMask (w u : Word) : Set Site :=
  {x | x ∈ placedSites (hStringAt (hWordOf u true) 0) ∨
    if phase w = 1 then
      x ∈ placedSites (vStringAt (vWordOf u true) (lastPosOf (hStringAt (hWordOf u true) 0)))
    else x ∈ placedSites (vRevStringAt (vWordOf u true).reverse 0)}

/-- The reflected even-parent mask used for the opposite selected copy. -/
def qOppositeMask (w u : Word) : Set Site :=
  {x | AltGlueOdd.Cq w - x ∈ qFirstMask w u}

/-- The selected forward Q sites lie in the actual translate of the first Q mask. -/
theorem qForward_in_firstMask (w u : Word) (x : Site) (hx : x ∈ qForward w u) :
    x - keptOffset w 0 ∈ qFirstMask w u := by
  left
  have he : hStringAt (hWordOf u true) (keptOffset w 0) =
      (hStringAt (hWordOf u true) 0).map (fun p => (p.1, p.2 + keptOffset w 0)) := by
    rw [GlueChain.hStringAt_shift, zero_add]
  change x ∈ placedSites (hStringAt (hWordOf u true) (keptOffset w 0)) at hx
  rw [he, GlueRespectsAll.ps_map_shift] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  simpa using hy

/-- The selected reverse Q sites lie in the actual translate of the reflected Q mask. -/
theorem qReverse_in_oppositeMask (w u : Word) (hparent : (parentsAt w).even = fracEven u)
    (x : Site) (hx : x ∈ qReverse w u) : x - keptOffset w 2 ∈ qOppositeMask w u := by
  have hloc : x - keptOffset w 2 ∈ placedSites
      (hRevStringAt (hWordOf u true).reverse (texV2 (fracEven u) + (1, -2))) := by
    exact GlueColumns.shift_hRev (hWordOf u true).reverse (keptOffset w 2)
      (texV2 (fracEven u) + (1, -2))
      (texV2 (fracEven u) + (1, -2) + keptOffset w 2) x (by abel) hx
  have hr := (ReflectedCoverConverse.hRev_halfTurn_even u (x - keptOffset w 2)).1
    (by
      change x - keptOffset w 2 ∈ placedSites (hRevStringAt (hWordOf u true).reverse
        (lastPosOf (vRevStringAt (vWordOf u true).reverse 0)))
      rw [StdCornerAnchors.stdAnchorY_even]
      exact hloc)
  rw [StdHalfTurnCentre.stdCentre_even, ← hparent] at hr
  change AltGlueOdd.Cq w - (x - keptOffset w 2) ∈ qFirstMask w u
  exact Or.inl hr

/-- Exact selected values on the four horizontal blocks imply the even alternate respects its half string. -/
theorem paper_selected_respectsHalfH (f : Word → JSlice) (w u1 u2 : Word) (g : Site → ℤ) (κ : ℕ → ℤ)
    (hg : GoodBelow paperJointData f w.length) (hreg : regsAt w = (some u1, some u2))
    (hsel : SelectedValues w u1 u2 (f u1).tOdd (f u2).tEven κ g) :
    RespectsHalfH 0 (hWordOf w true) g := by
  obtain ⟨h0, h4, h2, h5⟩ := hsel
  have hl1 : u1.length < w.length := JointInduction.regsAt_lt w u1 (Or.inl (by rw [hreg]))
  have hl2 : u2.length < w.length := JointInduction.regsAt_lt w u2 (Or.inr (by rw [hreg]))
  have hRP := (WeakStepAssembly.slice_respects paperJointData f u1 (hg u1 hl1).1).1
  have hRQ := (WeakStepAssembly.slice_respects paperJointData f u2 (hg u2 hl2).1).2
  obtain ⟨⟨βP, hzP⟩, -⟩ := TileSlopeZeroPaper.tileSlopeZero_paper paperJointData paper_S paper_altBase f w.length hg u1 hl1
  obtain ⟨-, ⟨βQ, hzQ⟩⟩ := TileSlopeZeroPaper.tileSlopeZero_paper paperJointData paper_S paper_altBase f w.length hg u2 hl2
  have hNP := GlueRespectsAll.normal_of _ βP hzP
  have hNQ := GlueRespectsAll.normal_of _ βQ hzQ
  have hp : (parentsAt w).odd = fracOdd u1 := (WeakStepAssembly.regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (WeakStepAssembly.regsAt_parents w).2 u2 (by rw [hreg])
  by_cases hph : phase w = 1
  · obtain ⟨hD, hR, hAf, hSh⟩ := altEven_of w hph
    have ho0 : (altEvenD w).getD 0 0 = texV1Odd (fracOdd u1) := by simp [hD, hp]
    have ho4 : (altEvenR w).getD 0 0 = 0 := by simp [hR]
    have ho2 : (altEvenD w).getD 3 0 =
        texV2 (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2) := by
      simp [hD, hSh, hp, hq, add_comm, add_left_comm]
    have ho5 : (altEvenR w).getD 1 0 =
        texV2 (fracOdd u1) + texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracEven u2) := by
      simp [hR, hp, hq]
    have ha0 : (altEvenAff w).getD 0 0 = 0 := by simp [hAf]
    have ha4 : (altEvenAff w).getD 4 0 = 0 := by simp [hAf]
    have ha2 : (altEvenAff w).getD 3 0 =
        ((fracOdd u1).num, -(fracOdd u1).den) + ((fracOdd u1).num, -(fracOdd u1).den) := by simp [hAf, hp]
    have ha5 : (altEvenAff w).getD 5 0 =
        ((fracOdd u1).num, -(fracOdd u1).den) + ((fracEven u2).num, -(fracEven u2).den) := by simp [hAf, hp, hq]
    have v0 : ∀ x ∈ placedSites (hStringAt (hWordOf u2 true) (texV1Odd (fracOdd u1))),
        g x = GlueRespectsStd.pl (f u2).tEven.val (texV1Odd (fracOdd u1)) 0 (κ 0) x := by
      intro x hx
      have hm : x ∈ qForward w u2 := by simpa only [qForward, Set.mem_setOf_eq, keptOffset, evenCopyIdx, placedOffset, Nat.reduceLT, if_true, if_false, Nat.reduceSub, ho0] using hx
      rw [h0 x hm]
      exact keptField_even w _ _ κ 0 0 rfl (by decide) _ _ ho0 ha0 x
    have v4 : ∀ x ∈ placedSites (hStringAt (hWordOf u1 false) 0),
        g x = GlueRespectsStd.pl (f u1).tOdd.val 0 0 (κ 4) x := by
      intro x hx
      have hm : x ∈ pForward w u1 := by simpa only [pForward, Set.mem_setOf_eq, keptOffset, evenCopyIdx, placedOffset, Nat.reduceLT, if_true, if_false, Nat.reduceSub, ho4] using hx
      rw [h4 x hm]
      exact keptField_odd w _ _ κ 4 4 rfl (by decide) _ _ ho4 ha4 x
    have v2 : ∀ x ∈ placedSites (hRevStringAt (hWordOf u2 true).reverse
        (texV2 (fracEven u2) + (1, -2) + (texV2 (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2)))),
        g x = GlueRespectsStd.pl (f u2).tEven.val (texV2 (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2))
          (((fracOdd u1).num, -(fracOdd u1).den) + ((fracOdd u1).num, -(fracOdd u1).den)) (κ 3) x := by
      intro x hx
      have hm : x ∈ qReverse w u2 := by simpa only [qReverse, Set.mem_setOf_eq, keptOffset, evenCopyIdx, placedOffset, Nat.reduceLT, if_true, if_false, Nat.reduceSub, ho2] using hx
      rw [h2 x hm]
      exact keptField_even w _ _ κ 2 3 rfl (by decide) _ _ ho2 ha2 x
    have v5 : ∀ x ∈ placedSites (hRevStringAt (hWordOf u1 false).reverse
        (texV2 (fracOdd u1) + (1, -2) + (texV2 (fracOdd u1) + texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracEven u2)))),
        g x = GlueRespectsStd.pl (f u1).tOdd.val (texV2 (fracOdd u1) + texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracEven u2))
          (((fracOdd u1).num, -(fracOdd u1).den) + ((fracEven u2).num, -(fracEven u2).den)) (κ 5) x := by
      intro x hx
      have hm : x ∈ pReverse w u1 := by simpa only [pReverse, Set.mem_setOf_eq, keptOffset, evenCopyIdx, placedOffset, Nat.reduceLT, if_true, if_false, Nat.reduceSub, ho5] using hx
      rw [h5 x hm]
      exact keptField_odd w _ _ κ 5 5 rfl (by decide) _ _ ho5 ha5 x
    exact ⟨AltGlueRespects.evenAlt_h_of w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ g (κ 4) (κ 0) v4 v0,
      _, AltGlueRespects.evenAlt_hRev_of w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ g (κ 3) (κ 5) v2 v5⟩
  · obtain ⟨hD, hR, hAf, hSh⟩ := altEven_ef w hph
    have ho0 : (altEvenD w).getD 0 0 = 0 := by simp [hD]
    have ho4 : (altEvenR w).getD 0 0 = texV1Even (fracEven u2) := by simp [hR, hq]
    have ho2 : (altEvenD w).getD 3 0 =
        texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV2 (fracOdd u1) + -texV1Even (fracEven u2) := by
      simp [hD, hSh, hp, hq, add_comm, add_left_comm]
    have ho5 : (altEvenR w).getD 1 0 =
        texV2 (fracEven u2) + texV2 (fracOdd u1) + -texV1Even (fracEven u2) := by
      simp [hR, hp, hq, sub_eq_add_neg, add_comm, add_left_comm]
    have ha0 : (altEvenAff w).getD 0 0 = 0 := by simp [hAf]
    have ha4 : (altEvenAff w).getD 4 0 = 0 := by simp [hAf]
    have ha2 : (altEvenAff w).getD 3 0 =
        ((fracOdd u1).num, -(fracOdd u1).den) + ((fracOdd u1).num, -(fracOdd u1).den) := by simp [hAf, hp]
    have ha5 : (altEvenAff w).getD 5 0 =
        ((fracOdd u1).num, -(fracOdd u1).den) + ((fracEven u2).num, -(fracEven u2).den) := by simp [hAf, hp, hq]
    have v0 : ∀ x ∈ placedSites (hStringAt (hWordOf u2 true) 0),
        g x = GlueRespectsStd.pl (f u2).tEven.val 0 0 (κ 0) x := by
      intro x hx
      have hm : x ∈ qForward w u2 := by simpa only [qForward, Set.mem_setOf_eq, keptOffset, evenCopyIdx, placedOffset, Nat.reduceLT, if_true, if_false, Nat.reduceSub, ho0] using hx
      rw [h0 x hm]
      exact keptField_even w _ _ κ 0 0 rfl (by decide) _ _ ho0 ha0 x
    have v4 : ∀ x ∈ placedSites (hStringAt (hWordOf u1 false) (texV1Even (fracEven u2))),
        g x = GlueRespectsStd.pl (f u1).tOdd.val (texV1Even (fracEven u2)) 0 (κ 4) x := by
      intro x hx
      have hm : x ∈ pForward w u1 := by simpa only [pForward, Set.mem_setOf_eq, keptOffset, evenCopyIdx, placedOffset, Nat.reduceLT, if_true, if_false, Nat.reduceSub, ho4] using hx
      rw [h4 x hm]
      exact keptField_odd w _ _ κ 4 4 rfl (by decide) _ _ ho4 ha4 x
    have v2 : ∀ x ∈ placedSites (hRevStringAt (hWordOf u2 true).reverse
        (texV2 (fracEven u2) + (1, -2) + (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV2 (fracOdd u1) + -texV1Even (fracEven u2)))),
        g x = GlueRespectsStd.pl (f u2).tEven.val (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV2 (fracOdd u1) + -texV1Even (fracEven u2))
          (((fracOdd u1).num, -(fracOdd u1).den) + ((fracOdd u1).num, -(fracOdd u1).den)) (κ 3) x := by
      intro x hx
      have hm : x ∈ qReverse w u2 := by simpa only [qReverse, Set.mem_setOf_eq, keptOffset, evenCopyIdx, placedOffset, Nat.reduceLT, if_true, if_false, Nat.reduceSub, ho2] using hx
      rw [h2 x hm]
      exact keptField_even w _ _ κ 2 3 rfl (by decide) _ _ ho2 ha2 x
    have v5 : ∀ x ∈ placedSites (hRevStringAt (hWordOf u1 false).reverse
        (texV2 (fracOdd u1) + (1, -2) + (texV2 (fracEven u2) + texV2 (fracOdd u1) + -texV1Even (fracEven u2)))),
        g x = GlueRespectsStd.pl (f u1).tOdd.val (texV2 (fracEven u2) + texV2 (fracOdd u1) + -texV1Even (fracEven u2))
          (((fracOdd u1).num, -(fracOdd u1).den) + ((fracEven u2).num, -(fracEven u2).den)) (κ 5) x := by
      intro x hx
      have hm : x ∈ pReverse w u1 := by simpa only [pReverse, Set.mem_setOf_eq, keptOffset, evenCopyIdx, placedOffset, Nat.reduceLT, if_true, if_false, Nat.reduceSub, ho5] using hx
      rw [h5 x hm]
      exact keptField_odd w _ _ κ 5 5 rfl (by decide) _ _ ho5 ha5 x
    exact ⟨AltGlueRespects.evenAlt_h_ef w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ g (κ 0) (κ 4) v0 v4,
      _, AltGlueRespects.evenAlt_hRev_ef w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ g (κ 5) (κ 3) v5 v2⟩


/-- Values on the translated first and opposite Q masks and the two P strings give the selected equalities. -/
theorem selectedValues_of_q_masks (w u1 u2 : Word) (P Q : PartialOdometer) (κ : ℕ → ℤ) (g : Site → ℤ)
    (hq : (parentsAt w).even = fracEven u2)
    (h0 : ∀ x, x - keptOffset w 0 ∈ qFirstMask w u2 → g x = keptField w P Q κ 0 x)
    (h4 : ∀ x ∈ pForward w u1, g x = keptField w P Q κ 4 x)
    (h2 : ∀ x, x - keptOffset w 2 ∈ qOppositeMask w u2 → g x = keptField w P Q κ 2 x)
    (h5 : ∀ x ∈ pReverse w u1, g x = keptField w P Q κ 5 x) :
    SelectedValues w u1 u2 P Q κ g := by
  exact ⟨fun x hx => h0 x (qForward_in_firstMask w u2 x hx), h4,
    fun x hx => h2 x (qReverse_in_oppositeMask w u2 hq x hx), h5⟩

/-- The selected equalities yield respects at the paper's forward anchor. -/
theorem paper_selected_anchored_respects (f : Word → JSlice) (w u1 u2 : Word) (g : Site → ℤ) (κ : ℕ → ℤ)
    (hg : GoodBelow paperJointData f w.length) (hreg : regsAt w = (some u1, some u2))
    (hsel : SelectedValues w u1 u2 (f u1).tOdd (f u2).tEven κ g) :
    RespectsHalfH (SurgicalAlt.altFwdHAnchor paperJointData.anc w) (hWordOf w true) g := by
  change RespectsHalfH (paperJointData.anc.cHat w true) (hWordOf w true) g
  rw [(paper_anc w).1]
  exact paper_selected_respectsHalfH f w u1 u2 g κ hg hreg hsel

end FLatticePaper.Tiles.WeakAltSelectedRespects
