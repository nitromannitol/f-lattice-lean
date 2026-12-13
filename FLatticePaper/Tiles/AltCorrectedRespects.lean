import FLatticePaper.Tiles.AltGlueRespectsPaper
import FLatticePaper.Tiles.AltCorrectedWeakRoute
import FLatticePaper.Tiles.AltCorrectedExcl

/-! # The respects clause of the weak alternates at the corrected alternate children (route (B))

At a corrected alternate child the glued weak alternate is given on the kept parts of its six standard copies
(`AltCorrectedWeakRoute.AltOddGlueRespects`, `AltEvenGlueRespects`, in the copy orders `copies6O` and `copies6E`). Its half
strings are the same two whole copy strings as at the uncorrected children (`AltGlueRespects`), and each block lies in the kept
part of its copy: a block on the first copy of its register by the definition of the kept parts, the others by the block
exclusions of `AltCorrectedExcl`. -/

namespace FLatticePaper.Tiles.AltCorrectedRespects

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.SurgicalDict (altShifts)
open FLatticePaper.Tiles.SurgicalAlt (altP0Coeff altQ0Coeff altRevVAnchor altFwdHAnchor)
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo RespectsAnchored keptPart)
open FLatticePaper.Tiles.SiteStrings (hWordOf vWordOf)
open FLatticePaper.Tiles.StandardClause (fracOdd fracEven)
open FLatticePaper.Tiles.Standard (IsBase oddTile evenTile)
open FLatticePaper.Tiles.ClosedPathAlt (placedAltOdd placedAltEven altOddD altOddR altOddAff altEvenD altEvenR altEvenAff cofW
  cafW shiftP shiftQ affS)
open FLatticePaper.Tiles.AltGlueRespectsPaper (in_h in_vRev in_hRev in_v)
open FLatticePaper.Tiles.AltCorrectedNodeOdd (oddCopies oddCopyIdx)

theorem kept_of (D : ℕ → Set GInt) (i : ℕ) (x : GInt) (hx : x ∈ D i)
    (hex : ∀ j < i, decide (4 ≤ j) = decide (4 ≤ i) → ¬ ((j = 0 ∧ i = 3) ∨ (j = 1 ∧ i = 2)) → x ∉ D j) :
    x ∈ keptPart D (fun i => decide (4 ≤ i)) (fun i j => (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2)) i :=
  ⟨hx, fun ⟨j, hj, hf, hd, hxj⟩ => hex j hj hf hd hxj⟩

theorem mem_img (T : Finset GInt) (o off x : GInt) (he : o = off) (h : x - off ∈ T) :
    x ∈ (↑(T.image (· + o)) : Set GInt) := by
  subst he
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨x - o, h, sub_add_cancel x o⟩)

theorem vals_P (o : PartialOdometer) (w : Word) (oP oQ : GInt → ℤ) (κ : ℕ → ℤ) (K : ℕ → Set GInt)
    (hk : ∀ i < 6, ∀ x ∈ K i, o.val x = placedAltOdd w oP oQ (fun _ => 0) (oddCopyIdx i) x + κ i)
    (i : ℕ) (hi6 : i < 6) (j : ℕ) (hj : oddCopyIdx i = j) (hj4 : j < 4) (off aff : GInt)
    (ho : (altOddD w).getD j 0 = off) (ha : (altOddAff w).getD j 0 = aff)
    (ts : List (ZTile × GInt)) (hin : ∀ x ∈ placedSites ts, x ∈ K i) :
    ∀ x ∈ placedSites ts, o.val x = GlueRespectsStd.pl oP off aff (κ i) x := by
  intro x hx
  rw [hk i hi6 x (hin x hx), hj]
  simp only [placedAltOdd, if_pos hj4, ho, ha, GlueRespectsStd.pl, ClosedPathSum.dot2]
  ring

theorem vals_Q (o : PartialOdometer) (w : Word) (oP oQ : GInt → ℤ) (κ : ℕ → ℤ) (K : ℕ → Set GInt)
    (hk : ∀ i < 6, ∀ x ∈ K i, o.val x = placedAltOdd w oP oQ (fun _ => 0) (oddCopyIdx i) x + κ i)
    (i : ℕ) (hi : 4 ≤ i) (hi6 : i < 6) (hj : oddCopyIdx i = i) (off aff : GInt) (ho : (altOddR w).getD (i - 4) 0 = off)
    (ha : (altOddAff w).getD i 0 = aff) (ts : List (ZTile × GInt)) (hin : ∀ x ∈ placedSites ts, x ∈ K i) :
    ∀ x ∈ placedSites ts, o.val x = GlueRespectsStd.pl oQ off aff (κ i) x := by
  intro x hx
  rw [hk i hi6 x (hin x hx), hj]
  simp only [placedAltOdd, if_neg (show ¬ i < 4 by omega), ho, ha, GlueRespectsStd.pl, ClosedPathSum.dot2]
  ring

/-- **`AltOddGlueRespects` from the block exclusions.** -/
theorem altOddGlueRespects_of (D : JointData) (hex : AltCorrectedExcl.AltCorrectedBlockExclOdd) :
    AltCorrectedWeakRoute.AltOddGlueRespects D := by
  intro hS hA hAB hAnc hlS f w o hg hw hc _ ⟨u1, u2, κ, hreg, hk⟩
  have hl1 : u1.length < w.length := JointInduction.regsAt_lt w u1 (Or.inl (by rw [hreg]))
  have hl2 : u2.length < w.length := JointInduction.regsAt_lt w u2 (Or.inr (by rw [hreg]))
  rw [JointRot.below_of_lt f w u1 hl1, JointRot.below_of_lt f w u2 hl2] at hk
  obtain ⟨hS1, -⟩ := hg u1 hl1
  obtain ⟨hS2, -⟩ := hg u2 hl2
  have hRP := (WeakStepAssembly.slice_respects D f u1 hS1).1
  have hRQ := (WeakStepAssembly.slice_respects D f u2 hS2).2
  have hdO : (f u1).tOdd.dom = oddTile u1 := by rw [(WeakStepAssembly.slice_domains D f u1 hS1).1, hS]; rfl
  have hdE : (f u2).tEven.dom = evenTile u2 := by rw [(WeakStepAssembly.slice_domains D f u2 hS2).2, hS]; rfl
  obtain ⟨⟨βP, hzP⟩, -⟩ := TileSlopeZeroPaper.tileSlopeZero_paper D hS hA f w.length hg u1 hl1
  obtain ⟨-, ⟨βQ, hzQ⟩⟩ := TileSlopeZeroPaper.tileSlopeZero_paper D hS hA f w.length hg u2 hl2
  have hNP := GlueRespectsAll.normal_of _ βP hzP
  have hNQ := GlueRespectsAll.normal_of _ βQ hzQ
  have RP := GlueRegister.regData_odd u1 _ _ hRP βP hNP
  have RQ := GlueRegister.regData_even u2 _ _ hRQ βQ hNQ
  have hp : (parentsAt w).odd = fracOdd u1 := (WeakStepAssembly.regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (WeakStepAssembly.regsAt_parents w).2 u2 (by rw [hreg])
  have hc0 : D.anc.cHat w false = 0 := (hAnc w).2
  obtain ⟨hexE, hexO⟩ := hex w u1 u2 hw hc hreg
  by_cases hph : phase w = 1
  · obtain ⟨hx2, hx5⟩ := hexO hph
    have Rv := AltGlueRespects.oddAlt_v_of w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ o.val (κ 4) (κ 1)
        (vals_Q o w _ _ κ _ hk 4 (by norm_num : 4 ≤ 4) (by norm_num : 4 < 6) (by decide : oddCopyIdx 4 = 4) (texV1Odd (fracOdd u1)) (0) (by ext <;> (simp [altOddR, cofW, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, hph, hp, hq]; try ring)) (by ext <;> (simp [altOddAff, cafW, affS, SurgicalAlt.coeffAffine, SurgicalAlt.altP0Coeff, offsetA, hph, hp, hq]; try ring)) _
          (fun x hx => kept_of _ 4 x (mem_img _ _ _ _ (by ext <;> (simp [cofW, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, hph, hp, hq]; try ring)) (hdE ▸ in_v hRQ RQ _ x hx))
            (fun j hj hf _ => by simp at hf; omega)))
        (vals_P o w _ _ κ _ hk 1 (by norm_num) 2 (by decide : oddCopyIdx 1 = 2) (by norm_num : 2 < 4) (texV1Even (fracEven u2) + texV2 (fracEven u2)) (((fracEven u2).num, -(fracEven u2).den)) (by ext <;> (simp [altOddD, cofW, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, hph, hp, hq]; try ring)) (by ext <;> (simp [altOddAff, cafW, affS, SurgicalAlt.coeffAffine, SurgicalAlt.altP0Coeff, offsetA, hph, hp, hq]; try ring)) _
          (fun x hx => kept_of _ 1 x (mem_img _ _ _ _ (by ext <;> (simp [cofW, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, hph, hp, hq]; try ring)) (hdO ▸ in_v hRP RP _ x hx))
            (fun j hj _ _ => by interval_cases j; exact hx2 x hx)))
    have Rr := AltGlueRespects.oddAlt_vRev_of w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ o.val (κ 0) (κ 5)
        (vals_P o w _ _ κ _ hk 0 (by norm_num) 1 (by decide : oddCopyIdx 0 = 1) (by norm_num : 1 < 4) (texV2 (fracOdd u1) + -texV1Even (fracEven u2)) (((fracOdd u1).num, -(fracOdd u1).den)) (by ext <;> (simp [altOddD, cofW, shiftP, altShifts, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, hph, hp, hq]; try ring)) (by ext <;> (simp [altOddAff, cafW, affS, SurgicalAlt.coeffAffine, SurgicalAlt.altP0Coeff, offsetA, hph, hp, hq]; try ring)) _
          (fun x hx => kept_of _ 0 x (mem_img _ _ _ _ (by ext <;> (simp [cofW, shiftP, altShifts, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, hph, hp, hq]; try ring)) (hdO ▸ in_vRev hRP _ x hx))
            (fun j hj => absurd hj (Nat.not_lt_zero j))))
        (vals_Q o w _ _ κ _ hk 5 (by norm_num : 4 ≤ 5) (by norm_num : 5 < 6) (by decide : oddCopyIdx 5 = 5) (texV2 (fracOdd u1) + texV2 (fracOdd u1) + -texV1Even (fracEven u2)) (((fracOdd u1).num, -(fracOdd u1).den) + ((fracOdd u1).num, -(fracOdd u1).den)) (by ext <;> (simp [altOddR, cofW, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, hph, hp, hq]; try ring)) (by ext <;> (simp [altOddAff, cafW, affS, SurgicalAlt.coeffAffine, SurgicalAlt.altP0Coeff, offsetA, hph, hp, hq]; try ring)) _
          (fun x hx => kept_of _ 5 x (mem_img _ _ _ _ (by ext <;> (simp [cofW, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, hph, hp, hq]; try ring)) (hdE ▸ in_vRev hRQ _ x hx))
            (fun j hj hf _ => by interval_cases j <;> first | exact hx5 x hx | simp at hf)))
    have ea : altRevVAnchor D.anc w = 0 + (texV2 (fracOdd u1) + -texV1Even (fracEven u2)) := by
      simp only [altRevVAnchor, hc0, SurgicalAlt.altOffsetS, hph, beq_self_eq_true, if_true]
      ext <;> (simp [hp, hq]; try ring)
    exact ⟨by rw [ea]; exact Rr, _, Rv⟩
  · obtain ⟨hx2, hx5⟩ := hexE hph
    have Rv := AltGlueRespects.oddAlt_v_ef w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ o.val (κ 0) (κ 5)
        (vals_P o w _ _ κ _ hk 0 (by norm_num) 1 (by decide : oddCopyIdx 0 = 1) (by norm_num : 1 < 4) (texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracOdd u1)) (((fracOdd u1).num, -(fracOdd u1).den)) (by ext <;> (simp [altOddD, cofW, shiftP, altShifts, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, hph, hp, hq]; try ring)) (by ext <;> (simp [altOddAff, cafW, affS, SurgicalAlt.coeffAffine, SurgicalAlt.altP0Coeff, offsetA, hph, hp, hq]; try ring)) _
          (fun x hx => kept_of _ 0 x (mem_img _ _ _ _ (by ext <;> (simp [cofW, shiftP, altShifts, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, hph, hp, hq]; try ring)) (hdO ▸ in_v hRP RP _ x hx))
            (fun j hj => absurd hj (Nat.not_lt_zero j))))
        (vals_Q o w _ _ κ _ hk 5 (by norm_num : 4 ≤ 5) (by norm_num : 5 < 6) (by decide : oddCopyIdx 5 = 5) (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2)) (((fracOdd u1).num, -(fracOdd u1).den) + ((fracOdd u1).num, -(fracOdd u1).den)) (by ext <;> (simp [altOddR, cofW, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, hph, hp, hq]; try ring)) (by ext <;> (simp [altOddAff, cafW, affS, SurgicalAlt.coeffAffine, SurgicalAlt.altP0Coeff, offsetA, hph, hp, hq]; try ring)) _
          (fun x hx => kept_of _ 5 x (mem_img _ _ _ _ (by ext <;> (simp [cofW, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, hph, hp, hq]; try ring)) (hdE ▸ in_v hRQ RQ _ x hx))
            (fun j hj hf _ => by interval_cases j <;> first | exact hx5 x hx | simp at hf)))
    have Rr := AltGlueRespects.oddAlt_vRev_ef w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ o.val (κ 4) (κ 1)
        (vals_Q o w _ _ κ _ hk 4 (by norm_num : 4 ≤ 4) (by norm_num : 4 < 6) (by decide : oddCopyIdx 4 = 4) (0) (0) (by ext <;> (simp [altOddR, cofW, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, hph, hp, hq]; try ring)) (by ext <;> (simp [altOddAff, cafW, affS, SurgicalAlt.coeffAffine, SurgicalAlt.altP0Coeff, offsetA, hph, hp, hq]; try ring)) _
          (fun x hx => kept_of _ 4 x (mem_img _ _ _ _ (by ext <;> (simp [cofW, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, hph, hp, hq]; try ring)) (hdE ▸ in_vRev hRQ _ x hx))
            (fun j hj hf _ => by simp at hf; omega)))
        (vals_P o w _ _ κ _ hk 1 (by norm_num) 2 (by decide : oddCopyIdx 1 = 2) (by norm_num : 2 < 4) (texV2 (fracEven u2)) (((fracEven u2).num, -(fracEven u2).den)) (by ext <;> (simp [altOddD, cofW, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, hph, hp, hq]; try ring)) (by ext <;> (simp [altOddAff, cafW, affS, SurgicalAlt.coeffAffine, SurgicalAlt.altP0Coeff, offsetA, hph, hp, hq]; try ring)) _
          (fun x hx => kept_of _ 1 x (mem_img _ _ _ _ (by ext <;> (simp [cofW, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, hph, hp, hq]; try ring)) (hdO ▸ in_vRev hRP _ x hx))
            (fun j hj _ _ => by interval_cases j; exact hx2 x hx)))
    have ea : altRevVAnchor D.anc w = 0 := by
      simp only [altRevVAnchor, hc0, SurgicalAlt.altOffsetS]
      ext <;> simp [hph]
    exact ⟨by rw [ea]; exact Rr, _, Rv⟩

/-! ### The corrected even alternate children -/

open FLatticePaper.Tiles.AltCorrectedNodeEven (evenCopies evenCopyIdx)

theorem valsE_Q (o : PartialOdometer) (w : Word) (oP oQ : GInt → ℤ) (κ : ℕ → ℤ) (K : ℕ → Set GInt)
    (hk : ∀ i < 6, ∀ x ∈ K i, o.val x = placedAltEven w oP oQ (fun _ => 0) (evenCopyIdx i) x + κ i)
    (i : ℕ) (hi6 : i < 6) (j : ℕ) (hj : evenCopyIdx i = j) (hj4 : j < 4) (off aff : GInt)
    (ho : (altEvenD w).getD j 0 = off) (ha : (altEvenAff w).getD j 0 = aff)
    (ts : List (ZTile × GInt)) (hin : ∀ x ∈ placedSites ts, x ∈ K i) :
    ∀ x ∈ placedSites ts, o.val x = GlueRespectsStd.pl oQ off aff (κ i) x := by
  intro x hx
  rw [hk i hi6 x (hin x hx), hj]
  simp only [placedAltEven, if_pos hj4, ho, ha, GlueRespectsStd.pl, ClosedPathSum.dot2]
  ring

theorem valsE_P (o : PartialOdometer) (w : Word) (oP oQ : GInt → ℤ) (κ : ℕ → ℤ) (K : ℕ → Set GInt)
    (hk : ∀ i < 6, ∀ x ∈ K i, o.val x = placedAltEven w oP oQ (fun _ => 0) (evenCopyIdx i) x + κ i)
    (i : ℕ) (hi6 : i < 6) (j : ℕ) (hj : evenCopyIdx i = j) (hj4 : 4 ≤ j) (hj6 : j < 6) (off aff : GInt)
    (ho : (altEvenR w).getD (j - 4) 0 = off) (ha : (altEvenAff w).getD j 0 = aff)
    (ts : List (ZTile × GInt)) (hin : ∀ x ∈ placedSites ts, x ∈ K i) :
    ∀ x ∈ placedSites ts, o.val x = GlueRespectsStd.pl oP off aff (κ i) x := by
  intro x hx
  rw [hk i hi6 x (hin x hx), hj]
  simp only [placedAltEven, if_neg (show ¬ j < 4 by omega), ho, ha, GlueRespectsStd.pl, ClosedPathSum.dot2]
  ring

/-- **`AltEvenGlueRespects` from the block exclusions.** -/
theorem altEvenGlueRespects_of (D : JointData) (hex : AltCorrectedExcl.AltCorrectedBlockExclEven) :
    AltCorrectedWeakRoute.AltEvenGlueRespects D := by
  intro hS hA hAB hAnc hlS f w o hg hw hc _ ⟨u1, u2, κ, hreg, hk⟩
  have hl1 : u1.length < w.length := JointInduction.regsAt_lt w u1 (Or.inl (by rw [hreg]))
  have hl2 : u2.length < w.length := JointInduction.regsAt_lt w u2 (Or.inr (by rw [hreg]))
  rw [JointRot.below_of_lt f w u1 hl1, JointRot.below_of_lt f w u2 hl2] at hk
  obtain ⟨hS1, -⟩ := hg u1 hl1
  obtain ⟨hS2, -⟩ := hg u2 hl2
  have hRP := (WeakStepAssembly.slice_respects D f u1 hS1).1
  have hRQ := (WeakStepAssembly.slice_respects D f u2 hS2).2
  have hdO : (f u1).tOdd.dom = oddTile u1 := by rw [(WeakStepAssembly.slice_domains D f u1 hS1).1, hS]; rfl
  have hdE : (f u2).tEven.dom = evenTile u2 := by rw [(WeakStepAssembly.slice_domains D f u2 hS2).2, hS]; rfl
  obtain ⟨⟨βP, hzP⟩, -⟩ := TileSlopeZeroPaper.tileSlopeZero_paper D hS hA f w.length hg u1 hl1
  obtain ⟨-, ⟨βQ, hzQ⟩⟩ := TileSlopeZeroPaper.tileSlopeZero_paper D hS hA f w.length hg u2 hl2
  have hNP := GlueRespectsAll.normal_of _ βP hzP
  have hNQ := GlueRespectsAll.normal_of _ βQ hzQ
  have RP := GlueRegister.regData_odd u1 _ _ hRP βP hNP
  have RQ := GlueRegister.regData_even u2 _ _ hRQ βQ hNQ
  have hp : (parentsAt w).odd = fracOdd u1 := (WeakStepAssembly.regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (WeakStepAssembly.regsAt_parents w).2 u2 (by rw [hreg])
  have ea : altFwdHAnchor D.anc w = 0 := (hAnc w).1
  rw [ea]
  obtain ⟨hexE, hexO⟩ := hex w u1 u2 hw hc hreg
  by_cases hph : phase w = 1
  · obtain ⟨hx2, hx5⟩ := hexO hph
    have Rh := AltGlueRespects.evenAlt_h_of w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ o.val (κ 4) (κ 0)
        (valsE_P o w _ _ κ _ hk 4 (by norm_num) 4 (by decide : evenCopyIdx 4 = 4) (by norm_num : 4 ≤ 4) (by norm_num : 4 < 6) (0) (0) (by ext <;> (simp [altEvenR, cofW, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, hph, hp, hq]; try ring)) (by ext <;> (simp [altEvenAff, cafW, SurgicalAlt.coeffAffine, SurgicalAlt.altQ0Coeff, hph, hp, hq]; try ring)) _
          (fun x hx => kept_of _ 4 x (mem_img _ _ _ _ (by ext <;> (simp [cofW, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, hph, hp, hq]; try ring)) (hdO ▸ in_h hRP _ x hx))
            (fun j hj hf _ => by simp at hf; omega)))
        (valsE_Q o w _ _ κ _ hk 0 (by norm_num) 0 (by decide : evenCopyIdx 0 = 0) (by norm_num : 0 < 4) (texV1Odd (fracOdd u1)) (0) (by ext <;> (simp [altEvenD, cofW, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, hph, hp, hq]; try ring)) (by ext <;> (simp [altEvenAff, cafW, SurgicalAlt.coeffAffine, SurgicalAlt.altQ0Coeff, hph, hp, hq]; try ring)) _
          (fun x hx => kept_of _ 0 x (mem_img _ _ _ _ (by ext <;> (simp [cofW, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, hph, hp, hq]; try ring)) (hdE ▸ in_h hRQ _ x hx))
            (fun j hj => absurd hj (Nat.not_lt_zero j))))
    have Rr := AltGlueRespects.evenAlt_hRev_of w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ o.val (κ 2) (κ 5)
        (valsE_Q o w _ _ κ _ hk 2 (by norm_num) 3 (by decide : evenCopyIdx 2 = 3) (by norm_num : 3 < 4) (texV2 (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2)) (((fracOdd u1).num, -(fracOdd u1).den) + ((fracOdd u1).num, -(fracOdd u1).den)) (by ext <;> (simp [altEvenD, cofW, shiftQ, altShifts, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, hph, hp, hq]; try ring)) (by ext <;> (simp [altEvenAff, cafW, affS, offsetA, SurgicalAlt.coeffAffine, SurgicalAlt.altQ0Coeff, hph, hp, hq]; try ring)) _
          (fun x hx => kept_of _ 2 x (mem_img _ _ _ _ (by ext <;> (simp [cofW, shiftQ, altShifts, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, hph, hp, hq]; try ring)) (hdE ▸ in_hRev hRQ RQ _ x hx))
            (fun j hj _ hd => by interval_cases j; exacts [hx2 x hx, absurd (Or.inr ⟨rfl, rfl⟩) hd])))
        (valsE_P o w _ _ κ _ hk 5 (by norm_num) 5 (by decide : evenCopyIdx 5 = 5) (by norm_num : 4 ≤ 5) (by norm_num : 5 < 6) (texV2 (fracOdd u1) + texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracEven u2)) (((fracOdd u1).num, -(fracOdd u1).den) + ((fracEven u2).num, -(fracEven u2).den)) (by ext <;> (simp [altEvenR, cofW, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, hph, hp, hq]; try ring)) (by ext <;> (simp [altEvenAff, cafW, SurgicalAlt.coeffAffine, SurgicalAlt.altQ0Coeff, hph, hp, hq]; try ring)) _
          (fun x hx => kept_of _ 5 x (mem_img _ _ _ _ (by ext <;> (simp [cofW, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, hph, hp, hq]; try ring)) (hdO ▸ in_hRev hRP RP _ x hx))
            (fun j hj hf _ => by interval_cases j <;> first | exact hx5 x hx | simp at hf)))
    exact ⟨Rh, _, Rr⟩
  · obtain ⟨hx5, hx2⟩ := hexE hph
    have Rh := AltGlueRespects.evenAlt_h_ef w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ o.val (κ 0) (κ 4)
        (valsE_Q o w _ _ κ _ hk 0 (by norm_num) 0 (by decide : evenCopyIdx 0 = 0) (by norm_num : 0 < 4) (0) (0) (by ext <;> (simp [altEvenD, cofW, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, hph, hp, hq]; try ring)) (by ext <;> (simp [altEvenAff, cafW, SurgicalAlt.coeffAffine, SurgicalAlt.altQ0Coeff, hph, hp, hq]; try ring)) _
          (fun x hx => kept_of _ 0 x (mem_img _ _ _ _ (by ext <;> (simp [cofW, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, hph, hp, hq]; try ring)) (hdE ▸ in_h hRQ _ x hx))
            (fun j hj => absurd hj (Nat.not_lt_zero j))))
        (valsE_P o w _ _ κ _ hk 4 (by norm_num) 4 (by decide : evenCopyIdx 4 = 4) (by norm_num : 4 ≤ 4) (by norm_num : 4 < 6) (texV1Even (fracEven u2)) (0) (by ext <;> (simp [altEvenR, cofW, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, hph, hp, hq]; try ring)) (by ext <;> (simp [altEvenAff, cafW, SurgicalAlt.coeffAffine, SurgicalAlt.altQ0Coeff, hph, hp, hq]; try ring)) _
          (fun x hx => kept_of _ 4 x (mem_img _ _ _ _ (by ext <;> (simp [cofW, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, hph, hp, hq]; try ring)) (hdO ▸ in_h hRP _ x hx))
            (fun j hj hf _ => by simp at hf; omega)))
    have Rr := AltGlueRespects.evenAlt_hRev_ef w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ o.val (κ 5) (κ 2)
        (valsE_P o w _ _ κ _ hk 5 (by norm_num) 5 (by decide : evenCopyIdx 5 = 5) (by norm_num : 4 ≤ 5) (by norm_num : 5 < 6) (texV2 (fracEven u2) + texV2 (fracOdd u1) + -texV1Even (fracEven u2)) (((fracOdd u1).num, -(fracOdd u1).den) + ((fracEven u2).num, -(fracEven u2).den)) (by ext <;> (simp [altEvenR, cofW, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, hph, hp, hq]; try ring)) (by ext <;> (simp [altEvenAff, cafW, SurgicalAlt.coeffAffine, SurgicalAlt.altQ0Coeff, hph, hp, hq]; try ring)) _
          (fun x hx => kept_of _ 5 x (mem_img _ _ _ _ (by ext <;> (simp [cofW, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, hph, hp, hq]; try ring)) (hdO ▸ in_hRev hRP RP _ x hx))
            (fun j hj hf _ => by interval_cases j <;> first | exact hx5 x hx | simp at hf)))
        (valsE_Q o w _ _ κ _ hk 2 (by norm_num) 3 (by decide : evenCopyIdx 2 = 3) (by norm_num : 3 < 4) (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV2 (fracOdd u1) + -texV1Even (fracEven u2)) (((fracOdd u1).num, -(fracOdd u1).den) + ((fracOdd u1).num, -(fracOdd u1).den)) (by ext <;> (simp [altEvenD, cofW, shiftQ, altShifts, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, hph, hp, hq]; try ring)) (by ext <;> (simp [altEvenAff, cafW, affS, offsetA, SurgicalAlt.coeffAffine, SurgicalAlt.altQ0Coeff, hph, hp, hq]; try ring)) _
          (fun x hx => kept_of _ 2 x (mem_img _ _ _ _ (by ext <;> (simp [cofW, shiftQ, altShifts, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, hph, hp, hq]; try ring)) (hdE ▸ in_hRev hRQ RQ _ x hx))
            (fun j hj _ hd => by interval_cases j; exacts [hx2 x hx, absurd (Or.inr ⟨rfl, rfl⟩) hd])))
    exact ⟨Rh, _, Rr⟩

/-! ### The respects clause at the corrected alternate children -/

/-- **`AltOddGlueRespects`**, from the block exclusions `AltCorrectedExcl.altCorrectedBlockExclOdd`. -/
theorem altOddGlueRespects_paper (D : JointData) : AltCorrectedWeakRoute.AltOddGlueRespects D :=
  altOddGlueRespects_of D AltCorrectedExcl.altCorrectedBlockExclOdd

/-- **`AltEvenGlueRespects`**, from the block exclusions `AltCorrectedExcl.altCorrectedBlockExclEven`. -/
theorem altEvenGlueRespects_paper (D : JointData) : AltCorrectedWeakRoute.AltEvenGlueRespects D :=
  altEvenGlueRespects_of D AltCorrectedExcl.altCorrectedBlockExclEven

/-- **The weak alternates at the corrected alternate children** (`AltCorrectedWeakInput`), with no remaining input. -/
theorem altCorrectedWeakInput_paper (D : JointData) : WeakAltStepAssembly.AltCorrectedWeakInput D :=
  AltCorrectedWeakRoute.altCorrectedWeakInput_of D (altOddGlueRespects_paper D) (altEvenGlueRespects_paper D)

end FLatticePaper.Tiles.AltCorrectedRespects
