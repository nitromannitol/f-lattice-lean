import FLatticePaper.Tiles.JointFamilyPaper
import FLatticePaper.Tiles.AltGlueRespects

/-! # Selected vertical strings of odd alternate copies

The two forward and two reversed vertical blocks give the anchored half-string respects condition. -/

namespace FLatticePaper.Tiles.WeakAltOddSelectedRespects

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.JointInduction FLatticePaper.Tiles.JointFamilyPaper
open FLatticePaper.Tiles.ClosedPathAlt
open FLatticePaper.Tiles.SurgicalWeak (regsAt)
open FLatticePaper.Tiles.SurgicalAlt (RespectsHalfV altRevVAnchor)
open FLatticePaper.Tiles.SiteStrings (hWordOf vWordOf)
open FLatticePaper.Tiles.StandardClause (fracOdd fracEven)

/-- The physical offset of an odd alternate copy in the original offset order. -/
def oddOffset (w : Word) (i : ℕ) : Site :=
  if i < 4 then (altOddD w).getD i 0 else (altOddR w).getD (i - 4) 0

/-- The field of an odd alternate copy with its original-order constant. -/
def oddField (w : Word) (P Q : PartialOdometer) (κ : ℕ → ℤ) (i : ℕ) (x : Site) : ℤ :=
  placedAltOdd w P.val Q.val (fun _ => 0) i x + κ i

/-- The forward vertical sites of a placed odd parent. -/
def pForward (w u : Word) (i : ℕ) : Set Site :=
  {x | x ∈ placedSites (vStringAt (vWordOf u false) (texV1Odd (fracOdd u) - (1, 1) + oddOffset w i))}

/-- The reversed vertical sites of a placed odd parent. -/
def pReverse (w u : Word) (i : ℕ) : Set Site :=
  {x | x ∈ placedSites (vRevStringAt (vWordOf u false).reverse (oddOffset w i))}

/-- The forward vertical sites of a placed even parent. -/
def qForward (w u : Word) (i : ℕ) : Set Site :=
  {x | x ∈ placedSites (vStringAt (vWordOf u true) (texV1Even (fracEven u) - (1, 1) + oddOffset w i))}

/-- The reversed vertical sites of a placed even parent. -/
def qReverse (w u : Word) (i : ℕ) : Set Site :=
  {x | x ∈ placedSites (vRevStringAt (vWordOf u true).reverse (oddOffset w i))}

/-- Agreement on the four selected vertical blocks, with constants indexed in the original order. -/
def SelectedOddValues (w u1 u2 : Word) (P Q : PartialOdometer) (κ : ℕ → ℤ) (g : Site → ℤ) : Prop :=
  if phase w = 1 then
    (∀ x ∈ pReverse w u1 1, g x = oddField w P Q κ 1 x) ∧
    (∀ x ∈ pForward w u1 2, g x = oddField w P Q κ 2 x) ∧
    (∀ x ∈ qForward w u2 4, g x = oddField w P Q κ 4 x) ∧
    (∀ x ∈ qReverse w u2 5, g x = oddField w P Q κ 5 x)
  else
    (∀ x ∈ pForward w u1 1, g x = oddField w P Q κ 1 x) ∧
    (∀ x ∈ pReverse w u1 2, g x = oddField w P Q κ 2 x) ∧
    (∀ x ∈ qReverse w u2 4, g x = oddField w P Q κ 4 x) ∧
    (∀ x ∈ qForward w u2 5, g x = oddField w P Q κ 5 x)

/-- An odd-parent placed field in the affine form used by the string lemmas. -/
theorem oddField_p (w : Word) (P Q : PartialOdometer) (κ : ℕ → ℤ) (i : ℕ) (hi : i < 4)
    (off aff : Site) (ho : (altOddD w).getD i 0 = off) (ha : (altOddAff w).getD i 0 = aff) (x : Site) :
    oddField w P Q κ i x = GlueRespectsStd.pl P.val off aff (κ i) x := by
  simp only [oddField, placedAltOdd, if_pos hi, ho, ha, GlueRespectsStd.pl, ClosedPathSum.dot2]
  ring

/-- An even-parent placed field in the affine form used by the string lemmas. -/
theorem oddField_q (w : Word) (P Q : PartialOdometer) (κ : ℕ → ℤ) (i : ℕ) (hi : 4 ≤ i)
    (off aff : Site) (ho : (altOddR w).getD (i - 4) 0 = off) (ha : (altOddAff w).getD i 0 = aff) (x : Site) :
    oddField w P Q κ i x = GlueRespectsStd.pl Q.val off aff (κ i) x := by
  simp only [oddField, placedAltOdd, if_neg (show ¬ i < 4 by omega), ho, ha, GlueRespectsStd.pl, ClosedPathSum.dot2]
  ring

/-- The four selected odd-copy values imply vertical respects at the paper's reversed anchor. -/
theorem paper_odd_selected_respectsHalfV (f : Word → JSlice) (w u1 u2 : Word) (g : Site → ℤ) (κ : ℕ → ℤ)
    (hg : GoodBelow paperJointData f w.length) (hreg : regsAt w = (some u1, some u2))
    (hsel : SelectedOddValues w u1 u2 (f u1).tOdd (f u2).tEven κ g) :
    RespectsHalfV (altRevVAnchor paperJointData.anc w) (vWordOf w false) g := by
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
  have hc0 : paperJointData.anc.cHat w false = 0 := (paper_anc w).2
  by_cases hph : phase w = 1
  · simp only [SelectedOddValues, if_pos hph] at hsel
    obtain ⟨h1, h2, h4, h5⟩ := hsel
    obtain ⟨hD, hR, hAf, hSh⟩ := altOdd_of w hph
    have ho1 : (altOddD w).getD 1 0 = texV2 (fracOdd u1) + -texV1Even (fracEven u2) := by
      simp [hD, hSh, hp, hq, add_comm]
    have ho2 : (altOddD w).getD 2 0 = texV1Even (fracEven u2) + texV2 (fracEven u2) := by simp [hD, hq]
    have ho4 : (altOddR w).getD 0 0 = texV1Odd (fracOdd u1) := by simp [hR, hp]
    have ho5 : (altOddR w).getD 1 0 = texV2 (fracOdd u1) + texV2 (fracOdd u1) + -texV1Even (fracEven u2) := by
      simp [hR, hp, hq, sub_eq_add_neg]
    have ha1 : (altOddAff w).getD 1 0 = ((fracOdd u1).num, -(fracOdd u1).den) := by simp [hAf, hp]
    have ha2 : (altOddAff w).getD 2 0 = ((fracEven u2).num, -(fracEven u2).den) := by simp [hAf, hq]
    have ha4 : (altOddAff w).getD 4 0 = 0 := by simp [hAf]
    have ha5 : (altOddAff w).getD 5 0 =
        ((fracOdd u1).num, -(fracOdd u1).den) + ((fracOdd u1).num, -(fracOdd u1).den) := by simp [hAf, hp]
    have v1 : ∀ x ∈ placedSites (vRevStringAt (vWordOf u1 false).reverse
        (texV2 (fracOdd u1) + -texV1Even (fracEven u2))),
        g x = GlueRespectsStd.pl (f u1).tOdd.val (texV2 (fracOdd u1) + -texV1Even (fracEven u2))
          ((fracOdd u1).num, -(fracOdd u1).den) (κ 1) x := by
      intro x hx
      have hm : x ∈ pReverse w u1 1 := by simpa only [pReverse, Set.mem_setOf_eq, oddOffset, if_pos (show 1 < 4 by decide), ho1] using hx
      rw [h1 x hm]
      exact oddField_p w _ _ κ 1 (by decide) _ _ ho1 ha1 x
    have v2 : ∀ x ∈ placedSites (vStringAt (vWordOf u1 false)
        (texV1Odd (fracOdd u1) - (1, 1) + (texV1Even (fracEven u2) + texV2 (fracEven u2)))),
        g x = GlueRespectsStd.pl (f u1).tOdd.val (texV1Even (fracEven u2) + texV2 (fracEven u2))
          ((fracEven u2).num, -(fracEven u2).den) (κ 2) x := by
      intro x hx
      have hm : x ∈ pForward w u1 2 := by simpa only [pForward, Set.mem_setOf_eq, oddOffset, if_pos (show 2 < 4 by decide), ho2] using hx
      rw [h2 x hm]
      exact oddField_p w _ _ κ 2 (by decide) _ _ ho2 ha2 x
    have v4 : ∀ x ∈ placedSites (vStringAt (vWordOf u2 true)
        (texV1Even (fracEven u2) - (1, 1) + texV1Odd (fracOdd u1))),
        g x = GlueRespectsStd.pl (f u2).tEven.val (texV1Odd (fracOdd u1)) 0 (κ 4) x := by
      intro x hx
      have hm : x ∈ qForward w u2 4 := by simpa only [qForward, Set.mem_setOf_eq, oddOffset, if_neg (show ¬ 4 < 4 by decide), Nat.reduceSub, ho4] using hx
      rw [h4 x hm]
      exact oddField_q w _ _ κ 4 (by decide) _ _ ho4 ha4 x
    have v5 : ∀ x ∈ placedSites (vRevStringAt (vWordOf u2 true).reverse
        (texV2 (fracOdd u1) + texV2 (fracOdd u1) + -texV1Even (fracEven u2))),
        g x = GlueRespectsStd.pl (f u2).tEven.val (texV2 (fracOdd u1) + texV2 (fracOdd u1) + -texV1Even (fracEven u2))
          (((fracOdd u1).num, -(fracOdd u1).den) + ((fracOdd u1).num, -(fracOdd u1).den)) (κ 5) x := by
      intro x hx
      have hm : x ∈ qReverse w u2 5 := by simpa only [qReverse, Set.mem_setOf_eq, oddOffset, if_neg (show ¬ 5 < 4 by decide), Nat.reduceSub, ho5] using hx
      rw [h5 x hm]
      exact oddField_q w _ _ κ 5 (by decide) _ _ ho5 ha5 x
    have Rv := AltGlueRespects.oddAlt_v_of w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ g (κ 4) (κ 2) v4 v2
    have Rr := AltGlueRespects.oddAlt_vRev_of w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ g (κ 1) (κ 5) v1 v5
    have ea : altRevVAnchor paperJointData.anc w = 0 + (texV2 (fracOdd u1) + -texV1Even (fracEven u2)) := by
      simp only [altRevVAnchor, hc0, SurgicalAlt.altOffsetS, hph, beq_self_eq_true, if_true]
      ext <;> (simp [hp, hq]; try ring)
    exact ⟨by rw [ea]; exact Rr, _, Rv⟩
  · simp only [SelectedOddValues, if_neg hph] at hsel
    obtain ⟨h1, h2, h4, h5⟩ := hsel
    obtain ⟨hD, hR, hAf, hSh⟩ := altOdd_ef w hph
    have ho1 : (altOddD w).getD 1 0 =
        texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracOdd u1) := by
      simp [hD, hSh, hp, hq, add_comm, add_left_comm, add_assoc]
    have ho2 : (altOddD w).getD 2 0 = texV2 (fracEven u2) := by simp [hD, hq]
    have ho4 : (altOddR w).getD 0 0 = 0 := by simp [hR]
    have ho5 : (altOddR w).getD 1 0 =
        texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2) := by
      simp [hR, hp, hq]
    have ha1 : (altOddAff w).getD 1 0 = ((fracOdd u1).num, -(fracOdd u1).den) := by simp [hAf, hp]
    have ha2 : (altOddAff w).getD 2 0 = ((fracEven u2).num, -(fracEven u2).den) := by simp [hAf, hq]
    have ha4 : (altOddAff w).getD 4 0 = 0 := by simp [hAf]
    have ha5 : (altOddAff w).getD 5 0 =
        ((fracOdd u1).num, -(fracOdd u1).den) + ((fracOdd u1).num, -(fracOdd u1).den) := by simp [hAf, hp]
    have v1 : ∀ x ∈ placedSites (vStringAt (vWordOf u1 false)
        (texV1Odd (fracOdd u1) - (1, 1) +
          (texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracOdd u1)))),
        g x = GlueRespectsStd.pl (f u1).tOdd.val
          (texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracOdd u1))
          ((fracOdd u1).num, -(fracOdd u1).den) (κ 1) x := by
      intro x hx
      have hm : x ∈ pForward w u1 1 := by simpa only [pForward, Set.mem_setOf_eq, oddOffset, if_pos (show 1 < 4 by decide), ho1] using hx
      rw [h1 x hm]
      exact oddField_p w _ _ κ 1 (by decide) _ _ ho1 ha1 x
    have v2 : ∀ x ∈ placedSites (vRevStringAt (vWordOf u1 false).reverse (texV2 (fracEven u2))),
        g x = GlueRespectsStd.pl (f u1).tOdd.val (texV2 (fracEven u2))
          ((fracEven u2).num, -(fracEven u2).den) (κ 2) x := by
      intro x hx
      have hm : x ∈ pReverse w u1 2 := by simpa only [pReverse, Set.mem_setOf_eq, oddOffset, if_pos (show 2 < 4 by decide), ho2] using hx
      rw [h2 x hm]
      exact oddField_p w _ _ κ 2 (by decide) _ _ ho2 ha2 x
    have v4 : ∀ x ∈ placedSites (vRevStringAt (vWordOf u2 true).reverse 0),
        g x = GlueRespectsStd.pl (f u2).tEven.val 0 0 (κ 4) x := by
      intro x hx
      have hm : x ∈ qReverse w u2 4 := by simpa only [qReverse, Set.mem_setOf_eq, oddOffset, if_neg (show ¬ 4 < 4 by decide), Nat.reduceSub, ho4] using hx
      rw [h4 x hm]
      exact oddField_q w _ _ κ 4 (by decide) _ _ ho4 ha4 x
    have v5 : ∀ x ∈ placedSites (vStringAt (vWordOf u2 true)
        (texV1Even (fracEven u2) - (1, 1) +
          (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2)))),
        g x = GlueRespectsStd.pl (f u2).tEven.val
          (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2))
          (((fracOdd u1).num, -(fracOdd u1).den) + ((fracOdd u1).num, -(fracOdd u1).den)) (κ 5) x := by
      intro x hx
      have hm : x ∈ qForward w u2 5 := by simpa only [qForward, Set.mem_setOf_eq, oddOffset, if_neg (show ¬ 5 < 4 by decide), Nat.reduceSub, ho5] using hx
      rw [h5 x hm]
      exact oddField_q w _ _ κ 5 (by decide) _ _ ho5 ha5 x
    have Rv := AltGlueRespects.oddAlt_v_ef w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ g (κ 1) (κ 5) v1 v5
    have Rr := AltGlueRespects.oddAlt_vRev_ef w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ g (κ 4) (κ 2) v4 v2
    have ea : altRevVAnchor paperJointData.anc w = 0 := by
      simp only [altRevVAnchor, hc0, SurgicalAlt.altOffsetS]
      ext <;> simp [hph]
    exact ⟨by rw [ea]; exact Rr, _, Rv⟩

end FLatticePaper.Tiles.WeakAltOddSelectedRespects
