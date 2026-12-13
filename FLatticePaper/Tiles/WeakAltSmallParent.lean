import FLatticePaper.Tiles.AltCorrectedExcl
import FLatticePaper.Tiles.AltShiftGeom

/-! Small-parent cases for alternate copy contacts. -/

namespace FLatticePaper.Tiles.WeakAltSmallParent

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles

private theorem nil_of_parent_den_add_eq_two (w : Word)
    (h : (parentsAt w).odd.den + (parentsAt w).even.den = 2) : w = [] := by
  have hp := (parentsAt_valid w).odd_bounds
  have hq := (parentsAt_valid w).even_bounds
  unfold Fraction.InUnitInterval at hp hq
  have ho := AltCorrectedExcl.odd_den_one w (by omega)
  have he := AltCorrectedExcl.even_den_one w (by omega)
  cases w with
  | nil => rfl
  | cons d ds =>
    have hmem : d ∈ d :: ds := List.mem_cons_self
    have hc := (ho d hmem).symm.trans (he d hmem)
    cases hc

/-- The odd register of denominator two was created from the initial pair, and the following steps preserve it. -/
theorem word_of_odd_den_two (w : Word) (h : (parentsAt w).odd.den = 2) :
    ∃ k : ℕ, w = Digit.one :: List.replicate k Digit.three ∨
      w = Digit.two :: List.replicate k Digit.three := by
  induction w using List.reverseRecOn with
  | nil =>
    change (1 : ℤ) = 2 at h
    omega
  | append_singleton v d ih =>
    rw [parentsAt_append_singleton] at h
    cases d with
    | one =>
      have h' : (parentsAt v).odd.den + (parentsAt v).even.den = 2 := by
        simpa [Parents.step, Parents.current, Parents.combine] using h
      have hv := nil_of_parent_den_add_eq_two v h'
      subst v
      exact ⟨0, Or.inl rfl⟩
    | two =>
      have h' : (parentsAt v).odd.den + (parentsAt v).even.den = 2 := by
        simpa [Parents.step, Parents.current, Parents.combine] using h
      have hv := nil_of_parent_den_add_eq_two v h'
      subst v
      exact ⟨0, Or.inr rfl⟩
    | three =>
      have h' : (parentsAt v).odd.den = 2 := by simpa [Parents.step] using h
      obtain ⟨k, he | he⟩ := ih h'
      · exact ⟨k + 1, Or.inl (by rw [he, List.replicate_succ']; rfl)⟩
      · exact ⟨k + 1, Or.inr (by rw [he, List.replicate_succ']; rfl)⟩

open SiteInduction

/-- A horizontal mark can meet the other full even-register copy only when the odd register is the initial half tile. -/
theorem small_parent_of_horizontal_contact (w : Word) (hw : ¬ Standard.IsBase w)
    (x : Site)
    (hX : -2 * ((parentsAt w).even.num + (parentsAt w).even.den) < tCo (parentsAt w).even x)
    (hQ : InH (parentsAt w).even
      (x - (if phase w = 1 then texV2 (parentsAt w).odd - texV1Odd (parentsAt w).odd
        else texV1Odd (parentsAt w).odd + texV2 (parentsAt w).odd))) :
    (parentsAt w).odd.den = 2 := by
  let p := (parentsAt w).odd
  let q := (parentsAt w).even
  let A := texV1Odd p
  let B := texV2 p
  let δ := if phase w = 1 then B - A else A + B
  obtain ⟨hp, hpD, hq, hqD, -, hqe, hdet⟩ := AltPieces.parents_facts hw
  change 0 < p.num at hp
  change p.num < p.den at hpD
  change 0 < q.num at hq
  change q.num < q.den at hqD
  change (q.num + q.den) % 2 = 0 at hqe
  change p.num * q.den - q.num * p.den = (if phase w = 1 then 1 else -1) at hdet
  have hC : 2 ≤ q.den - q.num := by omega
  have htB : tCo q B = -p.den * (q.den + q.num) - p.num * (q.den - q.num) := by
    simp only [tCo, B, texV2]
    ring
  have htA : tCo q A = -(2 : ℤ) * (p.num * q.den - q.num * p.den) := by
    simp only [tCo, A, texV1Odd]
    ring
  have htδ : tCo q δ = 2 - p.den * (q.den + q.num) - p.num * (q.den - q.num) := by
    dsimp [δ]
    split_ifs with hph
    · rw [AltShiftGeom.tCo_sub, htA, htB, hdet, if_pos hph]
      ring
    · rw [AltShiftGeom.tCo_add, htA, htB, hdet, if_neg hph]
      ring
  have hT := hQ.2.1
  change tCo q (x - δ) ≤ q.den + q.num - aOf q (decide (((x - δ).1 + (x - δ).2) % 2 = 0)) at hT
  have hnn : 0 ≤ aOf q (decide (((x - δ).1 + (x - δ).2) % 2 = 0)) := by
    unfold aOf
    split_ifs <;> simp_all <;> omega
  rw [AltShiftGeom.tCo_sub, htδ] at hT
  by_contra hp2
  have hp3 : 0 ≤ p.den - 3 := by
    change p.den ≠ 2 at hp2
    omega
  change -2 * (q.num + q.den) < tCo q x at hX
  nlinarith only [hX, hT, hnn,
    mul_nonneg hp3 (show 0 ≤ q.den + q.num by omega),
    mul_nonneg (show 0 ≤ p.num - 1 by omega) (show 0 ≤ q.den - q.num by omega), hC]

end FLatticePaper.Tiles.WeakAltSmallParent
