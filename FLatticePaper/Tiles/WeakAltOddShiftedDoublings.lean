import FLatticePaper.Tiles.WeakAltEvenShiftedDoublings
import FLatticePaper.Tiles.WeakAltOddSelectedRespects

/-! The two placed shifted doublings of an odd weak alternate. -/

namespace FLatticePaper.Tiles.WeakAltOddShiftedDoublings

open FLatticePaper.Farey FLatticePaper.Construction
open JointFamily ClosedPathAlt
open SurgicalWeak SurgicalAlt
open SiteStrings (hWordOf vWordOf)
open WeakAltEvenShiftedDoublings
open WeakAltOddSelectedRespects (oddOffset oddField)
open WeakStepPaper (dblSecondA side_inside)

/-- The positive odd partial's vertical mark after the paper's phase flip. -/
def plusVertical (w : Word) : Side := if phase w = 1 then .vMinus else .vPlus

/-- The negative odd partial's vertical mark after the paper's phase flip. -/
def minusVertical (w : Word) : Side := if phase w = 1 then .vPlus else .vMinus

/-- The two signed shifted doublings with their prescribed sides and full partners. -/
def OddShiftedDoublings (w u : Word) (child P : PartialOdometer) (κ : ℕ → ℤ) : Prop :=
  let wh := hWordOf u false
  let wv := vWordOf u false
  let v := shiftP w
  let a := affS w
  let op := oddOffset w 0
  let om := oddOffset w 2
  let ap := (altOddAff w).getD 0 0
  let am := (altOddAff w).getD 2 0
  let kp := shiftConstant κ 0 1 a op
  let km := shiftConstant κ 2 3 a om
  ∃ dp dm : PartialOdometer,
    dp.val = localField child op ap (κ 0) ∧
    dm.val = localField child om am (κ 2) ∧
    (∀ x ∈ P.dom, dp.val x = P.val x) ∧
    (∀ x ∈ (dblSecondA P v a km).dom, dm.val x = (dblSecondA P v a km).val x) ∧
    IsWeakDoublingAlt false .hPlus (parentsAt w).odd.num (parentsAt w).odd.den true
      wh wv P.dom P.dom v P dp ∧
    IsWeakDoublingAlt true .hMinus (parentsAt w).odd.num (parentsAt w).odd.den true
      wh wv P.dom P.dom v P dm ∧
    PlacedOn child dp (↑(dp.dom.image (· + op)) : Set Site) op ap ∧
    PlacedOn child dm (↑(dm.dom.image (· + om)) : Set Site) om am ∧
    SecondRetained P.dom wh wv .hPlus P v a kp dp.val ∧
    SecondRetained P.dom wh wv (plusVertical w) P v a kp dp.val ∧
    FirstRetained P.dom wh wv .hMinus P dm.val ∧
    FirstRetained P.dom wh wv (minusVertical w) P dm.val

/-- The marked values of the odd partials and the full partners after rotation. -/
def OddDoublingValues (w u : Word) (child P : PartialOdometer) (κ : ℕ → ℤ) : Prop :=
  let wh := hWordOf u false
  let wv := vWordOf u false
  (∀ s, s = .hPlus ∨ s = plusVertical w → PhysicalSide child P wh wv s
    (oddOffset w 1) ((altOddAff w).getD 1 0) (κ 1)) ∧
  (∀ s, s = .hMinus ∨ s = minusVertical w → PhysicalSide child P wh wv s
    (oddOffset w 2) ((altOddAff w).getD 2 0) (κ 2)) ∧
  PhysicalFull child P (oddOffset w 0) ((altOddAff w).getD 0 0) (κ 0) ∧
  PhysicalFull child P (oddOffset w 3) ((altOddAff w).getD 3 0) (κ 3)

/-- The paired full and partial fields have the standard shift in their two charts. -/
theorem odd_doubling_charts (w : Word) :
    oddOffset w 1 = shiftP w + oddOffset w 0 ∧
    oddOffset w 3 = shiftP w + oddOffset w 2 ∧
    (altOddAff w).getD 1 0 = (altOddAff w).getD 0 0 + affS w ∧
    (altOddAff w).getD 3 0 = (altOddAff w).getD 2 0 + affS w := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The prescribed same-field values construct both exact shifted odd pieces. -/
theorem odd_shifted_doublings_of_values (w u : Word) (child P : PartialOdometer) (κ : ℕ → ℤ)
    (hR : RespectsAnchored P.dom (hWordOf u false) (vWordOf u false) P.val)
    (h : OddDoublingValues w u child P κ)
    (hD₀ : (P.dom ∪ P.dom.image (· + shiftP w)).image (· + oddOffset w 0) ⊆ child.dom)
    (hD₂ : (P.dom ∪ P.dom.image (· + shiftP w)).image (· + oddOffset w 2) ⊆ child.dom) :
    OddShiftedDoublings w u child P κ := by
  let wh := hWordOf u false
  let wv := vWordOf u false
  let v := shiftP w
  let a := affS w
  let op := oddOffset w 0
  let om := oddOffset w 2
  let ap := (altOddAff w).getD 0 0
  let am := (altOddAff w).getD 2 0
  let kp := shiftConstant κ 0 1 a op
  let km := shiftConstant κ 2 3 a om
  let gp := localField child op ap (κ 0)
  let gm := localField child om am (κ 2)
  have hin (s : Side) : SideIn P.dom wh wv s := side_inside P.dom wh wv P.val hR s
  obtain ⟨hpS, hmS, hpF, hmF⟩ := h
  obtain ⟨ho₁, ho₃, ha₁, ha₃⟩ := odd_doubling_charts w
  rw [ho₁, ha₁] at hpS
  rw [ho₃, ha₃] at hmF
  have hplus (s : Side) (hs : s = .hPlus ∨ s = plusVertical w) :
      SecondRetained P.dom wh wv s P v a kp gp := by
    simpa [kp, shiftConstant, gp] using second_retained_of_physical child P P.dom wh wv s
      op ap v a (κ 0) (κ 1) (hin s) (hpS s hs)
  have hminus (s : Side) (hs : s = .hMinus ∨ s = minusVertical w) :
      FirstRetained P.dom wh wv s P gm :=
    first_retained_of_physical child P P.dom wh wv s om am (κ 2) (hin s) (hmS s hs)
  have hp : ∀ x ∈ P.dom, gp x = P.val x := by
    intro x hx
    exact local_unshifted child P op ap (κ 0) x (hpF x hx)
  have hm : ∀ x ∈ (dblSecondA P v a km).dom, gm x = (dblSecondA P v a km).val x := by
    intro x hx
    change x ∈ P.dom.image (· + v) at hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    simpa [km, gm, shiftConstant] using local_shifted child P om am v a (κ 2) (κ 3) y (hmF y hy)
  let T := P.dom ∪ P.dom.image (· + v)
  let dp : PartialOdometer := ⟨T, gp⟩
  let dm : PartialOdometer := ⟨T, gm⟩
  have hdp : IsWeakDoublingAlt false .hPlus (parentsAt w).odd.num (parentsAt w).odd.den true
      wh wv P.dom P.dom v P dp := by
    exact second_copy_of_field_partial .hPlus _ _ true wh wv P P.dom v kp gp hp
      (hin _) (hplus .hPlus (Or.inl rfl)).2
  have hdm : IsWeakDoublingAlt true .hMinus (parentsAt w).odd.num (parentsAt w).odd.den true
      wh wv P.dom P.dom v P dm := by
    exact first_copy_of_field_partial .hMinus _ _ true wh wv P P.dom v km gm hm
      (hin _) (hin _) (hminus .hMinus (Or.inl rfl)).2
  refine ⟨dp, dm, rfl, rfl, hp, hm, hdp, hdm, ?_, ?_, hplus .hPlus (Or.inl rfl),
    hplus (plusVertical w) (Or.inr rfl), hminus .hMinus (Or.inl rfl),
    hminus (minusVertical w) (Or.inr rfl)⟩
  · exact WeakAltNode.placed_pullback child T op ap (κ 0) hD₀
  · exact WeakAltNode.placed_pullback child T om am (κ 2) hD₂

end FLatticePaper.Tiles.WeakAltOddShiftedDoublings
