import FLatticePaper.Tiles.AltParentNear

/-! Alternate-parent comparisons at the first non-base prefix. -/

namespace FLatticePaper.Tiles.AltParentFirstExits

open FLatticePaper.Farey FLatticePaper.Tiles
open Standard SurgicalAlt JointFamily JointInduction JointRot TileCompatInputs

private abbrev oddPieces (D : JointData) (f : Word → JSlice) (w : Word) :=
  tileAltOddPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven)
    (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lOdd) w

private abbrev evenPieces (D : JointData) (f : Word → JSlice) (w : Word) :=
  tileAltEvenPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven)
    (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lEven) w

private theorem even_of_base (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (f : Word → JSlice) (w : Word)
    (hg : GoodBelow D f w.length) (hn : ¬ IsBase w) (hb : IsBase w.dropLast) :
    ∀ i < 6, PairCompat (evenPieces D f w) 6 i := by
  intro i hi
  cases w using List.reverseRecOn with
  | nil => exact (hn (Or.inl rfl)).elim
  | append_singleton v s =>
    rw [List.dropLast_concat] at hb
    rcases hb with rfl | h3 | h2
    · cases s
      · exact (AltParentBase.one D hS hA f hg i hi).2
      · exact (hn (Or.inr (Or.inr (by simp)))).elim
      · exact (hn (Or.inr (Or.inl (by simp)))).elim
    · obtain ⟨j,rfl⟩ : ∃ j, v = List.replicate j Digit.three :=
        ⟨v.length, List.eq_replicate_iff.mpr ⟨rfl,h3⟩⟩
      cases s with
      | one =>
        cases j with
        | zero => exact (AltParentBase.one D hS hA f hg i hi).2
        | succ k => exact AltParentStair.even_after_threes D hS hA f k true hg i hi
      | two =>
        cases j with
        | zero => exact (hn (Or.inr (Or.inr (by simp)))).elim
        | succ k => exact AltParentStair.even_after_threes D hS hA f k false hg i hi
      | three => exact (hn (by rw [← List.replicate_succ']; exact AltRotStep.isBase_replicate_three (j+1))).elim
    · obtain ⟨j,rfl⟩ : ∃ j, v = List.replicate j Digit.two :=
        ⟨v.length, List.eq_replicate_iff.mpr ⟨rfl,h2⟩⟩
      cases s with
      | one =>
        cases j with
        | zero => exact (AltParentBase.one D hS hA f hg i hi).2
        | succ k => exact AltParentNear.even_after_twos D hS hA f (k+1) (by omega) hg i hi
      | two => exact (hn (by rw [← List.replicate_succ']; exact AltRotStep.isBase_replicate_two (j+1))).elim
      | three => exact AltParentBase.even_after_three _ _ _ _ _ _ _ (by simp) i

/-- Both alternate children satisfy every seventh-entry comparison on exiting a base word. -/
theorem at_base_prefix (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (f : Word → JSlice) (w : Word)
    (hg : GoodBelow D f w.length) (hn : ¬ IsBase w) (hb : IsBase w.dropLast) (i : ℕ) (hi : i < 6) :
    PairCompat (oddPieces D f w) 6 i ∧ PairCompat (evenPieces D f w) 6 i := by
  have hs : GoodBelow D f (swapW w).length := by rwa [length_swapW]
  have hbs : IsBase (swapW w).dropLast := by rw [dropLast_swapW]; exact isBase_swapW hb
  have hr := TileCompatRotation.odd_parent_at_swap D hS hA f (swapW w) hs (nonbase_swap hn)
    (even_of_base D hS hA f _ hs (nonbase_swap hn) hbs)
  rw [swapW_swapW'] at hr
  exact ⟨hr i hi, even_of_base D hS hA f w hg hn hb i hi⟩

/-- The three even-child comparisons at one and two exits from non-base words suffice for the named input. -/
theorem input_of_nonbase_representatives (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond)
    (h : ∀ (f : Word → JSlice) (v : Word) (s : Digit), ¬ IsBase v → s = .one ∨ s = .two →
      GoodBelow D f (v ++ [s]).length → ∀ i ∈ [0,2,4], PairCompat (evenPieces D f (v ++ [s])) 6 i) :
    AltParentCompatInput D := by
  apply TileCompatRotation.altParentCompatInput_of_even D hS hA
  intro f w hg hn
  by_cases hb : IsBase w.dropLast
  · exact even_of_base D hS hA f w hg hn hb
  cases w using List.reverseRecOn with
  | nil => exact (hn (Or.inl rfl)).elim
  | append_singleton v s =>
    rw [List.dropLast_concat] at hb
    by_cases h3 : s = .three
    · subst s
      exact fun i _ => AltParentBase.even_after_three _ _ _ _ _ _ _ (by simp) i
    · apply (AltParentReflection.three_representatives D hS hA f _ hg hn).2
      exact h f v s hb (by cases s <;> simp_all) hg

end FLatticePaper.Tiles.AltParentFirstExits
