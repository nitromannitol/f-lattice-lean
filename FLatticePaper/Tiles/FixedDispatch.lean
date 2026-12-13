import FLatticePaper.Tiles.FixedOne
import FLatticePaper.Tiles.PrefixClassification

/-! # Fixed strands for mixed standard and alternate interfaces -/

namespace FLatticePaper.Tiles.FixedDispatch

open FLatticePaper.Farey FLatticePaper.Construction
open Standard SiteInduction SurgicalWeak ChildGlue ClosedPathCycle
open FixedNonbase MixedOverlapStrings PrefixClassification

/-- Each actual placed mixed pair has one opposite pair over its whole intersection. -/
def FixedInterface (w : Word) (P Q : List Site) : Prop :=
  ∀ u v : Word, regsAt w = (some u, some v) →
    (stateAt w).tOdd = oddTile u → (stateAt w).tEven = evenTile v →
    ∀ a ∈ P, ∀ b ∈ Q, FixedSites u v a b

/-- Fixed-strand interfaces of both standard children. -/
def FixedStandard (w : Word) : Prop :=
  FixedInterface w (oddP w) (oddQ w) ∧ FixedInterface w (evenP w) (evenQ w)

/-- Fixed-strand interfaces of the standard pieces in both alternate children. -/
def FixedAlternate (w : Word) : Prop :=
  let p := (parentsAt w).odd
  let q := (parentsAt w).even
  let flag := phase w == 1
  FixedInterface w (AltPieces.oddPOffs flag p q) (AltPieces.oddQOffs flag p q) ∧
    FixedInterface w (AltPieces.evenPOffs flag p q) (AltPieces.evenQOffs flag p q)

private theorem fixed_of_base (w : Word) (hw : IsBase w) (P Q : List Site) :
    FixedInterface w P Q := by
  intro u v hr
  exact (base_no_both_registers w hw u v hr).elim

/-- The first word with both actual registers has the two fixed interfaces. -/
theorem fixed_one : FixedStandard [Digit.one] := by
  constructor
  · intro u v hr _ _ a ha b hb
    simp only [regsAt, regRun, regStep, Prod.mk.injEq, Option.some.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨i, hi, rfl⟩ := exists_getD_of_mem _ ha
    obtain ⟨j, hj, rfl⟩ := exists_getD_of_mem _ hb
    rw [oddP_length] at hi
    rw [oddQ_length] at hj
    exact FixedOne.odd_one_sites ⟨i, hi⟩ ⟨j, hj⟩
  · intro u v hr _ _ a ha b hb
    simp only [regsAt, regRun, regStep, Prod.mk.injEq, Option.some.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨i, hi, rfl⟩ := exists_getD_of_mem _ ha
    obtain ⟨j, hj, rfl⟩ := exists_getD_of_mem _ hb
    rw [evenP_length] at hi
    rw [evenQ_length] at hj
    exact FixedOne.even_one_sites ⟨i, hi⟩ ⟨j, hj⟩

/-- The four positive-run exit families suffice for the all-word fixed standard interface. -/
theorem standard_all
    (three_one : ∀ k : ℕ, FixedStandard (List.replicate (k + 1) Digit.three ++ [Digit.one]))
    (three_two : ∀ k : ℕ, FixedStandard (List.replicate (k + 1) Digit.three ++ [Digit.two]))
    (two_one : ∀ k : ℕ, FixedStandard (List.replicate (k + 1) Digit.two ++ [Digit.one]))
    (two_three : ∀ k : ℕ, FixedStandard (List.replicate (k + 1) Digit.two ++ [Digit.three])) :
    ∀ w : Word, FixedStandard w := by
  intro w
  by_cases hw : IsBase w
  · exact ⟨fixed_of_base w hw _ _, fixed_of_base w hw _ _⟩
  by_cases hp : IsBase w.dropLast
  · rcases first_exit w hw hp with ⟨rfl, _⟩ | ⟨k, rfl, _⟩ | ⟨k, rfl, _⟩ |
      ⟨k, rfl, _⟩ | ⟨k, rfl, _⟩
    · exact fixed_one
    · exact three_one k
    · exact three_two k
    · exact two_one k
    · exact two_three k
  · constructor
    · intro u v hr _ _ a ha b hb
      exact FixedNonbase.odd_offsets_sites w u v hp hr a ha b hb
    · intro u v hr _ _ a ha b hb
      exact FixedNonbase.even_offsets_sites w u v hp hr a ha b hb

private theorem onSites_translate (u v : Word) (a b a' b' : Site) (k l : Fin 4)
    (he : a - b = a' - b') (hs : OnSites u v a' b' k l) : OnSites u v a b k l := by
  intro z hp hq
  let t := a - a'
  have ha : a = a' + t := by dsimp [t]; abel
  have hb : b = b' + t := by
    dsimp [t]
    rw [← sub_eq_zero, show b - (b' + (a - a')) = -((a - b) - (a' - b')) by abel,
      he, sub_self, neg_zero]
  have hp' := (AltItem5.shiftS_translate _ a a' t z ha).mp hp
  have hq' := (AltItem5.shiftS_translate _ b b' t z hb).mp hq
  have ep : z - t - a' = z - a := by rw [ha]; abel
  have eq : z - t - b' = z - b := by rw [hb]; abel
  simpa only [ep, eq] using hs (z - t) hp' hq'

private theorem fixed_translate (u v : Word) (a b a' b' : Site)
    (he : a - b = a' - b') (hs : FixedSites u v a' b') : FixedSites u v a b := by
  rcases hs with hs | hs | hs | hs
  · exact Or.inl (onSites_translate u v a b a' b' 0 2 he hs)
  · exact Or.inr (Or.inl (onSites_translate u v a b a' b' 2 0 he hs))
  · exact Or.inr (Or.inr (Or.inl (onSites_translate u v a b a' b' 1 3 he hs)))
  · exact Or.inr (Or.inr (Or.inr (onSites_translate u v a b a' b' 3 1 he hs)))

private theorem fixed_of_copies (w u v : Word) (a b : Site)
    (hs : FixedInterface w (oddP w) (oddQ w)) (hr : regsAt w = (some u, some v))
    (hp : (stateAt w).tOdd = oddTile u) (hq : (stateAt w).tEven = evenTile v)
    (h : (∀ z : Site, ¬ (z ∈ shift (stateAt w).tOdd a ∧ z ∈ shift (stateAt w).tEven b)) ∨
      ∃ a' ∈ oddP w, ∃ b' ∈ oddQ w, a - b = a' - b') : FixedSites u v a b := by
  rcases h with h | ⟨a', ha, b', hb, he⟩
  · left
    intro z za zb
    have hza : z ∈ shift (stateAt w).tOdd a := by
      rw [hp, Standard.mem_shift]
      exact (AltItem5.mem_shiftS_iff' _ _ _).mp za
    have hzb : z ∈ shift (stateAt w).tEven b := by
      rw [hq, Standard.mem_shift]
      exact (AltItem5.mem_shiftS_iff' _ _ _).mp zb
    exact (h z ⟨hza, hzb⟩).elim
  · exact fixed_translate u v a b a' b' he (hs u v hr hp hq a' ha b' hb)

/-- Fixed strands of the standard odd child transport to both actual alternate placements. -/
theorem alternate_of_standard_odd (w : Word) (hs : FixedInterface w (oddP w) (oddQ w)) :
    FixedAlternate w := by
  by_cases hw : IsBase w
  · exact ⟨fixed_of_base w hw _ _, fixed_of_base w hw _ _⟩
  constructor
  · intro u v hr hp hq a ha b hb
    exact fixed_of_copies w u v a b hs hr hp hq (AltItem5.copies_odd hw a ha b hb)
  · intro u v hr hp hq a ha b hb
    exact fixed_of_copies w u v a b hs hr hp hq (AltItem5.copies_even hw a ha b hb)

/-- Both alternate children at a nonbase predecessor have fixed mixed strands. -/
theorem alternate_nonbase_prefix (w : Word) (hw : ¬ IsBase w.dropLast) :
    FixedAlternate w := by
  apply alternate_of_standard_odd
  intro u v hr _ _ a ha b hb
  exact FixedNonbase.odd_offsets_sites w u v hw hr a ha b hb

/-- Both first alternate children have fixed mixed strands. -/
theorem alternate_one : FixedAlternate [Digit.one] :=
  alternate_of_standard_odd _ fixed_one.1

/-- Fixed standard mixed strands at every word transport to the alternate children. -/
theorem alternate_all (hs : ∀ w : Word, FixedStandard w) : ∀ w, FixedAlternate w :=
  fun w => alternate_of_standard_odd w (hs w).1

end FLatticePaper.Tiles.FixedDispatch
