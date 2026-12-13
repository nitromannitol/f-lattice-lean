import FLatticePaper.Tiles.SwapBaseInputAssembly
import FLatticePaper.Tiles.StackedFormDBase
import FLatticePaper.Tiles.ThreeOneEvenDispatch

/-! # First exits from the pure base words

The mixed-contact interfaces are vacuous at base words. Every first exit is
one of the five displayed word forms, with the length recorded explicitly.
-/

namespace FLatticePaper.Tiles.PrefixClassification

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue ClosedPathCycle

/-- The nonbase words whose immediate predecessor is a base word. -/
theorem first_exit (w : Word) (hw : ¬ IsBase w) (hp : IsBase w.dropLast) :
    (w = [Digit.one] ∧ w.length = 1) ∨
    (∃ k : ℕ, w = List.replicate (k + 1) Digit.three ++ [Digit.one] ∧ w.length = k + 2) ∨
    (∃ k : ℕ, w = List.replicate (k + 1) Digit.three ++ [Digit.two] ∧ w.length = k + 2) ∨
    (∃ k : ℕ, w = List.replicate (k + 1) Digit.two ++ [Digit.one] ∧ w.length = k + 2) ∨
    (∃ k : ℕ, w = List.replicate (k + 1) Digit.two ++ [Digit.three] ∧ w.length = k + 2) := by
  obtain ⟨u, d, rfl⟩ := AltPieces.exists_snoc_of_not_base hw
  have hu : IsBase u := by
    simpa only [List.dropLast_append_cons, List.dropLast_singleton, List.append_nil] using hp
  rcases SwapBaseInputAssembly.base_cases hu with h | ⟨n, hn, h⟩ | ⟨n, hn, h⟩
  · subst u
    cases d with
    | one => exact Or.inl ⟨rfl, rfl⟩
    | two =>
      exfalso
      apply hw
      exact Or.inr (Or.inr (by simp))
    | three =>
      exfalso
      apply hw
      exact Or.inr (Or.inl (by simp))
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
    subst u
    cases d with
    | one =>
      right; left
      exact ⟨k, rfl, by simp [List.length_append, Nat.add_assoc]⟩
    | two =>
      right; right; left
      exact ⟨k, rfl, by simp [List.length_append, Nat.add_assoc]⟩
    | three =>
      exfalso
      apply hw
      rw [← List.replicate_succ']
      exact AltRotStep.isBase_replicate_three _
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
    subst u
    cases d with
    | one =>
      right; right; right; left
      exact ⟨k, rfl, by simp [List.length_append, Nat.add_assoc]⟩
    | two =>
      exfalso
      apply hw
      rw [← List.replicate_succ']
      exact AltRotStep.isBase_replicate_two _
    | three =>
      right; right; right; right
      exact ⟨k, rfl, by simp [List.length_append, Nat.add_assoc]⟩

private theorem threes_odd_none (n : ℕ) :
    (regsAt (List.replicate n Digit.three)).1 = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', WeakStepPaper.regsAt_snoc]
    exact ih

private theorem twos_even_none (n : ℕ) :
    (regsAt (List.replicate n Digit.two)).2 = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', WeakStepPaper.regsAt_snoc]
    exact ih

/-- A base word has at least one initial register, including at the empty word. -/
theorem base_missing_register (w : Word) (hw : IsBase w) :
    (regsAt w).1 = none ∨ (regsAt w).2 = none := by
  rcases SwapBaseInputAssembly.base_cases hw with h | ⟨n, _, h⟩ | ⟨n, _, h⟩
  · subst w
    exact Or.inl rfl
  · rw [h]
    exact Or.inl (threes_odd_none n)
  · rw [h]
    exact Or.inr (twos_even_none n)

/-- A base word cannot have both registers represented by source words. -/
theorem base_no_both_registers (w : Word) (hw : IsBase w) (u v : Word) :
    regsAt w ≠ (some u, some v) := by
  intro h
  rcases base_missing_register w hw with h1 | h2
  · have he := congrArg Prod.fst h
    rw [h1] at he
    cases he
  · have he := congrArg Prod.snd h
    rw [h2] at he
    cases he

/-- The even-child shared-vertex analogue of `AltItem5.StackedMixedOdd`. -/
def StackedMixedEven (w : Word) : Prop :=
  ∀ u v : Word, regsAt w = (some u, some v) → (stateAt w).tOdd = oddTile u →
    (stateAt w).tEven = evenTile v →
    ∀ a ∈ MixedPieces.pOffsetsEven (phase w == 1) (parentsAt w).odd (parentsAt w).even,
    ∀ b ∈ MixedPieces.qOffsetsEven (phase w == 1) (parentsAt w).odd (parentsAt w).even,
    ∀ z ∈ AltItem5.sharedVerts (shift (cellTileOf (oddTile u)) a)
      (shift (cellTileOf (evenTile v)) b), AltItem5.OnStackedPair u v a b z

/-- The odd- and even-child mixed shared-vertex claims at a word. -/
def MixedPair (w : Word) : Prop := AltItem5.StackedMixedOdd w ∧ StackedMixedEven w

/-- Both mixed interfaces are vacuous at every base word. -/
theorem base_mixed_pair (w : Word) (hw : IsBase w) : MixedPair w := by
  constructor
  · intro u v hr
    exact (base_no_both_registers w hw u v hr).elim
  · intro u v hr
    exact (base_no_both_registers w hw u v hr).elim

/-- The mixed shared-vertex claims at every word from the remaining first-exit inputs. -/
theorem mixed_all
    (three_one_odd : ∀ k : ℕ,
      AltItem5.StackedMixedOdd (List.replicate (k + 1) Digit.three ++ [Digit.one]))
    (three_two : ∀ k : ℕ,
      MixedPair (List.replicate (k + 1) Digit.three ++ [Digit.two]))
    (two_one : ∀ k : ℕ,
      MixedPair (List.replicate (k + 1) Digit.two ++ [Digit.one]))
    (two_three : ∀ k : ℕ,
      MixedPair (List.replicate (k + 1) Digit.two ++ [Digit.three])) :
    ∀ w : Word, MixedPair w := by
  intro w
  by_cases hw : IsBase w
  · exact base_mixed_pair w hw
  by_cases hp : IsBase w.dropLast
  · rcases first_exit w hw hp with ⟨h, _⟩ | ⟨k, h, _⟩ | ⟨k, h, _⟩ |
      ⟨k, h, _⟩ | ⟨k, h, _⟩
    · rw [h]
      exact ⟨StackedFormDBase.stackedMixedOdd_one, StackedFormDBase.stackedMixedEven_one⟩
    · rw [h]
      exact ⟨three_one_odd k, ThreeOneEvenDispatch.stackedMixedEven_three_one k⟩
    · rw [h]
      exact three_two k
    · rw [h]
      exact two_one k
    · rw [h]
      exact two_three k
  · exact ⟨StackedFormD.stackedMixedOdd_input w hp, StackedFormD.stackedMixedEven_nonbase w hp⟩

/-- The standard odd-child shared-vertex claim needs only four first-exit inputs. -/
theorem odd_all
    (three_one : ∀ k : ℕ,
      AltItem5.StackedMixedOdd (List.replicate (k + 1) Digit.three ++ [Digit.one]))
    (three_two : ∀ k : ℕ,
      AltItem5.StackedMixedOdd (List.replicate (k + 1) Digit.three ++ [Digit.two]))
    (two_one : ∀ k : ℕ,
      AltItem5.StackedMixedOdd (List.replicate (k + 1) Digit.two ++ [Digit.one]))
    (two_three : ∀ k : ℕ,
      AltItem5.StackedMixedOdd (List.replicate (k + 1) Digit.two ++ [Digit.three])) :
    ∀ w : Word, AltItem5.StackedMixedOdd w := by
  intro w
  by_cases hw : IsBase w
  · exact (base_mixed_pair w hw).1
  by_cases hp : IsBase w.dropLast
  · rcases first_exit w hw hp with ⟨h, _⟩ | ⟨k, h, _⟩ | ⟨k, h, _⟩ |
      ⟨k, h, _⟩ | ⟨k, h, _⟩
    · rw [h]
      exact StackedFormDBase.stackedMixedOdd_one
    · rw [h]
      exact three_one k
    · rw [h]
      exact three_two k
    · rw [h]
      exact two_one k
    · rw [h]
      exact two_three k
  · exact StackedFormD.stackedMixedOdd_input w hp

/-- The odd alternate-child mixed shared-vertex claim. -/
def AlternateOdd (w : Word) : Prop :=
  ∀ u v : Word, regsAt w = (some u, some v) → (stateAt w).tOdd = oddTile u →
    (stateAt w).tEven = evenTile v →
    ∀ a ∈ AltPieces.oddPOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even,
    ∀ b ∈ AltPieces.oddQOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even,
    ∀ z ∈ AltItem5.sharedVerts (shift (cellTileOf (oddTile u)) a)
      (shift (cellTileOf (evenTile v)) b), AltItem5.OnStackedPair u v a b z

/-- The even alternate-child mixed shared-vertex claim. -/
def AlternateEven (w : Word) : Prop :=
  ∀ u v : Word, regsAt w = (some u, some v) → (stateAt w).tOdd = oddTile u →
    (stateAt w).tEven = evenTile v →
    ∀ a ∈ AltPieces.evenPOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even,
    ∀ b ∈ AltPieces.evenQOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even,
    ∀ z ∈ AltItem5.sharedVerts (shift (cellTileOf (oddTile u)) a)
      (shift (cellTileOf (evenTile v)) b), AltItem5.OnStackedPair u v a b z

/-- Both alternate mixed shared-vertex claims from the standard odd-child claim. -/
theorem alternate_item5 (standard_odd : ∀ w : Word, AltItem5.StackedMixedOdd w) :
    ∀ w : Word, AlternateOdd w ∧ AlternateEven w := by
  intro w
  by_cases hw : IsBase w
  · constructor <;> intro u v hr <;> exact (base_no_both_registers w hw u v hr).elim
  · exact ⟨AltItem5.item5_odd hw (standard_odd w), AltItem5.item5_even hw (standard_odd w)⟩

/-- The four odd first-exit inputs supply both alternate mixed shared-vertex claims. -/
theorem alternate_item5_of_first_exits
    (three_one : ∀ k : ℕ,
      AltItem5.StackedMixedOdd (List.replicate (k + 1) Digit.three ++ [Digit.one]))
    (three_two : ∀ k : ℕ,
      AltItem5.StackedMixedOdd (List.replicate (k + 1) Digit.three ++ [Digit.two]))
    (two_one : ∀ k : ℕ,
      AltItem5.StackedMixedOdd (List.replicate (k + 1) Digit.two ++ [Digit.one]))
    (two_three : ∀ k : ℕ,
      AltItem5.StackedMixedOdd (List.replicate (k + 1) Digit.two ++ [Digit.three])) :
    ∀ w : Word, AlternateOdd w ∧ AlternateEven w :=
  alternate_item5 (odd_all three_one three_two two_one two_three)

end FLatticePaper.Tiles.PrefixClassification
