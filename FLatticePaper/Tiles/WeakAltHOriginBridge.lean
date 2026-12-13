import FLatticePaper.Tiles.WeakAltSmallParentGeometry
import FLatticePaper.Tiles.WeakAltSmallParentWords
import FLatticePaper.Tiles.WeakAltSmallParentRegisters
import FLatticePaper.Tiles.StdPseudoAnchoredSets

/-! Horizontal origins and contacts for the denominator-two parent families. -/

namespace FLatticePaper.Tiles.WeakAltHOriginBridge

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open SiteStrings WeakAltSmallParentGeometry WeakAltSmallParentWords WeakAltSmallParentRegisters

/-- The three origins and enlargement flags of a `qqp` block following a `p` at `(a,b)`. -/
def BlockOrigin (a b : ℤ) (j : ℕ) (o : (ℤ × ℤ) × Letter × Bool) : Prop :=
  o = ((a + 4 * (j : ℤ) + 1, b + 2 * (j : ℤ) + 1), .q, false) ∨
  o = ((a + 4 * (j : ℤ) + 2, b + 2 * (j : ℤ) + 2), .q, true) ∨
  o = ((a + 4 * (j : ℤ) + 4, b + 2 * (j : ℤ) + 2), .p, false)

private theorem origins_block_step (a b : ℤ) (tail : BinaryWord) :
    origins false false (some .p) (a, b) (block ++ tail) =
      ((a + 1, b + 1), .q, false) ::
      ((a + 2, b + 2), .q, true) ::
      ((a + 4, b + 2), .p, false) ::
      origins false false (some .p) (a + 4, b + 2) tail := by
  simp [block, origins, dxdy, add_assoc]

/-- Every origin in repeated `qqp` blocks has one of the three explicit positions and flags,
    or belongs to the suffix after all blocks. -/
theorem origins_blocks (r : ℕ) (tail : BinaryWord) : ∀ (a b : ℤ)
    (o : (ℤ × ℤ) × Letter × Bool),
    o ∈ origins false false (some .p) (a, b) ((List.replicate r block).flatten ++ tail) →
      (∃ j : ℕ, j < r ∧ BlockOrigin a b j o) ∨
      o ∈ origins false false (some .p) (a + 4 * (r : ℤ), b + 2 * (r : ℤ)) tail := by
  induction r with
  | zero =>
    intro a b o ho
    right
    simpa using ho
  | succ r ih =>
    intro a b o ho
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc, origins_block_step] at ho
    simp only [List.mem_cons] at ho
    rcases ho with hq | hq | hp | ho
    · left
      refine ⟨0, by omega, Or.inl ?_⟩
      simpa [BlockOrigin] using hq
    · left
      refine ⟨0, by omega, Or.inr (Or.inl ?_)⟩
      simpa [BlockOrigin] using hq
    · left
      refine ⟨0, by omega, Or.inr (Or.inr ?_)⟩
      simpa [BlockOrigin] using hp
    · rcases ih (a + 4) (b + 2) o ho with ⟨j, hj, he⟩ | ht
      · left
        refine ⟨j + 1, by omega, ?_⟩
        rcases he with he | he | he
        · left
          rw [he]
          congr 2 <;> push_cast <;> ring
        · right; left
          rw [he]
          congr 2 <;> push_cast <;> ring
        · right; right
          rw [he]
          congr 2 <;> push_cast <;> ring
      · right
        have hpos : (a + 4 + 4 * (r : ℤ), b + 2 + 2 * (r : ℤ)) =
            (a + 4 * ((r + 1 : ℕ) : ℤ), b + 2 * ((r + 1 : ℕ) : ℤ)) := by
          push_cast
          ext <;> simp <;> ring
        rw [← hpos]
        exact ht

/-- A site whose origin is in an even-first subsequent block lies in that block's cell cover. -/
private theorem even_block_cell (j : ℕ) (o : (ℤ × ℤ) × Letter × Bool)
    (ho : BlockOrigin 4 2 j o) (v : ℤ × ℤ) (hv : v ∈ baseSites o.2.1 o.2.2) :
    EvenBlock ((j : ℤ) + 1) (o.1.1 + v.1, o.1.2 + v.2) := by
  rcases ho with rfl | rfl | rfl
  · left
    refine ⟨v, hv, ?_⟩
    ext <;> dsimp <;> ring
  · right; left
    refine ⟨v, hv, ?_⟩
    ext <;> dsimp <;> ring
  · right; right
    refine ⟨v, hv, ?_⟩
    ext <;> dsimp <;> ring

/-- A site whose origin is in an odd-first block lies in that block's cell cover. -/
private theorem odd_block_cell (j : ℕ) (o : (ℤ × ℤ) × Letter × Bool)
    (ho : BlockOrigin (-1) (-1) j o) (v : ℤ × ℤ) (hv : v ∈ baseSites o.2.1 o.2.2) :
    OddBlock (j : ℤ) (o.1.1 + v.1, o.1.2 + v.2) := by
  rcases ho with rfl | rfl | rfl
  · left
    refine ⟨v, hv, ?_⟩
    ext <;> dsimp <;> ring
  · right; left
    refine ⟨v, hv, ?_⟩
    ext <;> dsimp <;> ring
  · right; right
    refine ⟨v, hv, ?_⟩
    ext <;> dsimp <;> ring

/-- Every site of the actual even-first horizontal string lies in the asserted cell cover. -/
theorem even_h_cover (r : ℕ) (z : ℤ × ℤ)
    (hz : z ∈ placedSites (hStringAt (hWordOf (Digit.two :: List.replicate r Digit.three) true) 0)) :
    EvenInitial z ∨ ∃ j : ℤ, 1 ≤ j ∧ EvenBlock j z := by
  have hsites := (StdPseudoAnchoredSets.placed_hStringAt_iff _ z).1 hz
  rw [even_word] at hsites
  clear hz
  unfold stringSites startPos at hsites
  simp only [Bool.false_eq_true, if_false] at hsites
  simp only [List.cons_append, List.nil_append, origins, dxdy, List.flatMap_cons,
    List.mem_append, List.mem_flatMap, List.mem_map] at hsites
  rcases hsites with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ |
      ⟨v, hv, rfl⟩ | ⟨o, ho, v, hv, rfl⟩
  · left; left; exact ⟨v, hv, rfl⟩
  · left; right; left; exact ⟨v, hv, rfl⟩
  · left; right; right; left; exact ⟨v, hv, rfl⟩
  · left; right; right; right; exact ⟨v, hv, rfl⟩
  · have ho' := origins_blocks r [] 4 2 o (by simpa using ho)
    rcases ho' with ⟨j, hj, hjp⟩ | hnil
    · right
      refine ⟨(j : ℤ) + 1, by omega, ?_⟩
      exact even_block_cell j o hjp v hv
    · simp [origins] at hnil

/-- Every site of the actual odd-first horizontal string lies in the asserted cell cover. -/
theorem odd_h_cover (r : ℕ) (z : ℤ × ℤ)
    (hz : z ∈ placedSites (hStringAt (hWordOf (Digit.one :: List.replicate r Digit.three) true) 0)) :
    (∃ j : ℤ, 0 ≤ j ∧ 2 * j ≤ (2 * ((r : ℤ) + 1) + 1) - 3 ∧ OddBlock j z) ∨
      OddFinal ((r : ℤ) + 1) z := by
  have hsites := (StdPseudoAnchoredSets.placed_hStringAt_iff _ z).1 hz
  rw [odd_word] at hsites
  clear hz
  have hfirst :
      origins false false none (0, 0) ((List.replicate (r + 1) block).flatten ++ [Letter.q, Letter.p]) =
      origins false false (some .p) (-1, -1) ((List.replicate (r + 1) block).flatten ++ [Letter.q, Letter.p]) := by
    simp [List.replicate_succ, block, origins, dxdy]
  unfold stringSites startPos at hsites
  simp only [Bool.false_eq_true, if_false] at hsites
  rw [hfirst] at hsites
  obtain ⟨o, ho, hmap⟩ := List.mem_flatMap.mp hsites
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hmap
  rcases origins_blocks (r + 1) [Letter.q, Letter.p] (-1) (-1) o ho with ⟨j, hj, hjp⟩ | ht
  · left
    refine ⟨(j : ℤ), by omega, ?_, odd_block_cell j o hjp v hv⟩
    omega
  · right
    simp only [origins, dxdy, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl
    · left
      refine ⟨v, hv, ?_⟩
      ext <;> simp
    · right
      refine ⟨v, hv, ?_⟩
      ext <;> simp

/-- Even-first horizontal contact lies at `(5,5)`, using the actual normalized register domain. -/
theorem even_h_contact (r : ℕ) (q : Fraction) (z : ℤ × ℤ)
    (hq : q = (parentsAt (Digit.two :: List.replicate (r + 1) Digit.three)).even)
    (hz : z ∈ placedSites (hStringAt (hWordOf (Digit.two :: List.replicate r Digit.three) true) 0))
    (hcopy : z - (3, 5) ∈ Standard.evenTile (Digit.two :: List.replicate r Digit.three))
    (hQ : SiteInduction.InH q (z - (3, 5))) : z = (5, 5) := by
  let n : ℤ := 2 * ((r : ℤ) + 1) + 1
  have hn : 3 ≤ n := by dsimp [n]; omega
  have hnum : q.num = n := by rw [hq, parents_two_three]; dsimp [n]
  have hden : q.den = 2 * n - 1 := by rw [hq, parents_two_three]; dsimp [n]; ring
  exact even_contact_singleton q n hn hnum hden z (even_h_cover r z hz)
    (shifted_even_register_y _ z hcopy) hQ

/-- Odd-first horizontal contact is empty on the actual marked string. -/
theorem odd_h_contact (r : ℕ) (q : Fraction) (z : ℤ × ℤ)
    (hq : q = (parentsAt (Digit.one :: List.replicate (r + 1) Digit.three)).even)
    (hz : z ∈ placedSites (hStringAt (hWordOf (Digit.one :: List.replicate r Digit.three) true) 0))
    (hQ : SiteInduction.InH q (z - (-5, 1))) : False := by
  let k : ℤ := (r : ℤ) + 1
  let n : ℤ := 2 * k + 1
  have hn : 3 ≤ n := by dsimp [n, k]; omega
  have hnum : q.num = n := by rw [hq, parents_one_three]; dsimp [n, k]
  have hden : q.den = 2 * n + 1 := by rw [hq, parents_one_three]; dsimp [n, k]; ring
  exact odd_contact_empty q n k hn rfl hnum hden z (odd_h_cover r z hz) hQ


/-- The even parent of either family after a final `three` is the preceding even child. -/
theorem even_parent_of_snoc (d : Digit) (r : ℕ) :
    (parentsAt (d :: List.replicate (r + 1) Digit.three)).even =
      SiteInduction.curE (d :: List.replicate r Digit.three) := by
  have hw : d :: List.replicate (r + 1) Digit.three =
      (d :: List.replicate r Digit.three) ++ [Digit.three] := by
    simp [List.replicate_succ']
  rw [hw, parentsAt_append_singleton]
  rfl

/-- The actual even-first cross pair can meet its horizontal side only at `(5,5)`. -/
theorem even_h_contact_of_tile (r : ℕ) (z : ℤ × ℤ)
    (hz : z ∈ placedSites (hStringAt (hWordOf (Digit.two :: List.replicate r Digit.three) true) 0))
    (hcopy : z - (3, 5) ∈ Standard.evenTile (Digit.two :: List.replicate r Digit.three)) :
    z = (5, 5) := by
  have hQ := (SubEvenCopy.mem_evenTile_iff _ _).mp hcopy
  rw [← even_parent_of_snoc Digit.two r] at hQ
  exact even_h_contact r _ z rfl hz hcopy hQ

/-- The actual odd-first cross pair does not meet its horizontal side. -/
theorem odd_h_contact_of_tile (r : ℕ) (z : ℤ × ℤ)
    (hz : z ∈ placedSites (hStringAt (hWordOf (Digit.one :: List.replicate r Digit.three) true) 0))
    (hcopy : z - (-5, 1) ∈ Standard.evenTile (Digit.one :: List.replicate r Digit.three)) :
    False := by
  have hQ := (SubEvenCopy.mem_evenTile_iff _ _).mp hcopy
  rw [← even_parent_of_snoc Digit.one r] at hQ
  exact odd_h_contact r _ z rfl hz hQ

/-- Even-first contact with the actual even register and its relative period shift. -/
theorem even_h_contact_state (r : ℕ) (z : ℤ × ℤ)
    (hz : z ∈ placedSites (hStringAt (hWordOf (Digit.two :: List.replicate r Digit.three) true) 0))
    (hcopy : z - (texV1Odd (parentsAt (Digit.two :: List.replicate (r + 1) Digit.three)).odd +
      texV2 (parentsAt (Digit.two :: List.replicate (r + 1) Digit.three)).odd) ∈
      (Standard.stateAt (Digit.two :: List.replicate (r + 1) Digit.three)).tEven) :
    z = (5, 5) := by
  rw [offset_two_three, even_tile_two_three] at hcopy
  exact even_h_contact_of_tile r z hz hcopy

/-- Odd-first contact with the actual even register and its relative period shift is impossible. -/
theorem odd_h_contact_state (r : ℕ) (z : ℤ × ℤ)
    (hz : z ∈ placedSites (hStringAt (hWordOf (Digit.one :: List.replicate r Digit.three) true) 0))
    (hcopy : z - (texV2 (parentsAt (Digit.one :: List.replicate (r + 1) Digit.three)).odd -
      texV1Odd (parentsAt (Digit.one :: List.replicate (r + 1) Digit.three)).odd) ∈
      (Standard.stateAt (Digit.one :: List.replicate (r + 1) Digit.three)).tEven) : False := by
  rw [offset_one_three, even_tile_one_three] at hcopy
  exact odd_h_contact_of_tile r z hz hcopy

end FLatticePaper.Tiles.WeakAltHOriginBridge
