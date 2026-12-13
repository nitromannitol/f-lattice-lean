import FLatticePaper.Section9.AltWidth

/-! # The width bound (9.3) of the odd alternate tile at the base words

At the base words `3^k` (`k ≥ 1`) and `2^k` (`k ≥ 0`) the odd alternate tile is a translate of `ladderAltF (2k + 2)`,
respectively of `nearStairAltF (2k + 3)`. In the coordinate `N(z) = [z, B]`, `B = v_{p,2}`, a translation changes `N` by a
constant, so the width is that of the finite set itself. Its values lie between `-3d + 3` and `2d² + 3d - 5` on the ladder
(`d = 2k + 2`, `p = 1/d`), and `1` and `c² + 3c - 3` on the near stair (`c = 2k + 3`, `p = (k+1)/(k+2)`). -/

namespace FLatticePaper.Section9

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard CorrectedCellsBands StandardClause

/-- The values of `(d + 1) x + (d - 1) y` on `ladderAltF d` lie between `3 - 3d` and `2d² + 3d - 5`. -/
theorem ladderAltF_bounds {d : ℤ} (hd : 4 ≤ d) {z : Site} (hz : z ∈ PaperAltBase.ladderAltF d) :
    3 - 3 * d ≤ (d + 1) * z.1 + (d - 1) * z.2 ∧ (d + 1) * z.1 + (d - 1) * z.2 ≤ 2 * d ^ 2 + 3 * d - 5 := by
  obtain ⟨x, y⟩ := z
  simp only [PaperAltBase.ladderAltF, PaperAltBase.boxF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Prod.mk.injEq] at hz
  obtain ⟨-, ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5, h6⟩), -⟩ := hz
  · simp only
    constructor <;> nlinarith
  · simp only
    constructor <;> nlinarith
  · have e : y = d - x := by omega
    subst e
    constructor <;> nlinarith
  · have hd1 : 0 ≤ d - 1 := by omega
    have a1 : 0 ≤ (d - 1) * (x + y + 1) := mul_nonneg hd1 (by omega)
    have a2 : 0 ≤ (d - 1) * (2 * d + 1 - (x + y)) := mul_nonneg hd1 (by omega)
    simp only
    constructor <;> nlinarith

/-- The values of `c x + y` on `nearStairAltF c` lie between `1` and `c² + 3c - 3`. -/
theorem nearStairAltF_bounds {c : ℤ} (hc : 3 ≤ c) {z : Site} (hz : z ∈ PaperAltBase.nearStairAltF c) :
    1 ≤ c * z.1 + z.2 ∧ c * z.1 + z.2 ≤ c ^ 2 + 3 * c - 3 := by
  obtain ⟨x, y⟩ := z
  simp only [PaperAltBase.nearStairAltF, PaperAltBase.boxF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hz
  obtain ⟨-, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5, h6⟩⟩ := hz
  · subst h3
    simp only
    constructor <;> nlinarith
  · subst h3
    simp only
    constructor <;> nlinarith
  · have e : y = x + c - 1 := by omega
    subst e
    simp only
    constructor <;> nlinarith
  · subst h1
    simp only
    constructor <;> nlinarith
  · subst h1
    simp only
    constructor <;> nlinarith
  · simp only
    constructor <;> nlinarith

/-- The odd alternate tile of `2^k`. -/
theorem altOddTile_replicate_two (k : ℕ) :
    SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles (List.replicate k Digit.two) =
      shift (PaperAltBase.nearStairAltF (2 * (k : ℤ) + 3)) (0, -1) := by
  have hb : Standard.IsBase (List.replicate k Digit.two) := Or.inr (Or.inr fun d hd => List.eq_of_mem_replicate hd)
  rw [AltRotStep.altOddTile_of_base _ hb]
  cases k with
  | zero => simp [PaperAltBase.paperAltBaseTiles]
  | succ k =>
    unfold PaperAltBase.paperAltBaseTiles
    rw [if_neg (by simp), if_neg (by simp [List.replicate_succ])]
    simp [List.length_replicate]

/-- The odd alternate tile of `3^k`, `k ≥ 1`. -/
theorem altOddTile_replicate_three (k : ℕ) (hk : 1 ≤ k) :
    SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles (List.replicate k Digit.three) =
      shift (PaperAltBase.ladderAltF (2 * (k : ℤ) + 2)) (1, 1) := by
  have hb : Standard.IsBase (List.replicate k Digit.three) := Or.inr (Or.inl fun d hd => List.eq_of_mem_replicate hd)
  rw [AltRotStep.altOddTile_of_base _ hb]
  unfold PaperAltBase.paperAltBaseTiles
  rw [if_neg (by simp; omega), if_pos (by simp)]
  simp [List.length_replicate]

/-- (9.3) at the words `2^k`. -/
theorem altOdd_width_two (k : ℕ) :
    ∀ x ∈ SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles (List.replicate k Digit.two),
    ∀ y ∈ SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles (List.replicate k Digit.two),
      cross x (texV2 (fracOdd (List.replicate k Digit.two))) - cross y (texV2 (fracOdd (List.replicate k Digit.two))) ≤
        cross (texV1Odd (fracOdd (List.replicate k Digit.two))) (texV2 (fracOdd (List.replicate k Digit.two))) +
          2 * max (fracOdd (List.replicate k Digit.two)).num
            ((fracOdd (List.replicate k Digit.two)).den - 2 * (fracOdd (List.replicate k Digit.two)).num) - 2 := by
  intro x hx y hy
  rw [altOddTile_replicate_two, mem_shift] at hx hy
  have hf : fracOdd (List.replicate k Digit.two) = ⟨(k : ℤ) + 1, (k : ℤ) + 2⟩ := by
    rw [fracOdd, Tiles.parentsAt_replicate_two]
    simp only [Parents.current, Parents.combine]
    congr 1 <;> ring
  rw [hf]
  have hk : (0 : ℤ) ≤ k := by positivity
  have hm : max ((k : ℤ) + 1) ((k : ℤ) + 2 - 2 * ((k : ℤ) + 1)) = (k : ℤ) + 1 :=
    max_eq_left (by omega)
  obtain ⟨hx1, hx2⟩ := nearStairAltF_bounds (c := 2 * (k : ℤ) + 3) (by omega) hx
  obtain ⟨hy1, hy2⟩ := nearStairAltF_bounds (c := 2 * (k : ℤ) + 3) (by omega) hy
  simp only [hm, cross, texV1Odd, texV2, Prod.fst_sub, Prod.snd_sub] at hx1 hx2 hy1 hy2 ⊢
  nlinarith

/-- (9.3) at the words `3^k`, `k ≥ 1`. -/
theorem altOdd_width_three (k : ℕ) (hk : 1 ≤ k) :
    ∀ x ∈ SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles (List.replicate k Digit.three),
    ∀ y ∈ SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles (List.replicate k Digit.three),
      cross x (texV2 (fracOdd (List.replicate k Digit.three))) -
          cross y (texV2 (fracOdd (List.replicate k Digit.three))) ≤
        cross (texV1Odd (fracOdd (List.replicate k Digit.three))) (texV2 (fracOdd (List.replicate k Digit.three))) +
          2 * max (fracOdd (List.replicate k Digit.three)).num
            ((fracOdd (List.replicate k Digit.three)).den - 2 * (fracOdd (List.replicate k Digit.three)).num) - 2 := by
  intro x hx y hy
  rw [altOddTile_replicate_three k hk, mem_shift] at hx hy
  have hf : fracOdd (List.replicate k Digit.three) = ⟨1, 2 * (k : ℤ) + 2⟩ := by
    rw [fracOdd, Tiles.parentsAt_replicate_three]
    simp only [Parents.current, Parents.combine]
    congr 1
    ring
  rw [hf]
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hm : max (1 : ℤ) (2 * (k : ℤ) + 2 - 2 * 1) = 2 * (k : ℤ) := by
    rw [max_eq_right (by omega)]
    ring
  obtain ⟨hx1, hx2⟩ := ladderAltF_bounds (d := 2 * (k : ℤ) + 2) (by omega) hx
  obtain ⟨hy1, hy2⟩ := ladderAltF_bounds (d := 2 * (k : ℤ) + 2) (by omega) hy
  simp only [hm, cross, texV1Odd, texV2, Prod.fst_sub, Prod.snd_sub] at hx1 hx2 hy1 hy2 ⊢
  nlinarith

/-- (9.3) at a base word. -/
theorem altOdd_width_base (w : Word) (hw : Standard.IsBase w) :
    ∀ x ∈ SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w,
    ∀ y ∈ SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w,
      CorrectedCellsBands.cross x (texV2 (fracOdd w)) - CorrectedCellsBands.cross y (texV2 (fracOdd w)) ≤
        CorrectedCellsBands.cross (texV1Odd (fracOdd w)) (texV2 (fracOdd w)) +
          2 * max (fracOdd w).num ((fracOdd w).den - 2 * (fracOdd w).num) - 2 := by
  rcases hw with rfl | h3 | h2
  · exact altOdd_width_two 0
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, w = List.replicate k Digit.three :=
      ⟨w.length, List.eq_replicate_iff.2 ⟨rfl, h3⟩⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact altOdd_width_two 0
    · exact altOdd_width_three k hk
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, w = List.replicate k Digit.two :=
      ⟨w.length, List.eq_replicate_iff.2 ⟨rfl, h2⟩⟩
    exact altOdd_width_two k

/-- (9.3) at every word. -/
theorem altOdd_width_all (w : Word) :
    ∀ x ∈ SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w,
    ∀ y ∈ SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w,
      CorrectedCellsBands.cross x (texV2 (fracOdd w)) - CorrectedCellsBands.cross y (texV2 (fracOdd w)) ≤
        CorrectedCellsBands.cross (texV1Odd (fracOdd w)) (texV2 (fracOdd w)) +
          2 * max (fracOdd w).num ((fracOdd w).den - 2 * (fracOdd w).num) - 2 := by
  by_cases hw : Standard.IsBase w
  · exact altOdd_width_base w hw
  · exact altOdd_width w hw

end FLatticePaper.Section9
