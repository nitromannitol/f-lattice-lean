import FLatticePaper.Section9.IdentMeetCorrEven

/-! # The alternate heads at the base registers `3^m` (the proof of Proposition 9.2)

When the register of the prefix of an L-correction is a base word `3^m`, its alternate tiles are
the base shapes of `PaperAltBase`: `T̂_{1/d}` with `d = 2m + 3` for the even alternate and the
ladder `T̂_{1/(2m+2)}` (or the near-stair at the empty word) for the odd one. The meeting points
of the heads lie in these shapes and away from the omitted sites. -/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo)
open FLatticePaper.Tiles.SurgicalDict FLatticePaper.Construction

theorem Meet.parentsAt_threes (m : ℕ) :
    parentsAt (List.replicate m Digit.three) = ⟨⟨0, 1⟩, ⟨1, 1 + 2 * m⟩⟩ := by
  have h := Meet.parentsAt_rep3 [] m
  simp only [List.nil_append] at h
  rw [h]
  simp [parentsAt, Parents.walk, root]

theorem Meet.W1Odd_threes (m : ℕ) : W1Odd (List.replicate m Digit.three) = false := by
  have h := Meet.W1Odd_rep3 [] m
  simp only [List.nil_append] at h
  rw [h]; rfl

private theorem Meet.isBase_threes (m : ℕ) : Standard.IsBase (List.replicate m Digit.three) :=
  Or.inr (Or.inl fun d hd => (List.eq_of_mem_replicate hd))

/-- The period `X` of the even standard tile of `3^m` is `(2m + 3, 1)`. -/
theorem Meet.texV1Even_threes (m : ℕ) :
    texV1Even (fracEven (List.replicate m Digit.three)) = ((2 * m + 3 : ℤ), 1) := by
  ext <;> simp [fracEven, Meet.parentsAt_threes, Parents.current, Parents.combine, texV1Even] <;>
    ring

/-- The point `B + 1` of the odd alternate tile of `3^m` is `(-2m, 2m + 3)`. -/
theorem Meet.texV2Odd_threes (m : ℕ) :
    texV2 (fracOdd (List.replicate m Digit.three)) + (1, 0) =
      (((-2 * m : ℤ)), ((2 * m + 3 : ℤ))) := by
  ext <;> simp [fracOdd, Meet.parentsAt_threes, Parents.current, Parents.combine, texV2,
    Prod.fst_add, Prod.snd_add] <;> ring

/-- The even alternate tile of `3^m` is `T̂_{1/(2m+3)}`. -/
theorem Meet.altEven_threes (m : ℕ) :
    SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles (List.replicate m Digit.three) =
      PaperAltBase.stairAltF (2 * m + 3) := by
  rw [PaperAltDomains.altEvenTile_base _ (Meet.isBase_threes m)]
  cases m with
  | zero => simp [PaperAltBase.paperAltBaseTiles]
  | succ m => simp [PaperAltBase.paperAltBaseTiles]

/-- The period `X` lies in the even alternate tile of `3^m`. -/
theorem Meet.altEven_X_threes (m : ℕ) :
    texV1Even (fracEven (List.replicate m Digit.three)) ∈
      SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles
          (List.replicate m Digit.three) := by
  rw [Meet.altEven_threes, Meet.texV1Even_threes]
  simp [PaperAltBase.stairAltF, PaperAltBase.boxF]
  omega

private theorem wordSign_threes (m : ℕ) : wordSign (List.replicate m Digit.three) = 1 := by
  simp [wordSign, List.count_replicate]

/-- The centre of the even alternate tile of `3^m`. -/
private theorem physCentre_threes_H (m : ℕ) :
    physCentre (List.replicate m Digit.three) .H = (((1 - 2 * m : ℤ)), ((2 * m + 3 : ℤ))) := by
  ext <;> simp [physCentre, physD, physV, wordSign_threes, Meet.parentsAt_threes, texV1Odd,
    texV1Even, texV2, Prod.fst_add, Prod.snd_add] <;> ring

/-- The omitted sites of the even alternate tile of `3^m`: `(3, d)`, `(3, d + 1)` and their
half-turns `(1 - d, 0)`, `(1 - d, -1)`, with `d = 2m + 3`. -/
theorem Meet.omitH_threes (m : ℕ) {z : Site} (hz : z ∈ baseOmit (List.replicate m Digit.three) .H) :
    (z.1 = 3 ∧ (z.2 = 2 * m + 3 ∨ z.2 = 2 * m + 4)) ∨
      (z.1 = -2 * m - 2 ∧ (z.2 = 0 ∨ z.2 = -1)) := by
  have hd : (fracEven (List.replicate m Digit.three)).den = 2 * m + 3 := by
    simp [fracEven, Meet.parentsAt_threes, Parents.current, Parents.combine]; ring
  simp only [baseOmit, baseOmitListed, Set.mem_union, Set.mem_setOf_eq, hd,
    physCentre_threes_H] at hz
  rcases hz with ⟨-, h | h⟩ | ⟨-, h | h⟩
  · exact Or.inl ⟨by rw [h], Or.inl (by rw [h])⟩
  · exact Or.inl ⟨by rw [h], Or.inr (by rw [h]; ring)⟩
  · rw [Prod.ext_iff] at h
    simp only [Prod.fst_sub, Prod.snd_sub] at h
    exact Or.inr ⟨by linarith [h.1], Or.inl (by linarith [h.2])⟩
  · rw [Prod.ext_iff] at h
    simp only [Prod.fst_sub, Prod.snd_sub] at h
    exact Or.inr ⟨by linarith [h.1], Or.inr (by linarith [h.2])⟩

/-- The centre `D̂` of the even alternate tile of `3^m`. -/
theorem Meet.altD_threes_even (m : ℕ) :
    altD (List.replicate m Digit.three) false = (((1 - 2 * m : ℤ)), ((2 * m + 3 : ℤ))) := by
  ext <;> simp [altD, Meet.W1Odd_threes, vP1, vP2, vQ2, Meet.parentsAt_threes, texV1Odd, texV1Even,
    texV2, Parents.current, Parents.combine, Prod.fst_add, Prod.snd_add] <;> ring

/-- The centre `D̂` of the odd alternate tile of `3^m`. -/
theorem Meet.altD_threes_odd (m : ℕ) :
    altD (List.replicate m Digit.three) true = (((2 * m + 3 : ℤ)), ((2 * m + 5 : ℤ))) := by
  ext <;> simp [altD, Meet.W1Odd_threes, vP1, vP2, vQ1, vQ2, Meet.parentsAt_threes, texV1Odd,
    texV1Even, texV2, Parents.current, Parents.combine, Prod.fst_add, Prod.snd_add] <;> ring

/-- The point `B + 1` lies in the odd alternate tile of `3^m`. -/
theorem Meet.altOdd_B1_threes (m : ℕ) :
    texV2 (fracOdd (List.replicate m Digit.three)) + (1, 0) ∈
      SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles
          (List.replicate m Digit.three) := by
  rw [PaperAltDomains.altOddTile_base _ (Meet.isBase_threes m), Meet.texV2Odd_threes]
  cases m with
  | zero =>
    simp [PaperAltBase.paperAltBaseTiles, Standard.mem_shift, PaperAltBase.nearStairAltF,
      PaperAltBase.boxF]
  | succ m =>
    simp [PaperAltBase.paperAltBaseTiles, Standard.mem_shift, PaperAltBase.ladderAltF,
      PaperAltBase.boxF]
    omega

/-- The omitted sites of the odd alternate tile of `3^m`: only at the empty word, the sites
`(3, 0), (3, 1), (4, 0), (4, 1), (4, 2)` and their half-turns about `(3, 5)`. -/
theorem Meet.omitJ_threes (m : ℕ) {z : Site} (hz : z ∈ baseOmit (List.replicate m Digit.three) .J) :
    m = 0 ∧ ((z.1 = 3 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1) ∨ (z.1 = 4 ∧ 0 ≤ z.2 ∧ z.2 ≤ 2) ∨
      (z.1 = 0 ∧ 4 ≤ z.2 ∧ z.2 ≤ 5) ∨ (z.1 = -1 ∧ 3 ≤ z.2 ∧ z.2 ≤ 5)) := by
  simp only [baseOmit, baseOmitListed, Set.mem_union, Set.mem_setOf_eq,
    List.replicate_eq_nil_iff] at hz
  rcases hz with ⟨hm, h⟩ | ⟨hm, h⟩
  · subst hm
    rcases h with h | h | h | h | h <;> subst h <;> simp
  · subst hm
    have hc : physCentre ([] : Word) .J = (3, 5) := by
      ext <;> simp [physCentre, physD, physV, wordSign, parentsAt, Parents.walk, root, texV1Odd,
        texV1Even, texV2]
    simp only [List.replicate_zero, hc] at h
    refine ⟨rfl, ?_⟩
    rcases h with h | h | h | h | h <;> rw [Prod.ext_iff] at h <;>
      simp only [Prod.fst_sub, Prod.snd_sub] at h <;> omega

end FLatticePaper.Section9.Ident
