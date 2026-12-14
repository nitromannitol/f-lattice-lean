import FLatticePaper.Tiles.PseudoSquarePaperResults
import FLatticePaper.Tiles.RespectsTranslate
import FLatticePaper.Tiles.AltItem3
import FLatticePaper.Tiles.StandardBaseBridge

/-! # Lemmas 6.2, 6.3, 6.7 and 6.8: the printed base tiles are pseudo-squares which `g` respects

Each of these lemmas says that the printed tile `T` is a `(w_h, w_v)`-pseudo-square which the
printed height `g : T → ℤ` respects, in the sense of Definition 1. The staircase and the doubled
staircase are the standard tiles `stairF d` and `ladderF d`. The near-one tiles of the standard
construction are the printed tiles translated by `(0, -1)`, so the printed statements follow from
the translation invariance of Definition 1 (`RespectsPseudoSquare.translate`). -/

namespace FLatticePaper.Tiles.PseudoSquareBaseLemmas

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.SiteStrings
open FLatticePaper.Tiles.SurgicalWeak
open FLatticePaper.Tiles.Standard (oddTile evenTile stairF ladderF nstairN nladderN)
open FLatticePaper.Tiles.StandardPseudoSquareAnchored FLatticePaper.Tiles.PseudoSquarePaperResults

/-! ### Translation invariance of Definition 1 -/

/-- The translate of a list of placed tiles by `v`. -/
def shiftTiles (v : GInt) (ts : List (ZTile × GInt)) : List (ZTile × GInt) :=
  ts.map fun t => (t.1, t.2 + v)

theorem scanl_add_start (l : List GInt) (c v : GInt) :
    List.scanl (· + ·) (c + v) l = (List.scanl (· + ·) c l).map (· + v) := by
  induction l generalizing c with
  | nil => simp
  | cons a l ih =>
    rw [List.scanl_cons, List.scanl_cons, List.map_cons, ← ih]
    congr 2
    abel

theorem zip_map_add {α : Type} (A : List α) (B : List GInt) (v : GInt) :
    A.zip (B.map (· + v)) = (A.zip B).map fun t => (t.1, t.2 + v) := by
  rw [List.zip_map_right]
  rfl

theorem hStringAt_add (w : BinaryWord) (c v : GInt) :
    hStringAt w (c + v) = shiftTiles v (hStringAt w c) := by
  unfold hStringAt shiftTiles
  rw [scanl_add_start, zip_map_add]

theorem hRevStringAt_add (w : BinaryWord) (c v : GInt) :
    hRevStringAt w (c + v) = shiftTiles v (hRevStringAt w c) := by
  unfold hRevStringAt shiftTiles
  rw [scanl_add_start, zip_map_add]

theorem vStringAt_add (w : BinaryWord) (c v : GInt) :
    vStringAt w (c + v) = shiftTiles v (vStringAt w c) := by
  unfold vStringAt shiftTiles
  rw [scanl_add_start, zip_map_add]

theorem vRevStringAt_add (w : BinaryWord) (c v : GInt) :
    vRevStringAt w (c + v) = shiftTiles v (vRevStringAt w c) := by
  unfold vRevStringAt shiftTiles
  rw [scanl_add_start, zip_map_add]

theorem lastPosOf_shiftTiles (ts : List (ZTile × GInt)) (hts : ts ≠ []) (v : GInt) :
    lastPosOf (shiftTiles v ts) = lastPosOf ts + v := by
  obtain ⟨t, ht⟩ : ∃ t, ts.getLast? = some t := Option.ne_none_iff_exists'.1
    (fun h => hts (List.getLast?_eq_none_iff.1 h))
  simp [lastPosOf, shiftTiles, List.getLast?_map, ht]

theorem hStringAt_ne_nil {w : BinaryWord} (hw : w ≠ []) (c : GInt) : hStringAt w c ≠ [] := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hw
  simp [hStringAt, tileSeq, tileSeqAux]

theorem vRevStringAt_ne_nil {w : BinaryWord} (hw : w ≠ []) (c : GInt) : vRevStringAt w c ≠ [] := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hw
  cases xs <;> simp [vRevStringAt]

theorem mem_placedSites_shift (ts : List (ZTile × GInt)) (v x : GInt) :
    x ∈ placedSites (shiftTiles v ts) ↔ x - v ∈ placedSites ts :=
  AltItem3.mem_placedSites_map ts v x

/-- Each of the four strings anchored at `c + v` is the translate by `v` of the string anchored at
`c`. -/
theorem anchoredStrings_add {wh wv : BinaryWord} (hwh : wh ≠ []) (hwv : wv ≠ []) (c v : GInt) :
    hStringAt wh (c + v) = shiftTiles v (hStringAt wh c) ∧
      hRevStringAt wh.reverse (lastPosOf (vRevStringAt wv.reverse (c + v))) =
        shiftTiles v (hRevStringAt wh.reverse (lastPosOf (vRevStringAt wv.reverse c))) ∧
      vRevStringAt wv.reverse (c + v) = shiftTiles v (vRevStringAt wv.reverse c) ∧
      vStringAt wv (lastPosOf (hStringAt wh (c + v))) =
        shiftTiles v (vStringAt wv (lastPosOf (hStringAt wh c))) := by
  have hv : wv.reverse ≠ [] := by simpa using hwv
  refine ⟨hStringAt_add wh c v, ?_, vRevStringAt_add _ c v, ?_⟩
  · rw [vRevStringAt_add, lastPosOf_shiftTiles _ (vRevStringAt_ne_nil hv c), hRevStringAt_add]
  · rw [hStringAt_add, lastPosOf_shiftTiles _ (hStringAt_ne_nil hwh c), vStringAt_add]

theorem mem_placed_anchoredStrings_add {wh wv : BinaryWord} (hwh : wh ≠ []) (hwv : wv ≠ [])
    (c v x : GInt) :
    x ∈ placedSites (anchoredStrings wh wv (c + v)) ↔
      x - v ∈ placedSites (anchoredStrings wh wv c) := by
  obtain ⟨e1, e2, e3, e4⟩ := anchoredStrings_add hwh hwv c v
  rw [StandardPseudoSquareAnchored.mem_placedSites_anchored,
    StandardPseudoSquareAnchored.mem_placedSites_anchored, e4, e2, e3, e1, mem_placedSites_shift,
    mem_placedSites_shift, mem_placedSites_shift, mem_placedSites_shift]

theorem unitApart_sub (x y v : GInt) : unitApart (x + v) y ↔ unitApart x (y - v) := by
  unfold unitApart
  have e1 : (x + v).1 - y.1 = x.1 - (y - v).1 := by simp; ring
  have e2 : (x + v).2 - y.2 = x.2 - (y - v).2 := by simp; ring
  rw [e1, e2]

/-- **Translation invariance of Definition 1.** If `S` respects `(w_h, w_v)` on `T`, then
`x ↦ S (x - v)` respects `(w_h, w_v)` on `T + v`. -/
theorem RespectsPseudoSquare.translate {T : Set GInt} {wh wv : BinaryWord} {S : GInt → ℤ}
    (hwh : wh ≠ []) (hwv : wv ≠ []) (h : RespectsPseudoSquare T wh wv S) (v : GInt) :
    RespectsPseudoSquare ((· + v) '' T) wh wv (fun x => S (x - v)) := by
  obtain ⟨c, hc, hin, hcov, r1, r2, r3, r4⟩ := h
  obtain ⟨e1, e2, e3, e4⟩ := anchoredStrings_add hwh hwv c v
  refine ⟨c + v, ⟨⟨c, hc.1, rfl⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    have := hc.2 y hy
    unfold lowerLexLe at this ⊢
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  · intro x hx
    rw [mem_placed_anchoredStrings_add hwh hwv] at hx
    exact ⟨x - v, hin _ hx, sub_add_cancel x v⟩
  · rintro x ⟨⟨y, hy, rfl⟩, z, hz, hyz⟩
    show y + v ∈ placedSites (anchoredStrings wh wv (c + v))
    rw [mem_placed_anchoredStrings_add hwh hwv, add_sub_cancel_right]
    refine hcov ⟨hy, z - v, fun hzT => hz ⟨z - v, hzT, sub_add_cancel z v⟩, ?_⟩
    exact (unitApart_sub y z v).1 hyz
  · rw [e1]; exact RespectsTranslate.respectsTiles_translate _ _ _ _ v r1
  · rw [e2]; exact RespectsTranslate.respectsTiles_translate _ _ _ _ v r2
  · rw [e3]; exact RespectsTranslate.respectsTiles_translate _ _ _ _ v r3
  · rw [e4]; exact RespectsTranslate.respectsTiles_translate _ _ _ _ v r4

/-! ### The four lemmas -/

/-- The base condition of the words `3^(m+1)` for the printed odometers. -/
theorem paperBaseCond_threes (m : ℕ) :
    PaperBaseCond (List.replicate (m + 1) Digit.three)
      ⟨ladderF (2 * ((m + 1 : ℕ) : ℤ) + 2), paperLadderValue (2 * ((m + 1 : ℕ) : ℤ) + 2)⟩
      ⟨stairF (2 * ((m + 1 : ℕ) : ℤ) + 3), paperStairValue (2 * ((m + 1 : ℕ) : ℤ) + 3)⟩ := by
  refine ⟨fun h => by simp at h, fun k _ h => ?_, fun k _ h => ?_⟩
  · have hk : k = m + 1 := by simpa using congrArg List.length h.symm
    subst hk
    exact ⟨rfl, fun _ _ => rfl, rfl, fun _ _ => rfl⟩
  · cases k with
    | zero => simp at h
    | succ j => simp [List.replicate_succ] at h

/-- **Lemma 6.2.** For `d = 2k + 3`, the printed staircase `T_{1/d}` is a
`(q p^(k+1), p^(2(k+1)) q)`-pseudo-square which `g_{1/d}` respects. -/
theorem lemma_6_2 (k : ℕ) :
    RespectsPseudoSquare (paperStairTile (2 * (k : ℤ) + 3))
      ([Letter.q] ++ List.replicate (k + 1) Letter.p)
      (List.replicate (2 * (k + 1)) Letter.p ++ [Letter.q])
      (paperStairValue (2 * (k : ℤ) + 3)) := by
  obtain ⟨-, ⟨h3e, v3e⟩, -, -⟩ := prop_base_cases_d_words k
  have hA := BaseRespectsAnchoredFamilies.respectsAnchored_even_three k
    ⟨stairF (2 * (k : ℤ) + 3), paperStairValue (2 * (k : ℤ) + 3)⟩ rfl (fun _ _ => rfl)
  have hT : paperStairTile (2 * (k : ℤ) + 3) = ↑(evenTile (List.replicate k Digit.three)) := by
    rw [evenTile_threes]
    ext x
    exact (Standard.mem_stairF_iff_paper (by omega) x).symm
  have h := respectsPseudoSquare_tileOf (List.replicate k Digit.three) true _
    (by rw [show tileOf (List.replicate k Digit.three) true = stairF (2 * (k : ℤ) + 3) from
      evenTile_threes k]; exact hA)
  rw [h3e, v3e] at h
  rw [hT]
  exact h

/-- **Lemma 6.7.** For `d = 2k + 2`, `k ≥ 1`, the printed doubled staircase `T_{1/d}` is a
`(q p^k q p^(k+1), p^(2k+1) q)`-pseudo-square which `g_{1/d}` respects. -/
theorem lemma_6_7 (k : ℕ) (hk : 1 ≤ k) :
    RespectsPseudoSquare (paperLadderTile (2 * (k : ℤ) + 2))
      ([Letter.q] ++ List.replicate k Letter.p ++ [Letter.q] ++ List.replicate (k + 1) Letter.p)
      (List.replicate (2 * k + 1) Letter.p ++ [Letter.q]) (paperLadderValue (2 * (k : ℤ) + 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨⟨h3o, v3o⟩, -, -, -⟩ := prop_base_cases_d_words (m + 1)
  have hA := BaseRespectsAnchoredOdd.respectsAnchored_odd m _ _ (paperBaseCond_threes m)
  have hT : paperLadderTile (2 * ((m + 1 : ℕ) : ℤ) + 2) =
      ↑(oddTile (List.replicate (m + 1) Digit.three)) := by
    rw [oddTile_threes hk]
    ext x
    exact (Standard.mem_ladderF_iff_paper (by omega) x).symm
  have h := respectsPseudoSquare_tileOf (List.replicate (m + 1) Digit.three) false _
    (by rw [show tileOf (List.replicate (m + 1) Digit.three) false =
      ladderF (2 * ((m + 1 : ℕ) : ℤ) + 2) from oddTile_threes hk]; exact hA)
  rw [h3o, v3o] at h
  rw [hT]
  exact h

/-- **Lemma 6.3.** For `d = 2k + 3`, the printed near-one staircase `T_{p_1}`,
`p_1 = ((d-1)/2)/((d+1)/2)`, is a `(q^(2(k+1)) p, p q^(k+1))`-pseudo-square which `g_{p_1}`
respects. -/
theorem lemma_6_3 (k : ℕ) :
    RespectsPseudoSquare (paperNearStairTile (2 * (k : ℤ) + 3))
      (List.replicate (2 * (k + 1)) Letter.q ++ [Letter.p])
      ([Letter.p] ++ List.replicate (k + 1) Letter.q)
      (paperNearStairValue (2 * (k : ℤ) + 3)) := by
  obtain ⟨-, -, ⟨h2o, v2o⟩, -⟩ := prop_base_cases_d_words k
  have hA := BaseRespectsAnchoredFamilies.respectsAnchored_odd_two k
    ⟨nstairN (2 * (k : ℤ) + 3), fun x => paperNearStairValue (2 * (k : ℤ) + 3) (x + (0, 1))⟩ rfl
    (fun _ _ => rfl)
  have h := respectsPseudoSquare_tileOf (List.replicate k Digit.two) false _
    (by rw [show tileOf (List.replicate k Digit.two) false = nstairN (2 * (k : ℤ) + 3) from
      oddTile_twos k]; exact hA)
  rw [h2o, v2o] at h
  have h' := RespectsPseudoSquare.translate (by simp) (by simp) h ((0 : ℤ), (1 : ℤ))
  simp only [sub_add_cancel] at h'
  have hT : (· + ((0 : ℤ), (1 : ℤ))) '' ↑(tileOf (List.replicate k Digit.two) false) =
      paperNearStairTile (2 * (k : ℤ) + 3) := by
    ext x
    change x ∈ (· + ((0 : ℤ), (1 : ℤ))) '' ↑(oddTile (List.replicate k Digit.two)) ↔ _
    rw [oddTile_twos]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have := (Standard.mem_nstairN_iff_paper (by omega) y).1 hy
      have e : y + ((0 : ℤ), (1 : ℤ)) = (y.1, y.2 + 1) := by ext <;> simp
      show y + ((0 : ℤ), (1 : ℤ)) ∈ _
      rw [e]
      exact this
    · intro hx
      refine ⟨x - ((0 : ℤ), (1 : ℤ)), ?_, sub_add_cancel _ _⟩
      rw [Finset.mem_coe, Standard.mem_nstairN_iff_paper (by omega)]
      simpa using hx
  rw [hT] at h'
  exact h'

/-- **Lemma 6.8.** For `d = 2k + 2`, `k ≥ 1`, the printed near-one doubled staircase `T_{q_1}` is a
`(q^(2k+1) p, p q^k p q^(k+1))`-pseudo-square which `g_{q_1}` respects. -/
theorem lemma_6_8 (k : ℕ) (hk : 1 ≤ k) :
    RespectsPseudoSquare (paperNearLadderTile (2 * (k : ℤ) + 2))
      (List.replicate (2 * k + 1) Letter.q ++ [Letter.p])
      ([Letter.p] ++ List.replicate k Letter.q ++ [Letter.p] ++ List.replicate (k + 1) Letter.q)
      (paperNearLadderValue (2 * (k : ℤ) + 2)) := by
  obtain ⟨-, -, -, ⟨h2e, v2e⟩⟩ := prop_base_cases_d_words k
  have hA := BaseRespectsAnchoredFamilies.respectsAnchored_even_two k hk
    ⟨nladderN (2 * (k : ℤ) + 2), fun x => paperNearLadderValue (2 * (k : ℤ) + 2) (x + (0, 1))⟩ rfl
    (fun _ _ => rfl)
  have h := respectsPseudoSquare_tileOf (List.replicate k Digit.two) true _
    (by rw [show tileOf (List.replicate k Digit.two) true = nladderN (2 * (k : ℤ) + 2) from
      evenTile_twos hk]; exact hA)
  rw [h2e, v2e] at h
  have h' := RespectsPseudoSquare.translate (by simp) (by simp) h ((0 : ℤ), (1 : ℤ))
  simp only [sub_add_cancel] at h'
  have hT : (· + ((0 : ℤ), (1 : ℤ))) '' ↑(tileOf (List.replicate k Digit.two) true) =
      paperNearLadderTile (2 * (k : ℤ) + 2) := by
    ext x
    change x ∈ (· + ((0 : ℤ), (1 : ℤ))) '' ↑(evenTile (List.replicate k Digit.two)) ↔ _
    rw [evenTile_twos hk]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have := (Standard.mem_nladderN_iff_paper (by omega) y).1 hy
      have e : y + ((0 : ℤ), (1 : ℤ)) = (y.1, y.2 + 1) := by ext <;> simp
      show y + ((0 : ℤ), (1 : ℤ)) ∈ _
      rw [e]
      exact this
    · intro hx
      refine ⟨x - ((0 : ℤ), (1 : ℤ)), ?_, sub_add_cancel _ _⟩
      rw [Finset.mem_coe, Standard.mem_nladderN_iff_paper (by omega)]
      simpa using hx
  rw [hT] at h'
  exact h'

end FLatticePaper.Tiles.PseudoSquareBaseLemmas
