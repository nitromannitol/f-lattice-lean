import FLatticePaper.Tiles.LStepDouble
import FLatticePaper.Tiles.OddBaseK0Unfold

/-! # The separations of the new pieces of the odd L-correction at `3^(m+1) 2^(k+1)`

At `w = 3^(m+1) 2^K` the elongated plus odd L-correction has the stems `T(3^m)` (the stair `d = 2m+3`) at `j v_{q,2}`,
`v_{q,2} = (-(2m+2), 2m+4)`, the zero tile at `(K+1) v_{q,2} - (0,1)`, and the heads `T̂(3^m)` (the alternate stair) at
`v_{p,2} + (h+1) v_{q,1} + K v_{q,2}`, `v_{q,1} = (2m+3, 1)` (`entry`, read from the definition). In the row coordinate
`x₂` the stems occupy `[(2m+4) j, (2m+4)(j+1)]`, and in `σ = x₁ + x₂` the stems lie below `2j + 2m + 6`, the zero tile in
`[2K+1, 2K+4]`, and head `h` in `(2m+4)(h+1) + 2K + [-(2m+3), 2m+7]` (`pos`). So the first stem meets nothing beyond the second
stem (rows), the two new heads meet no stem and no zero tile (`σ`), and heads three or more apart are apart in `σ`; two alternate
stairs two steps apart are disjoint (`alt_two`). This gives `OddStepSepInput` (`oddStepSep`), the separations that
`LStepK.step_agree` needs for the step from `3^(m+1) 2^k` to `3^(m+1) 2^(k+1)`. -/

namespace FLatticePaper.Tiles.LStepTriple

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.Standard (stairF IsBase)
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo WeakData)
open FLatticePaper.Tiles.SurgicalAlt (AltCoeff)
open FLatticePaper.Tiles.JointInduction (GoodBelow)
open FLatticePaper.Tiles.LSidesOddV (wk2 wk2_trailing)
open FLatticePaper.Tiles.LStepDouble (nhf)

/-- **The separations of the new pieces at the triple prefix** (elongated, `+`; numerically checked for `m, k ≤ 3`): at
`w = 3^(m+1) 2^(k+1)`, with `N` the number of pieces at `3^(m+1) 2^k`, the first stem (index `0`) meets no piece of index
`≥ 2` outside its exceptional points; where the first new head (index `N + 1`) meets a piece of index `1, …, N` outside its
exceptional points, it lies in the piece of index `N`, outside its exceptional points; the second new head (index `N + 2`)
meets no piece of index `≤ N`. -/
def OddStepSepInput (D : JointData) : Prop :=
  D.S = WeakStepPaper.paperS → D.altBase = SurgicalAlt.PaperAltBaseCond →
    ∀ (f : Word → JSlice) (m k : ℕ),
      GoodBelow D f (wk2 (List.replicate (m + 1) Digit.three) (k + 1)).length →
      (∀ (i : ℕ) (p q : Piece) (x : Site), 2 ≤ i →
          (LStepAssembly.oddPs D f (wk2 (List.replicate (m + 1) Digit.three) (k + 1)) true true)[0]? = some p →
          (LStepAssembly.oddPs D f (wk2 (List.replicate (m + 1) Digit.three) (k + 1)) true true)[i]? = some q →
          x ∈ p.placed → x ∈ q.placed → x ∉ q.exc → False) ∧
      (∀ (i : ℕ) (p q r : Piece) (x : Site), 1 ≤ i →
          i ≤ (LStepAssembly.oddPs D f (wk2 (List.replicate (m + 1) Digit.three) k) true true).length →
          (LStepAssembly.oddPs D f (wk2 (List.replicate (m + 1) Digit.three) (k + 1)) true true)[
            (LStepAssembly.oddPs D f (wk2 (List.replicate (m + 1) Digit.three) k) true true).length + 1]? = some p →
          (LStepAssembly.oddPs D f (wk2 (List.replicate (m + 1) Digit.three) (k + 1)) true true)[i]? = some q →
          (LStepAssembly.oddPs D f (wk2 (List.replicate (m + 1) Digit.three) (k + 1)) true true)[
            (LStepAssembly.oddPs D f (wk2 (List.replicate (m + 1) Digit.three) k) true true).length]? = some r →
          x ∈ p.placed → x ∈ q.placed → x ∉ q.exc → x ∈ r.placed ∧ x ∉ r.exc) ∧
      (∀ (i : ℕ) (p q : Piece) (x : Site),
          i ≤ (LStepAssembly.oddPs D f (wk2 (List.replicate (m + 1) Digit.three) k) true true).length →
          (LStepAssembly.oddPs D f (wk2 (List.replicate (m + 1) Digit.three) (k + 1)) true true)[
            (LStepAssembly.oddPs D f (wk2 (List.replicate (m + 1) Digit.three) k) true true).length + 2]? = some p →
          (LStepAssembly.oddPs D f (wk2 (List.replicate (m + 1) Digit.three) (k + 1)) true true)[i]? = some q →
          x ∈ p.placed → x ∉ q.placed)

/-! ### The decomposition at the triple prefix -/

/-- Stem `j`. -/
def ostemF (R : PartialOdometer) (P : Word) (o0 a0 : Site) (j : ℕ) : Piece :=
  stdPiece R (o0 + altOff P ((j : ℤ) • (oddKCoeff false true).1)) (a0 + altAff P ((j : ℤ) • (oddKCoeff false true).1))

/-- The coefficient of the bridge. -/
def ocB (K : ℕ) : AltCoeff := (K : ℤ) • (oddKCoeff false true).1 + (oddKCoeff false true).2.1

/-- The coefficient of head `i`. -/
def ohc (K i : ℕ) : AltCoeff := ocB K + (oddKCoeff false true).2.2.1 + ((i : ℤ) + 1) • (oddKCoeff false true).2.2.2

/-- Head `i`. -/
def oheadF (R H : PartialOdometer) (P : Word) (K : ℕ) (o0 a0 : Site) (i : ℕ) : Piece :=
  { odo := H, off := o0 + altOff P (ohc K i), aff := a0 + altAff P (ohc K i),
    exc := if true && i == 0 then
      {x | x - (o0 + altOff P (ohc K 0)) ∈ paperStairAltA (2 * (P.length : ℤ) + 1) ∧
        x ∈ R.dom.image (· + (o0 + altOff P ((K : ℤ) • (oddKCoeff false true).1)))} else ∅ }

/-- The decomposition of the plus odd L-correction at a prefix in `3` alone with `W_1` even. -/
def oshapeL (R B H : PartialOdometer) (P : Word) (K : ℕ) (o0 a0 : Site) (elong : Bool) : List Piece :=
  (List.range (K + 1)).map (ostemF R P o0 a0) ++
    [stdPiece B (o0 + altOff P (ocB K) + LCorrections.oddBridgeShift true false true) (a0 + altAff P (ocB K))] ++
    (List.range (nhf K elong)).map (oheadF R H P K o0 a0)

theorem oshape_eq (S : WeakData) (pO pE aO aE : Word → PartialOdometer) (w : Word) (elong : Bool) (pre : Word) (K : ℕ)
    (hpre : stripTrailing Digit.two w = pre) (hk : trailingCount Digit.two w = K) (hW : W1Odd w = false)
    (htr : (!pre.isEmpty && pre.all (fun d => decide (d = Digit.three))) = true) :
    oddLPieces S pO pE aO aE w true elong =
      oshapeL (regOdo S pO pE (regsAt pre).2 false) (regOdo S pO pE (regsAt pre).1 true) (regOdo S aO aE (regsAt pre).2 false)
        pre K (oddLInitOff w true) (oddLInitAff w true) elong := by
  unfold oddLPieces
  simp only [hpre, hk, hW, htr]
  rfl

theorem trip (m : ℕ) :
    (!(List.replicate (m + 1) Digit.three).isEmpty &&
      (List.replicate (m + 1) Digit.three).all (fun d => decide (d = Digit.three))) = true := by
  have hall : (List.replicate (m + 1) Digit.three).all (fun d => decide (d = Digit.three)) = true :=
    List.all_eq_true.2 (fun x hx => by simp [List.eq_of_mem_replicate hx])
  rw [hall]
  rfl

theorem w1_three (m K : ℕ) : W1Odd (wk2 (List.replicate (m + 1) Digit.three) K) = false :=
  (JointRot.W1Odd_append_replicate _ K Digit.two (by decide)).trans (TripleBaseProof.tb_W1 (m + 1))

theorem init0 (m K : ℕ) : oddLInitOff (wk2 (List.replicate (m + 1) Digit.three) K) true = 0 := by
  simp [oddLInitOff, p0Off, SurgicalDict.offsetP0, w1_three]

theorem nhf_true (K : ℕ) : nhf K true = 2 * K + 2 := by
  show 2 * (K + 1) - 0 = 2 * K + 2
  omega

theorem altOff_three (m : ℕ) (c : AltCoeff) :
    altOff (List.replicate (m + 1) Digit.three) c =
      (2 * c.1 - c.2.1 + (2 * (m : ℤ) + 3) * c.2.2.1 - (2 * (m : ℤ) + 2) * c.2.2.2,
        c.2.1 + c.2.2.1 + (2 * (m : ℤ) + 4) * c.2.2.2) := by
  ext <;> simp [altOff, SurgicalAlt.coeffOff, vP1, vP2, vQ1, vQ2, TripleBaseProof.tb_par, texV1Odd, texV2, texV1Even] <;>
    ring

theorem stemOff (m j : ℕ) :
    altOff (List.replicate (m + 1) Digit.three) ((j : ℤ) • (oddKCoeff false true).1) =
      (-(2 * (m : ℤ) + 2) * j, (2 * (m : ℤ) + 4) * j) := by
  rw [altOff_three]
  ext; all_goals simp [oddKCoeff]; all_goals ring

theorem bridgeOff (m K : ℕ) :
    altOff (List.replicate (m + 1) Digit.three) (ocB K) + LCorrections.oddBridgeShift true false true =
      (-(2 * (m : ℤ) + 2) * ((K : ℤ) + 1), (2 * (m : ℤ) + 4) * ((K : ℤ) + 1) - 1) := by
  rw [altOff_three]
  ext <;> simp [ocB, oddKCoeff, LCorrections.oddBridgeShift] <;> ring

theorem headOff (m K i : ℕ) :
    altOff (List.replicate (m + 1) Digit.three) (ohc K i) =
      (-1 + (2 * (m : ℤ) + 3) * ((i : ℤ) + 1) - (2 * (m : ℤ) + 2) * K, 2 + i + (2 * (m : ℤ) + 4) * K) := by
  rw [altOff_three]
  ext; all_goals simp [ohc, ocB, oddKCoeff]; all_goals ring

/-- The entries of a list of stems, one bridge and heads. -/
theorem idx3 (f : ℕ → Piece) (B : Piece) (g : ℕ → Piece) (k nh i : ℕ) (q : Piece)
    (h : ((List.range (k + 1)).map f ++ [B] ++ (List.range nh).map g)[i]? = some q) :
    (i ≤ k ∧ f i = q) ∨ (i = k + 1 ∧ B = q) ∨ (∃ h' : ℕ, i = k + 2 + h' ∧ h' < nh ∧ g h' = q) := by
  have l0 : ((List.range (k + 1)).map f).length = k + 1 := by rw [List.length_map, List.length_range]
  have l1 : ((List.range (k + 1)).map f ++ [B]).length = k + 1 + 1 := by
    rw [List.length_append, l0, List.length_singleton]
  by_cases h1 : i < k + 1
  · rw [List.getElem?_append_left (by rw [l1]; omega), List.getElem?_append_left (by rw [l0]; omega),
      List.getElem?_map, List.getElem?_range h1, Option.map_some, Option.some.injEq] at h
    exact Or.inl ⟨by omega, h⟩
  · by_cases h2 : i = k + 1
    · subst h2
      rw [List.getElem?_append_left (by rw [l1]; omega), List.getElem?_append_right (le_of_eq l0), l0, Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at h
      exact Or.inr (Or.inl ⟨rfl, h⟩)
    · rw [List.getElem?_append_right (by rw [l1]; omega), List.getElem?_map, l1] at h
      by_cases h3 : i - (k + 1 + 1) < nh
      · rw [List.getElem?_range h3, Option.map_some, Option.some.injEq] at h
        exact Or.inr (Or.inr ⟨i - (k + 1 + 1), by omega, h3, h⟩)
      · rw [List.getElem?_eq_none (by rw [List.length_range]; omega)] at h
        simp at h

/-- **The entries of the plus elongated odd L-correction at `3^(m+1) 2^K`.** -/
theorem entry (D : JointData) (f : Word → JSlice) (m K i : ℕ) (q : Piece)
    (h : (LStepAssembly.oddPs D f (wk2 (List.replicate (m + 1) Digit.three) K) true true)[i]? = some q) :
    (i ≤ K ∧ q.odo = (f (List.replicate m Digit.three)).tEven ∧
        q.off = (-(2 * (m : ℤ) + 2) * i, (2 * (m : ℤ) + 4) * i)) ∨
      (i = K + 1 ∧ q.odo = D.S.zeroO ∧
        q.off = (-(2 * (m : ℤ) + 2) * ((K : ℤ) + 1), (2 * (m : ℤ) + 4) * ((K : ℤ) + 1) - 1)) ∨
      (∃ h : ℕ, i = K + 2 + h ∧ h < 2 * K + 2 ∧ q.odo = (f (List.replicate m Digit.three)).aEven ∧
        q.off = (-1 + (2 * (m : ℤ) + 3) * ((h : ℤ) + 1) - (2 * (m : ℤ) + 2) * K, 2 + h + (2 * (m : ℤ) + 4) * K)) := by
  obtain ⟨hk, hpre⟩ := wk2_trailing _ (TripleBaseProof.tb_trail (m + 1)) K
  have hlt : (List.replicate m Digit.three).length < (wk2 (List.replicate (m + 1) Digit.three) K).length := by
    simp only [wk2, List.length_append, List.length_replicate]; omega
  have hreg := SwapNonvac.regsAt_three_succ m
  have h' : (oddLPieces D.S _ _ _ _ (wk2 (List.replicate (m + 1) Digit.three) K) true true)[i]? = some q := h
  rw [oshape_eq D.S _ _ _ _ _ true _ K hpre hk (w1_three m K) (trip m), init0] at h'
  unfold oshapeL at h'
  rw [nhf_true] at h'
  rcases idx3 _ _ _ K (2 * K + 2) i q h' with ⟨hi, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h0, rfl, hh, rfl⟩
  · refine Or.inl ⟨hi, ?_, ?_⟩
    · show regOdo D.S _ _ (regsAt (List.replicate (m + 1) Digit.three)).2 false = _
      rw [hreg]
      exact congrArg (·.tEven) (JointRot.below_of_lt f _ _ hlt)
    · show (0 : Site) + altOff (List.replicate (m + 1) Digit.three) ((i : ℤ) • (oddKCoeff false true).1) = _
      rw [zero_add, stemOff]
  · refine Or.inr (Or.inl ⟨rfl, ?_, ?_⟩)
    · show regOdo D.S _ _ (regsAt (List.replicate (m + 1) Digit.three)).1 true = _
      rw [hreg]
      rfl
    · show (0 : Site) + altOff (List.replicate (m + 1) Digit.three) (ocB K) + LCorrections.oddBridgeShift true false true = _
      rw [zero_add, bridgeOff]
  · refine Or.inr (Or.inr ⟨h0, rfl, hh, ?_, ?_⟩)
    · show regOdo D.S _ _ (regsAt (List.replicate (m + 1) Digit.three)).2 false = _
      rw [hreg]
      exact congrArg (·.aEven) (JointRot.below_of_lt f _ _ hlt)
    · show (0 : Site) + altOff (List.replicate (m + 1) Digit.three) (ohc K h0) = _
      rw [zero_add, headOff]

theorem length_eq (D : JointData) (f : Word → JSlice) (m K : ℕ) :
    (LStepAssembly.oddPs D f (wk2 (List.replicate (m + 1) Digit.three) K) true true).length = 3 * K + 4 := by
  obtain ⟨hk, hpre⟩ := wk2_trailing _ (TripleBaseProof.tb_trail (m + 1)) K
  show (oddLPieces D.S _ _ _ _ _ true true).length = _
  rw [oshape_eq D.S _ _ _ _ _ true _ K hpre hk (w1_three m K) (trip m)]
  unfold oshapeL
  rw [nhf_true]
  simp only [List.length_append, List.length_map, List.length_range, List.length_singleton]
  omega

/-! ### The tiles -/

theorem stair_b (m : ℕ) (y : Site) (hy : y ∈ stairF (2 * (m : ℤ) + 3)) :
    0 ≤ y.2 ∧ y.2 ≤ 2 * (m : ℤ) + 4 ∧ 0 ≤ y.1 + y.2 ∧ y.1 + y.2 ≤ 2 * (m : ℤ) + 6 := by
  rw [Standard.mem_stairF (d := 2 * (m : ℤ) + 3) (by omega)] at hy
  omega

theorem zero_b (y : Site) (hy : y ∈ WeakStepPaper.paperS.zeroO.dom) :
    0 ≤ y.1 ∧ y.1 ≤ 1 ∧ 0 ≤ y.2 ∧ y.2 ≤ 2 := by
  have := (TripleValues.zeroTile_iff y.1 y.2).1 hy
  omega

theorem alt_b (m : ℕ) (y : Site) (hy : y ∈ paperStairAltTile (2 * (m : ℤ) + 3)) :
    -1 ≤ y.2 ∧ y.2 ≤ 2 * (m : ℤ) + 4 ∧ -(2 * (m : ℤ) + 3) ≤ y.1 + y.2 ∧ y.1 + y.2 ≤ 2 * (m : ℤ) + 7 := by
  simp only [paperStairAltTile, paperStairAltA, paperStairAltB, paperStairAltC, paperStairAltD, Set.mem_union,
    Set.mem_setOf_eq] at hy
  omega

/-- **Two alternate stairs two steps apart along `v_{q,1}` are disjoint.** -/
theorem alt_two (m : ℕ) (a b : ℤ) (h1 : (a, b) ∈ paperStairAltTile (2 * (m : ℤ) + 3))
    (h2 : (a - 2 * (2 * (m : ℤ) + 3), b - 2) ∈ paperStairAltTile (2 * (m : ℤ) + 3)) : False := by
  simp only [paperStairAltTile, paperStairAltA, paperStairAltB, paperStairAltC, paperStairAltD, Set.mem_union,
    Set.mem_setOf_eq] at h1 h2
  omega

/-! ### The positions of the pieces -/

/-- The strips of the pieces at `3^(m+1) 2^K`: rows and `σ = x₁ + x₂`, and the head in local coordinates. -/
theorem pos (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (f : Word → JSlice) (m K : ℕ) (hg : GoodBelow D f (wk2 (List.replicate (m + 1) Digit.three) K).length) (i : ℕ)
    (q : Piece) (h : (LStepAssembly.oddPs D f (wk2 (List.replicate (m + 1) Digit.three) K) true true)[i]? = some q)
    (x : Site) (hx : x ∈ q.placed) :
    (i ≤ K ∧ (2 * (m : ℤ) + 4) * i ≤ x.2 ∧ x.2 ≤ (2 * (m : ℤ) + 4) * i + (2 * (m : ℤ) + 4) ∧
        2 * (i : ℤ) ≤ x.1 + x.2 ∧ x.1 + x.2 ≤ 2 * (i : ℤ) + (2 * (m : ℤ) + 6)) ∨
      (i = K + 1 ∧ (2 * (m : ℤ) + 4) * ((K : ℤ) + 1) - 1 ≤ x.2 ∧
        2 * (K : ℤ) + 1 ≤ x.1 + x.2 ∧ x.1 + x.2 ≤ 2 * (K : ℤ) + 4) ∨
      (∃ h : ℕ, i = K + 2 + h ∧ h < 2 * K + 2 ∧ 1 + (h : ℤ) + (2 * (m : ℤ) + 4) * K ≤ x.2 ∧
        (2 * (m : ℤ) + 4) * ((h : ℤ) + 1) + 2 * K - (2 * (m : ℤ) + 3) ≤ x.1 + x.2 ∧
        x.1 + x.2 ≤ (2 * (m : ℤ) + 4) * ((h : ℤ) + 1) + 2 * K + (2 * (m : ℤ) + 7) ∧
        (x.1 - (-1 + (2 * (m : ℤ) + 3) * ((h : ℤ) + 1) - (2 * (m : ℤ) + 2) * K),
          x.2 - (2 + h + (2 * (m : ℤ) + 4) * K)) ∈ paperStairAltTile (2 * (m : ℤ) + 3)) := by
  have hu : (List.replicate m Digit.three).length < (wk2 (List.replicate (m + 1) Digit.three) K).length := by
    simp only [wk2, List.length_append, List.length_replicate]; omega
  have hb : IsBase (List.replicate m Digit.three) := Or.inr (Or.inl fun d hd => List.eq_of_mem_replicate hd)
  have hPB := SwapBaseTiles.base_tiles_paper D hS f _ hg _ hu hb
  have hEd := (TripleBaseProof.tb_even_full m _ _ hPB).1
  have hAd := (AltSevenFamilyB.baseAEven_three D hA f _ hg m hu).1
  rw [OddBaseK0.mem_placed_iff] at hx
  rcases entry D f m K i q h with ⟨hi, ho, hoff⟩ | ⟨hi, ho, hoff⟩ | ⟨h0, hi, hh, ho, hoff⟩
  · rw [ho, hoff, hEd] at hx
    obtain ⟨b1, b2, b3, b4⟩ := stair_b m _ hx
    simp only [Prod.fst_sub, Prod.snd_sub] at b1 b2 b3 b4
    exact Or.inl ⟨hi, by linarith, by linarith, by linarith, by linarith⟩
  · rw [ho, hoff, hS] at hx
    obtain ⟨b1, b2, b3, b4⟩ := zero_b _ hx
    simp only [Prod.fst_sub, Prod.snd_sub] at b1 b2 b3 b4
    exact Or.inr (Or.inl ⟨hi, by linarith, by linarith, by linarith⟩)
  · rw [ho, hoff] at hx
    have hz : ∀ y : Site, y + ((0 : ℤ), (0 : ℤ)) = y := fun y => by simp
    have hx' := (hAd _).1 hx
    rw [hz] at hx'
    obtain ⟨b1, b2, b3, b4⟩ := alt_b m _ hx'
    simp only [Prod.fst_sub, Prod.snd_sub] at b1 b2 b3 b4
    exact Or.inr (Or.inr ⟨h0, hi, hh, by linarith, by linarith, by linarith, hx'⟩)

/-! ### The separations -/

/-- **`OddStepSepInput` for every joint data.** -/
theorem oddStepSep (D : JointData) : OddStepSepInput D := by
  intro hS hA f m k hg
  have hgk : GoodBelow D f (wk2 (List.replicate (m + 1) Digit.three) k).length := fun u hu =>
    hg u (by simp only [wk2, List.length_append, List.length_replicate] at hu ⊢; omega)
  have hM : (0 : ℤ) ≤ m := by positivity
  have hK : (0 : ℤ) ≤ k := by positivity
  have P := pos D hS hA f m (k + 1) hg
  rw [length_eq D f m k]
  push_cast at P
  refine ⟨fun i p q x hi hp hq hxp hxq _ => ?_, fun i p q r x hi1 hiN hp hq hr hxp hxq hxqe => ?_,
    fun i p q x hiN hp hq hxp hxq => ?_⟩
  · -- the first stem lies in the rows `[0, 2m+4]`
    rcases P 0 p hp x hxp with ⟨-, -, a2, -, -⟩ | ⟨h0, -⟩ | ⟨h, h0, -⟩
    · simp only [Nat.cast_zero, mul_zero, zero_add] at a2
      rcases P i q hq x hxq with ⟨-, b1, -⟩ | ⟨-, b1, -⟩ | ⟨h, -, -, b1, -⟩
      · have hi' : (2 : ℤ) ≤ i := by exact_mod_cast hi
        nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ 2 * (m : ℤ) + 4) (by linarith : (0 : ℤ) ≤ (i : ℤ) - 2)]
      · nlinarith [mul_nonneg hM hK]
      · nlinarith [mul_nonneg hM hK, (by positivity : (0 : ℤ) ≤ h)]
    · omega
    · omega
  · -- the first new head is head `2(k+1)`
    rcases P (3 * k + 4 + 1) p hp x hxp with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨hp', hp0, -, -, s1, -, tp⟩
    · omega
    · omega
    · have ep : hp' = 2 * k + 2 := by omega
      subst ep
      rcases P i q hq x hxq with ⟨hj, -, -, -, s2⟩ | ⟨-, -, -, s2⟩ | ⟨hq', hq0, -, -, -, s2, tq⟩
      · have hj' : (i : ℤ) ≤ k + 1 := by exact_mod_cast hj
        push_cast at s1
        nlinarith [mul_nonneg hM hK]
      · push_cast at s1
        nlinarith [mul_nonneg hM hK]
      · by_cases e1 : hq' = 2 * k + 1
        · -- the last old head
          have hiq : i = 3 * k + 4 := by omega
          subst hiq
          rw [hr, Option.some.injEq] at hq
          subst hq
          exact ⟨hxq, hxqe⟩
        · by_cases e2 : hq' = 2 * k
          · subst e2
            push_cast at tp tq
            refine (alt_two m _ _ tq ?_).elim
            convert tp using 2 <;> ring
          · have hq3 : (hq' : ℤ) + 3 ≤ 2 * k + 2 := by
              have : hq' + 3 ≤ 2 * k + 2 := by omega
              exact_mod_cast this
            push_cast at s1
            nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ 2 * (m : ℤ) + 4)
              (by linarith : (0 : ℤ) ≤ 2 * (k : ℤ) + 2 - ((hq' : ℤ) + 3))]
  · -- the second new head is head `2(k+1)+1`
    rcases P (3 * k + 4 + 2) p hp x hxp with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨hp', hp0, -, -, s1, -, tp⟩
    · omega
    · omega
    · have ep : hp' = 2 * k + 3 := by omega
      subst ep
      rcases P i q hq x hxq with ⟨hj, -, -, -, s2⟩ | ⟨-, -, -, s2⟩ | ⟨hq', hq0, -, -, -, s2, tq⟩
      · have hj' : (i : ℤ) ≤ k + 1 := by exact_mod_cast hj
        push_cast at s1
        nlinarith [mul_nonneg hM hK]
      · push_cast at s1
        nlinarith [mul_nonneg hM hK]
      · by_cases e2 : hq' = 2 * k + 1
        · subst e2
          push_cast at tp tq
          refine alt_two m _ _ tq ?_
          convert tp using 2 <;> ring
        · have hq3 : (hq' : ℤ) + 3 ≤ 2 * k + 3 := by
            have : hq' + 3 ≤ 2 * k + 3 := by omega
            exact_mod_cast this
          push_cast at s1
          nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ 2 * (m : ℤ) + 4)
            (by linarith : (0 : ℤ) ≤ 2 * (k : ℤ) + 3 - ((hq' : ℤ) + 3))]

end FLatticePaper.Tiles.LStepTriple
