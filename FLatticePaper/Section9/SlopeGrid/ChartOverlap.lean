import FLatticePaper.Section9.SlopeGrid.ChartReadings
import FLatticePaper.Section9.SlopeGrid.ChartNormalize
import FLatticePaper.Section9.SlopeGrid.ChartChange

/-! # The overlap of the strip with the lower standard (the proof of Lemma 9.4)

At a nonbase chart word `v δ 3^N` with `z, q > 0` the strip part `J_0` meets the longer lower
standard (`F_*` for `δ = 1`, `P_0` for `δ = 2`) in the rectangle
`[q, 2a - q] × [min(g, a), max(g, a)]`. Both readings there are, up to allowed affine terms, one
standard `R_{z, γ}` of the odd parent at `v`: the lower standard through the normalized `P` (or
`Q`) of `v` and the rectangle rule at `v` (or at its turn), the strip through the normalized `J`
of `v`, the other chart and the rectangle rule at the turn of `v`. The difference of the two
readings is therefore affine; the top row and the side `x = g` (strip rows and frames) force it
to vanish. -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper FLatticePaper.Farey Tiles.StandardClause
open FLatticePaper.Tiles.Standard (swapW)

/-- Linear arithmetic after fixing both charts. -/
local macro "two_chart_omega" h:ident : tactic =>
  `(tactic| (rcases $h:ident with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp only [h1, h2, Nat.cast_one, Nat.cast_ofNat] at * <;> omega))

/-- Linear arithmetic after fixing the chart. -/
local macro "one_chart_omega" h:ident : tactic =>
  `(tactic| (rcases $h:ident with h1 | h1 <;>
    simp only [h1, Nat.cast_one, Nat.cast_ofNat] at * <;> omega))

/-! ### Affine differences on a set of index points -/

/-- `f` agrees on `S` with a rational affine function of the indices. -/
private def AffOn (S : Set (ℤ × ℤ)) (f : ℤ → ℤ → ℚ) : Prop :=
  ∃ α β κ : ℚ, ∀ p ∈ S, f p.1 p.2 = α * p.1 + β * p.2 + κ

private theorem ov_affOn_of_eq {S : Set (ℤ × ℤ)} {f : ℤ → ℤ → ℚ} (E : ℤ → ℤ → ℚ)
    (hE : ∀ j i, E j i = (E 1 0 - E 0 0) * j + (E 0 1 - E 0 0) * i + E 0 0)
    (h : ∀ p ∈ S, f p.1 p.2 = E p.1 p.2) : AffOn S f :=
  ⟨_, _, _, fun p hp => by rw [h p hp, hE]⟩

private theorem ov_affOn_combine {S : Set (ℤ × ℤ)} {F G X Y : ℤ → ℤ → ℚ}
    (h1 : AffOn S (fun j i => F j i - X j i)) (h2 : AffOn S (fun j i => G j i - Y j i))
    (h3 : AffOn S (fun j i => X j i - Y j i)) : AffOn S (fun j i => F j i - G j i) := by
  obtain ⟨α₁, β₁, κ₁, h1⟩ := h1
  obtain ⟨α₂, β₂, κ₂, h2⟩ := h2
  obtain ⟨α₃, β₃, κ₃, h3⟩ := h3
  refine ⟨α₁ - α₂ + α₃, β₁ - β₂ + β₃, κ₁ - κ₂ + κ₃, fun p hp => ?_⟩
  have e1 := h1 p hp
  have e2 := h2 p hp
  have e3 := h3 p hp
  simp only at e1 e2 e3 ⊢
  linear_combination e1 - e2 + e3

/-! ### Symmetries of a standard -/

private theorem ov_std_congr {ρ : ℕ} {u w X Y X' Y' : ℤ} (hX : X = X') (hY : Y = Y') :
    stdGrid ρ u w X Y = stdGrid ρ u w X' Y' := by rw [hX, hY]

private theorem ov_std_reverse {ρ : ℕ} (hρ : ρ = 1 ∨ ρ = 2) (u w j i : ℤ) :
    stdGrid ρ u w (-j) (-i) = stdGrid ρ u w j i := by
  have h := gridFun_reflect (n := 0) (c := 0) (α := 0) (β := 0) (K := 0)
    (admissible_xyMixed hρ ((w : ℚ) / u)) (dvd_zero _) (dvd_zero _)
    (fun j i => by simp only [Profile.eval, xyProfile]; push_cast; ring) j i
  simpa [stdGrid, chartGrid, stdProfile] using h

private theorem ov_std_shift {ρ : ℕ} (hρ : ρ = 1 ∨ ρ = 2) {u w n m α β K : ℤ}
    (hα : (vUnit ρ : ℤ) ∣ α) (hβ : (ρ : ℤ) ∣ β)
    (hn : (w : ℚ) / u * ρ * n = α) (hm : (w : ℚ) / u * ρ * m = β)
    (hK : (w : ℚ) / u * ρ * n * m = K) (j i : ℤ) :
    stdGrid ρ u w (j + n) (i + m) = stdGrid ρ u w j i + α * i + β * j + K := by
  have h := gridFun_add_period (n := n) (c := m) (α := α) (β := β) (K := K)
    (admissible_xyMixed hρ ((w : ℚ) / u)) hα hβ
    (fun j i => by simp only [Profile.eval, xyProfile]; push_cast; rw [← hn, ← hm, ← hK]; ring) j i
  simpa [stdGrid, chartGrid, stdProfile] using h

private theorem ov_std_swap {ρ ρ' : ℕ} (h : (ρ = 1 ∧ ρ' = 2) ∨ (ρ = 2 ∧ ρ' = 1)) {u w u' w' : ℤ}
    (hrel : -((ρ' : ℚ) * ((w' : ℚ) / u')) = ρ * ((w : ℚ) / u)) (j i : ℤ) :
    stdGrid ρ u w j i = stdGrid ρ' u' w' i (-j) := by
  have hprof : stdProfile ρ u w = (xyProfile ρ' ((w' : ℚ) / u') 0 0 0).swapChart 0 0 0 0 0 := by
    simp only [stdProfile, xyProfile, Profile.swapChart, Profile.mk.injEq]
    push_cast
    exact ⟨hrel.symm, by ring, by ring, by ring⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [stdGrid, hprof, chartGrid_one_swapChart (admissible_xyMixed (Or.inr rfl) _) (dvd_zero _)]
    simp only [swapGrid, sub_zero, zero_sub, zero_mul, add_zero]
    rfl
  · rw [stdGrid, hprof, chartGrid_two_swapChart (admissible_xyMixed (Or.inl rfl) _) (dvd_zero _)]
    simp only [swapGrid, sub_zero, zero_sub, zero_mul, add_zero]
    rfl

/-! ### Pieces -/

namespace RectData

private theorem ov_mem_lower_P (D : RectData) {k : ℕ} (hk : k ≤ D.N) :
    D.pieceP k ∈ D.lowerPieces := by
  unfold RectData.lowerPieces
  exact List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.2 ⟨k, List.mem_range.2 (by omega), rfl⟩))

private theorem ov_mem_lower_S (D : RectData) : D.pieceS ∈ D.lowerPieces := by
  unfold RectData.lowerPieces
  exact List.mem_append_right _ (List.mem_singleton.2 rfl)

private theorem ov_mem_lower {D : RectData} {P : Piece} (h : P ∈ D.lowerPieces) :
    P ∈ D.pieces :=
  List.mem_append_left _ (List.mem_append_left _ h)

private theorem ov_mem_opp {D : RectData} {P : Piece} (h : P ∈ D.lowerPieces) :
    D.oppPiece P ∈ D.pieces :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨P, h, rfl⟩))

private theorem ov_val_S (D : RectData) (J I : ℤ) :
    D.pieceS.val J I = stdGrid D.r D.c D.d (J - D.ix (2 * D.a)) (I - D.a) +
      D.b * ((D.r : ℤ) * J) + 2 * D.b * (I - D.a) - 1 := rfl

private theorem ov_val_P (D : RectData) (k : ℕ) (J I : ℤ) :
    (D.pieceP k).val J I = stdGrid D.r D.a D.b (J - D.ix (D.uP k)) I +
      (D.f + 2 * k * D.b) * I + (if k = 0 then D.adjP J I else 0) := rfl

private theorem ov_val_opp (D : RectData) (P : Piece) (J I : ℤ) :
    (D.oppPiece P).val J I = P.val (D.ix (2 * D.a) - J) (D.h - I) -
      D.ell * (2 * D.a - (D.r : ℤ) * J) - 2 * D.b * (D.h - I) + 2 * D.a * D.ell + 1 := rfl

private theorem ov_mem_S (D : RectData) (J I : ℤ) : (J, I) ∈ D.pieceS.region ↔
    2 * D.a ≤ (D.r : ℤ) * J ∧ (D.r : ℤ) * J ≤ 2 * D.a + D.c ∧ D.a ≤ I ∧ I ≤ D.a + D.c :=
  Iff.rfl

private theorem ov_mem_P (D : RectData) (k : ℕ) (J I : ℤ) : (J, I) ∈ (D.pieceP k).region ↔
    D.uP k ≤ (D.r : ℤ) * J ∧ (D.r : ℤ) * J ≤ D.uP k + 2 * D.a ∧ 0 ≤ I ∧ I ≤ D.a :=
  Iff.rfl

private theorem ov_mem_opp_iff (D : RectData) (P : Piece) (J I : ℤ) :
    (J, I) ∈ (D.oppPiece P).region ↔ (D.ix (2 * D.a) - J, D.h - I) ∈ P.region :=
  Iff.rfl

private theorem ov_mem_overlap (D : RectData) (j i : ℤ) : (j, i) ∈ D.overlapRect ↔
    D.q ≤ (D.r : ℤ) * j ∧ (D.r : ℤ) * j ≤ 2 * D.a - D.q ∧ min D.g D.a ≤ i ∧ i ≤ max D.g D.a :=
  Iff.rfl

private theorem ov_r_mul_ix {D : RectData} {x : ℤ} (h : (D.r : ℤ) ∣ x) :
    (D.r : ℤ) * D.ix x = x :=
  Int.mul_ediv_cancel' h

private theorem ov_r_dvd_q {D : RectData} (hD : D.Valid) : (D.r : ℤ) ∣ D.q := by
  rcases hD.r_cases with h | h
  · rw [h]; exact one_dvd _
  · obtain ⟨_, hq, _⟩ := hD.chart_two h
    rw [h]; exact even_iff_two_dvd.mp hq

private theorem ov_r_dvd_two_mul {D : RectData} (hD : D.Valid) (x : ℤ) :
    (D.r : ℤ) ∣ 2 * x := by
  rcases hD.r_cases with h | h
  · rw [h]; exact one_dvd _
  · rw [h]; exact dvd_mul_right _ _

end RectData

/-! ### Words -/

private theorem ov_odd_root {v : Word} (h : ∀ d ∈ v, d = Digit.three) :
    (parentsAt v).odd = ⟨0, 1⟩ := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton u δ ih =>
    have hδ : δ = Digit.three := h δ (by simp)
    subst hδ
    rw [parentsAt_append_singleton]
    exact ih (fun d hd => h d (by simp [hd]))

private theorem ov_even_root {v : Word} (h : ∀ d ∈ v, d = Digit.two) :
    (parentsAt v).even = ⟨1, 1⟩ := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton u δ ih =>
    have hδ : δ = Digit.two := h δ (by simp)
    subst hδ
    rw [parentsAt_append_singleton]
    exact ih (fun d hd => h d (by simp [hd]))

private theorem ov_not_isBase {r : ℕ} {v : Word} (hv : IsChartWord r v)
    (hz : 0 < (chartPair r (parentsAt v).odd).1) (hq : 0 < (chartPair r (parentsAt v).even).1) :
    ¬ Tiles.Standard.IsBase v := by
  have h3 : (∀ d ∈ v, d = Digit.three) → r ≠ 1 := by
    intro h hr; subst hr; rw [ov_odd_root h] at hz; simp [chartPair] at hz
  have h2 : (∀ d ∈ v, d = Digit.two) → r ≠ 2 := by
    intro h hr; subst hr; rw [ov_even_root h] at hq; simp [chartPair] at hq
  rintro (h | h | h)
  · subst h
    rcases hv.r_cases with rfl | rfl
    · exact h3 (by simp) rfl
    · exact h2 (by simp) rfl
  · rcases hv.r_cases with rfl | rfl
    · exact h3 h rfl
    · by_cases hne : v = []
      · subst hne; exact h2 (by simp) rfl
      · exact hv.not_all_three hne h
  · rcases hv.r_cases with rfl | rfl
    · by_cases hne : v = []
      · subst hne; exact h3 (by simp) rfl
      · exact hv.not_all_two hne h
    · exact h2 h rfl

private theorem ov_eq_donorWord {w : Word} (h : ¬ Tiles.Standard.IsBase w) :
    ∃ v one N, w = donorWord v one N := by
  rcases Word.eq_threes_or_eq_donorWord w with ⟨k, rfl⟩ | h'
  · exact absurd (Or.inr (Or.inl fun d hd => List.eq_of_mem_replicate hd)) h
  · exact h'

/-! ### The strip reading for `δ = 2` -/

namespace RectData

/-- For `δ = 2` the strip on the overlap is, up to affine terms, the standard `R_{c', d'}` of
the turn of `v` (its `S_*` or the opposite of its `S_*`). -/
private theorem ov_route_J2 {D D'' : RectData} {VJ VH : ℤ → ℤ → ℤ} {cnd : Prop} [Decidable cnd]
    (hD : D.Valid) (hV'' : D''.Valid) (hRR : D''.RectRule) (hz : 0 < D.z)
    (hone : D.one = false)
    (hrr : (D.r = 1 ∧ D''.r = 2) ∨ (D.r = 2 ∧ D''.r = 1))
    (ha'' : (D.r : ℤ) * D''.a = D.q) (hc'' : (D.r : ℤ) * D''.c = 2 * D.z)
    (hh'' : D''.h = D''.c + 2 * D''.a)
    (hargs : ∀ j i, D.starGrid j i = VJ j (i - D.q) + D.f * ((D.r : ℤ) * j))
    (hoth : ∃ α β K : ℤ, ∀ j i, VJ j i = (if cnd then VH (D.a - i) j
      else VH (i - D.z) (2 * D.a / (D.r : ℤ) - j)) + α * ((D.r : ℤ) * j) + β * i + K)
    (hH : D''.childGrid = VH) :
    AffOn D.overlapRect (fun j i => (D.starGrid j i : ℚ) -
      stdGrid D''.r D''.c D''.d (D.a - i) (j - D.ix D.q)) := by
  obtain ⟨α, β, K, hVJ⟩ := hoth
  have hg : D.g = D.q := by simp [RectData.g, hone]
  have hqa : (D.r : ℤ) * D.ix D.q = D.q := ov_r_mul_ix (ov_r_dvd_q hD)
  have h2a : (D''.r : ℤ) * D''.ix (2 * D''.a) = 2 * D''.a := hV''.r_mul_ix_two_a
  have haz : D.a = D.z + D.q := rfl
  have hz0 := hD.z_nonneg
  by_cases hc : cnd
  · refine ov_affOn_of_eq (fun j i => ((α * ((D.r : ℤ) * j) + β * (i - D.q) + K +
      D.f * ((D.r : ℤ) * j) + D''.b * ((D''.r : ℤ) * (D.a - (i - D.q))) +
      2 * D''.b * (j - D''.a) - 1 : ℤ) : ℚ)) (fun j i => by push_cast; ring) ?_
    rintro ⟨j, i⟩ hp
    rw [ov_mem_overlap] at hp
    have hm : (D.a - (i - D.q), j) ∈ D''.pieceS.region := by
      rw [ov_mem_S]; two_chart_omega hrr
    have e := hRR _ (ov_mem_lower (ov_mem_lower_S D'')) _ hm
    dsimp only at e ⊢
    have hR : stdGrid D''.r D''.c D''.d (D.a - (i - D.q) - D''.ix (2 * D''.a)) (j - D''.a) =
        stdGrid D''.r D''.c D''.d (D.a - i) (j - D.ix D.q) :=
      ov_std_congr (by two_chart_omega hrr) (by two_chart_omega hrr)
    rw [hargs, hVJ, if_pos hc, ← hH, e, ov_val_S, hR]
    push_cast; ring
  · refine ov_affOn_of_eq (fun j i => ((α * ((D.r : ℤ) * j) + β * (i - D.q) + K +
      D.f * ((D.r : ℤ) * j) +
      (D''.b * ((D''.r : ℤ) * (D''.ix (2 * D''.a) - (i - D.q - D.z))) +
        2 * D''.b * (D''.h - (2 * D.a / (D.r : ℤ) - j) - D''.a) - 1) -
      D''.ell * (2 * D''.a - (D''.r : ℤ) * (i - D.q - D.z)) -
      2 * D''.b * (D''.h - (2 * D.a / (D.r : ℤ) - j)) + 2 * D''.a * D''.ell + 1 : ℤ) : ℚ))
      (fun j i => by push_cast; ring) ?_
    rintro ⟨j, i⟩ hp
    rw [ov_mem_overlap] at hp
    have hm : (i - D.q - D.z, 2 * D.a / (D.r : ℤ) - j) ∈ (D''.oppPiece D''.pieceS).region := by
      rw [ov_mem_opp_iff, ov_mem_S]; two_chart_omega hrr
    have e := hRR _ (ov_mem_opp (ov_mem_lower_S D'')) _ hm
    dsimp only at e ⊢
    have hR : stdGrid D''.r D''.c D''.d
        (D''.ix (2 * D''.a) - (i - D.q - D.z) - D''.ix (2 * D''.a))
        (D''.h - (2 * D.a / (D.r : ℤ) - j) - D''.a) =
        stdGrid D''.r D''.c D''.d (D.a - i) (j - D.ix D.q) :=
      ov_std_congr (by two_chart_omega hrr) (by two_chart_omega hrr)
    rw [hargs, hVJ, if_neg hc, ← hH, e, ov_val_opp, ov_val_S, hR]
    push_cast; ring

/-- For `δ = 1` the strip on the overlap is, up to affine terms, the standard `R_{c', d'}` of
the turn of `v`. -/
private theorem ov_route_J1 {D D'' : RectData} {VJ VH : ℤ → ℤ → ℤ} {cnd : Prop} [Decidable cnd]
    (hD : D.Valid) (hV'' : D''.Valid) (hRR : D''.RectRule) (hz : 0 < D.z)
    (hone : D.one = true)
    (hrr : (D.r = 1 ∧ D''.r = 2) ∨ (D.r = 2 ∧ D''.r = 1))
    (ha'' : (D.r : ℤ) * D''.a = D.q) (hc'' : (D.r : ℤ) * D''.c = 2 * D.z)
    (hh'' : D''.h = D''.c + 2 * D''.a)
    (hargs : ∀ j i, D.starGrid j i = VJ (D.ix (2 * D.a) - j) (i - D.a) +
      D.b * ((D.r : ℤ) * j) + 2 * D.b * (i - D.a) - 1)
    (hoth : ∃ α β K : ℤ, ∀ j i, VJ j i = (if cnd then VH (D.a - i) j
      else VH (i - D.z) (2 * D.a / (D.r : ℤ) - j)) + α * ((D.r : ℤ) * j) + β * i + K)
    (hH : D''.childGrid = VH) :
    AffOn D.overlapRect (fun j i => (D.starGrid j i : ℚ) -
      stdGrid D''.r D''.c D''.d (D.g - i) (D.ix D.g - j)) := by
  obtain ⟨α, β, K, hVJ⟩ := hoth
  have hg : D.g = D.a + D.z := by simp [RectData.g, hone]
  have hqa : (D.r : ℤ) * D.ix D.q = D.q := ov_r_mul_ix (ov_r_dvd_q hD)
  have hga : (D.r : ℤ) * D.ix D.g = D.g := ov_r_mul_ix (by
    rw [hg, show D.a + D.z = 2 * D.z + D.q by simp only [RectData.a]; ring]
    exact dvd_add (ov_r_dvd_two_mul hD _) (ov_r_dvd_q hD))
  have h2a : (D.r : ℤ) * D.ix (2 * D.a) = 2 * D.a := hD.r_mul_ix_two_a
  have h2a'' : (D''.r : ℤ) * D''.ix (2 * D''.a) = 2 * D''.a := hV''.r_mul_ix_two_a
  have haz : D.a = D.z + D.q := rfl
  have hz0 := hD.z_nonneg
  have hq0 := hD.q_nonneg
  by_cases hc : cnd
  · refine ov_affOn_of_eq (fun j i => ((α * ((D.r : ℤ) * (D.ix (2 * D.a) - j)) +
      β * (i - D.a) + K + D.b * ((D.r : ℤ) * j) + 2 * D.b * (i - D.a) - 1 +
      (D''.b * ((D''.r : ℤ) * (D.a - (i - D.a))) +
        2 * D''.b * (D.ix (2 * D.a) - j - D''.a) - 1) : ℤ) : ℚ))
      (fun j i => by push_cast; ring) ?_
    rintro ⟨j, i⟩ hp
    rw [ov_mem_overlap] at hp
    have hm : (D.a - (i - D.a), D.ix (2 * D.a) - j) ∈ D''.pieceS.region := by
      rw [ov_mem_S]; two_chart_omega hrr
    have e := hRR _ (ov_mem_lower (ov_mem_lower_S D'')) _ hm
    dsimp only at e ⊢
    have hR : stdGrid D''.r D''.c D''.d (D.a - (i - D.a) - D''.ix (2 * D''.a))
        (D.ix (2 * D.a) - j - D''.a) =
        stdGrid D''.r D''.c D''.d (D.g - i) (D.ix D.g - j) :=
      ov_std_congr (by two_chart_omega hrr) (by two_chart_omega hrr)
    rw [hargs, hVJ, if_pos hc, ← hH, e, ov_val_S, hR]
    push_cast; ring
  · refine ov_affOn_of_eq (fun j i => ((α * ((D.r : ℤ) * (D.ix (2 * D.a) - j)) +
      β * (i - D.a) + K + D.b * ((D.r : ℤ) * j) + 2 * D.b * (i - D.a) - 1 +
      ((D''.b * ((D''.r : ℤ) * (D''.ix (2 * D''.a) - (i - D.a - D.z))) +
        2 * D''.b * (D''.h - (2 * D.a / (D.r : ℤ) - (D.ix (2 * D.a) - j)) - D''.a) - 1) -
      D''.ell * (2 * D''.a - (D''.r : ℤ) * (i - D.a - D.z)) -
      2 * D''.b * (D''.h - (2 * D.a / (D.r : ℤ) - (D.ix (2 * D.a) - j))) +
      2 * D''.a * D''.ell + 1) : ℤ) : ℚ))
      (fun j i => by push_cast; ring) ?_
    rintro ⟨j, i⟩ hp
    rw [ov_mem_overlap] at hp
    have hm : (i - D.a - D.z, 2 * D.a / (D.r : ℤ) - (D.ix (2 * D.a) - j)) ∈
        (D''.oppPiece D''.pieceS).region := by
      rw [ov_mem_opp_iff, ov_mem_S]; two_chart_omega hrr
    have e := hRR _ (ov_mem_opp (ov_mem_lower_S D'')) _ hm
    dsimp only at e ⊢
    have hR : stdGrid D''.r D''.c D''.d
        (D''.ix (2 * D''.a) - (i - D.a - D.z) - D''.ix (2 * D''.a))
        (D''.h - (2 * D.a / (D.r : ℤ) - (D.ix (2 * D.a) - j)) - D''.a) =
        stdGrid D''.r D''.c D''.d (D.g - i) (D.ix D.g - j) :=
      ov_std_congr (by two_chart_omega hrr) (by two_chart_omega hrr)
    rw [hargs, hVJ, if_neg hc, ← hH, e, ov_val_opp, ov_val_S, hR]
    push_cast; ring

/-- For `δ = 1` the lower standard `F_*` on the overlap is, up to affine terms, the standard
`R_{c', d'}` of the turn of `v`. -/
private theorem ov_route_F1 {D D'' : RectData} {VQ VP : ℤ → ℤ → ℤ} {cnd : Prop} [Decidable cnd]
    (hD : D.Valid) (hV'' : D''.Valid) (hRR : D''.RectRule) (hz : 0 < D.z) (hq : 0 < D.q)
    (hone : D.one = true)
    (hrr : (D.r = 1 ∧ D''.r = 2) ∨ (D.r = 2 ∧ D''.r = 1))
    (ha'' : (D.r : ℤ) * D''.a = D.q) (hc'' : (D.r : ℤ) * D''.c = 2 * D.z)
    (hdc : (D''.r : ℤ) ∣ D''.c) (hh'' : D''.h = D''.c + D''.a)
    (hF : ∀ j i, stdGrid D.r D.g D.f j i = VQ (D.ix D.g - j) i + D.f * i)
    (hoth : ∃ α β K : ℤ, ∀ j i, VQ j i = (if cnd then VP (D.g - i) j
      else VP i (D.g / (D.r : ℤ) - j)) + α * ((D.r : ℤ) * j) + β * i + K)
    (hlink : ∀ J I, D''.childGrid J I = VP (J + D''.ix D''.c) I - D''.d * I) :
    AffOn D.overlapRect (fun j i => (D.lowerStd.val j i : ℚ) -
      stdGrid D''.r D''.c D''.d (i - D.a) (j - D.ix D.q)) := by
  obtain ⟨α, β, K, hVQ⟩ := hoth
  have hlink' : ∀ X I, VP X I = D''.childGrid (X - D''.ix D''.c) I + D''.d * I := by
    intro X I; have := hlink (X - D''.ix D''.c) I; rw [sub_add_cancel] at this; omega
  have hlow : ∀ j i, D.lowerStd.val j i = stdGrid D.r D.g D.f j i := by
    intro j i
    simp [RectData.lowerStd, hone, RectData.pieceF, RectData.adjF, hq.ne']
  have hg : D.g = D.a + D.z := by simp [RectData.g, hone]
  have hqa : (D.r : ℤ) * D.ix D.q = D.q := ov_r_mul_ix (ov_r_dvd_q hD)
  have hga : (D.r : ℤ) * D.ix D.g = D.g := ov_r_mul_ix (by
    rw [hg, show D.a + D.z = 2 * D.z + D.q by simp only [RectData.a]; ring]
    exact dvd_add (ov_r_dvd_two_mul hD _) (ov_r_dvd_q hD))
  have h2a'' : (D''.r : ℤ) * D''.ix (2 * D''.a) = 2 * D''.a := hV''.r_mul_ix_two_a
  have hcc : (D''.r : ℤ) * D''.ix D''.c = D''.c := ov_r_mul_ix hdc
  have haz : D.a = D.z + D.q := rfl
  have hz0 := hD.z_nonneg
  by_cases hc : cnd
  · refine ov_affOn_of_eq (fun j i => ((α * ((D.r : ℤ) * (D.ix D.g - j)) + β * i + K +
      D''.d * (D.ix D.g - j) +
      ((D''.b * ((D''.r : ℤ) * (D''.ix (2 * D''.a) - (D.g - i - D''.ix D''.c))) +
        2 * D''.b * (D''.h - (D.ix D.g - j) - D''.a) - 1) -
      D''.ell * (2 * D''.a - (D''.r : ℤ) * (D.g - i - D''.ix D''.c)) -
      2 * D''.b * (D''.h - (D.ix D.g - j)) + 2 * D''.a * D''.ell + 1) + D.f * i : ℤ) : ℚ))
      (fun j i => by push_cast; ring) ?_
    rintro ⟨j, i⟩ hp
    rw [ov_mem_overlap] at hp
    have hm : (D.g - i - D''.ix D''.c, D.ix D.g - j) ∈ (D''.oppPiece D''.pieceS).region := by
      rw [ov_mem_opp_iff, ov_mem_S]; two_chart_omega hrr
    have e := hRR _ (ov_mem_opp (ov_mem_lower_S D'')) _ hm
    dsimp only at e ⊢
    have hR : stdGrid D''.r D''.c D''.d
        (D''.ix (2 * D''.a) - (D.g - i - D''.ix D''.c) - D''.ix (2 * D''.a))
        (D''.h - (D.ix D.g - j) - D''.a) =
        stdGrid D''.r D''.c D''.d (i - D.a) (j - D.ix D.q) :=
      ov_std_congr (by two_chart_omega hrr) (by two_chart_omega hrr)
    rw [hlow, hF, hVQ, if_pos hc, hlink', e, ov_val_opp, ov_val_S, hR]
    push_cast; ring
  · refine ov_affOn_of_eq (fun j i => ((α * ((D.r : ℤ) * (D.ix D.g - j)) + β * i + K +
      D''.d * (D.g / (D.r : ℤ) - (D.ix D.g - j)) +
      (D''.b * ((D''.r : ℤ) * (i - D''.ix D''.c)) +
        2 * D''.b * (D.g / (D.r : ℤ) - (D.ix D.g - j) - D''.a) - 1) + D.f * i : ℤ) : ℚ))
      (fun j i => by push_cast; ring) ?_
    rintro ⟨j, i⟩ hp
    rw [ov_mem_overlap] at hp
    have hm : (i - D''.ix D''.c, D.g / (D.r : ℤ) - (D.ix D.g - j)) ∈ D''.pieceS.region := by
      rw [ov_mem_S]; two_chart_omega hrr
    have e := hRR _ (ov_mem_lower (ov_mem_lower_S D'')) _ hm
    dsimp only at e ⊢
    have hR : stdGrid D''.r D''.c D''.d (i - D''.ix D''.c - D''.ix (2 * D''.a))
        (D.g / (D.r : ℤ) - (D.ix D.g - j) - D''.a) =
        stdGrid D''.r D''.c D''.d (i - D.a) (j - D.ix D.q) :=
      ov_std_congr (by two_chart_omega hrr) (by two_chart_omega hrr)
    rw [hlow, hF, hVQ, if_neg hc, hlink', e, ov_val_S, hR]
    push_cast; ring

/-- For `δ = 2` the lower standard `P_0` on the overlap is, up to affine terms, the standard
`R_{z, γ}` of the odd parent at `v` (the opposite of `P_N` in the rectangle rule at `v`). -/
private theorem ov_route_P {D D' : RectData} {T : TileNums}
    (hD : D.Valid) (hV' : D'.Valid) (hRR : D'.RectRule) (hone : D.one = false) (hq : 0 < D.q)
    (hr' : D'.r = D.r)
    (hstd : stdGrid D.r D.a D.b = chartGrid D.r (normP D.r T))
    (hlink : ∀ j i, D'.childGrid j i =
      chartGrid D.r (normP D.r T) (j + D'.ix D'.c) i - D'.d * i)
    (ha' : D'.a = D.z) (hh' : D'.h = D.a) (hc' : D'.c = D.q) :
    AffOn D.overlapRect (fun j i => (D.lowerStd.val j i : ℚ) -
      stdGrid D.r D'.a D'.b (D.ix (2 * D.z) + D.ix D.q - j) (D.a - i)) := by
  have hlink' : ∀ X I, chartGrid D.r (normP D.r T) X I =
      D'.childGrid (X - D'.ix D'.c) I + D'.d * I := by
    intro X I; have := hlink (X - D'.ix D'.c) I; rw [sub_add_cancel] at this; omega
  have hlow : D.lowerStd = D.pieceP 0 := by simp [RectData.lowerStd, hone]
  have hadj0 : ∀ J I, D.adjP J I = 0 := by intro J I; simp [RectData.adjP, hq.ne']
  have hadj' : ∀ X Y, (if D'.N = 0 then D'.adjP X Y else 0) = 0 := by
    intro X Y
    split_ifs with hN
    · simp only [RectData.adjP]
      rw [if_neg]
      rintro ⟨hq0, hone'⟩
      have hg0 : D'.g = 0 := by simp [RectData.g, hone', hq0]
      have := hV'.g_zero hg0
      omega
    · rfl
  have hg : D.g = D.q := by simp [RectData.g, hone]
  have huP : D.ix (D.uP 0) = D.ix D.q := by simp [RectData.uP, hg]
  have huP' : D'.uP D'.N = D'.c := rfl
  have hixuP' : D'.ix (D'.uP D'.N) = D'.ix D'.c := rfl
  have hqa : (D.r : ℤ) * D.ix D.q = D.q := ov_r_mul_ix (ov_r_dvd_q hD)
  have h2z : (D.r : ℤ) * D.ix (2 * D.z) = 2 * D.z := ov_r_mul_ix (ov_r_dvd_two_mul hD _)
  have h2a' : (D'.r : ℤ) * D'.ix (2 * D'.a) = 2 * D'.a := hV'.r_mul_ix_two_a
  have hcc : (D'.r : ℤ) * D'.ix D'.c = D'.c := ov_r_mul_ix (by
    rw [hc', hr']; exact ov_r_dvd_q hD)
  have hrr : (D.r = 1 ∧ D'.r = 1) ∨ (D.r = 2 ∧ D'.r = 2) := by
    rcases hD.r_cases with h | h <;> simp [h, hr']
  have haz : D.a = D.z + D.q := rfl
  have hz0 := hD.z_nonneg
  refine ov_affOn_of_eq (fun j i => (((D'.f + 2 * (D'.N : ℤ) * D'.b) * (D'.h - i) -
      D'.ell * (2 * D'.a - (D'.r : ℤ) * (j - D.ix (D.uP 0) - D'.ix D'.c)) -
      2 * D'.b * (D'.h - i) + 2 * D'.a * D'.ell + 1 + D'.d * i +
      (D.f + 2 * ((0 : ℕ) : ℤ) * D.b) * i : ℤ) : ℚ))
    (fun j i => by push_cast; ring) ?_
  rintro ⟨j, i⟩ hp
  rw [ov_mem_overlap] at hp
  have hm : (j - D.ix (D.uP 0) - D'.ix D'.c, i) ∈ (D'.oppPiece (D'.pieceP D'.N)).region := by
    rw [ov_mem_opp_iff, ov_mem_P]; two_chart_omega hrr
  have e := hRR _ (ov_mem_opp (ov_mem_lower_P D' le_rfl)) _ hm
  dsimp only at e ⊢
  have hR : stdGrid D'.r D'.a D'.b
      (D'.ix (2 * D'.a) - (j - D.ix (D.uP 0) - D'.ix D'.c) - D'.ix (D'.uP D'.N)) (D'.h - i) =
      stdGrid D.r D'.a D'.b (D.ix (2 * D.z) + D.ix D.q - j) (D.a - i) := by
    rw [hr']; exact ov_std_congr (by two_chart_omega hrr) (by two_chart_omega hrr)
  rw [hlow, ov_val_P, if_pos rfl, hadj0, hstd, hlink', e, ov_val_opp, ov_val_P, hadj', hR]
  push_cast; ring

end RectData

/-! ### The two readings of `R_{z, γ}` agree up to affine terms -/

namespace RectData

/-- For `δ = 2`: the reading of `P_0` and the reading of the strip, one in each chart, differ
by an affine function (one change of chart and one period). -/
private theorem ov_combo2 {D D' D'' : RectData} (hD : D.Valid) (hV' : D'.Valid)
    (hrr : (D.r = 1 ∧ D''.r = 2) ∨ (D.r = 2 ∧ D''.r = 1)) (hr' : D'.r = D.r)
    (ha' : D'.a = D.z) (hz : 0 < D.z) (hc'' : (D.r : ℤ) * D''.c = 2 * D.z)
    (hd'' : D''.d = -(D.r : ℤ) * D'.b) :
    AffOn D.overlapRect (fun j i =>
      (stdGrid D.r D'.a D'.b (D.ix (2 * D.z) + D.ix D.q - j) (D.a - i) : ℚ) -
        stdGrid D''.r D''.c D''.d (D.a - i) (j - D.ix D.q)) := by
  have hzq : (D.z : ℚ) ≠ 0 := by exact_mod_cast hz.ne'
  have hcQ : (D.r : ℚ) * D''.c = 2 * D.z := by exact_mod_cast hc''
  have hrel : -((D''.r : ℚ) * ((D''.d : ℚ) / D''.c)) = D.r * ((D'.b : ℚ) / D'.a) := by
    rw [hd'', ha']
    rcases hrr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [h1, h2, Nat.cast_one, Nat.cast_ofNat] at hcQ ⊢
    · have : (D''.c : ℚ) = 2 * D.z := by linarith
      rw [this]; push_cast; field_simp
    · have : (D''.c : ℚ) = D.z := by linarith
      rw [this]; push_cast; field_simp
  have h2z : (D.r : ℤ) * D.ix (2 * D.z) = 2 * D.z := ov_r_mul_ix (ov_r_dvd_two_mul hD _)
  have h2zQ : (D.r : ℚ) * D.ix (2 * D.z) = 2 * D.z := by exact_mod_cast h2z
  have hα : (vUnit D.r : ℤ) ∣ 2 * D'.b := by rw [← hr']; exact hV'.s_dvd_two_b
  have hn : (D'.b : ℚ) / D'.a * D.r * D.ix (2 * D.z) = ((2 * D'.b : ℤ) : ℚ) := by
    rw [ha', mul_assoc, h2zQ]; push_cast; field_simp
  refine ov_affOn_of_eq (fun j i => ((2 * D'.b * (D.a - i) : ℤ) : ℚ))
    (fun j i => by push_cast; ring) ?_
  rintro ⟨j, i⟩ _
  dsimp only
  rw [ov_std_congr (X' := (D.ix D.q - j) + D.ix (2 * D.z)) (Y' := (D.a - i) + 0) (by ring)
      (by ring),
    ov_std_shift (β := 0) (K := 0) hD.r_cases hα (dvd_zero _) hn (by simp) (by simp),
    ov_std_swap hrr hrel, neg_sub]
  push_cast; ring

/-- For `δ = 1`: the readings of `F_*` and of the strip in the other chart differ by an affine
function (one reversal and one period of `R_{c', d'}`). -/
private theorem ov_combo1 {D D'' : RectData} (hD : D.Valid) (hV'' : D''.Valid)
    (hone : D.one = true) (hz : 0 < D.z)
    (hrr : (D.r = 1 ∧ D''.r = 2) ∨ (D.r = 2 ∧ D''.r = 1)) (hc'' : (D.r : ℤ) * D''.c = 2 * D.z) :
    AffOn D.overlapRect (fun j i =>
      (stdGrid D''.r D''.c D''.d (i - D.a) (j - D.ix D.q) : ℚ) -
        stdGrid D''.r D''.c D''.d (D.g - i) (D.ix D.g - j)) := by
  have hg : D.g = D.a + D.z := by simp [RectData.g, hone]
  have haz : D.a = D.z + D.q := rfl
  have hqa : (D.r : ℤ) * D.ix D.q = D.q := ov_r_mul_ix (ov_r_dvd_q hD)
  have hga : (D.r : ℤ) * D.ix D.g = D.g := ov_r_mul_ix (by
    rw [hg, show D.a + D.z = 2 * D.z + D.q by simp only [RectData.a]; ring]
    exact dvd_add (ov_r_dvd_two_mul hD _) (ov_r_dvd_q hD))
  have hrz : (D''.r : ℤ) * D.z = D''.c := by two_chart_omega hrr
  have hcq : (D''.c : ℚ) ≠ 0 := by
    have : 0 < D''.c := by two_chart_omega hrr
    exact_mod_cast this.ne'
  have hrzQ : (D''.r : ℚ) * D.z = D''.c := by exact_mod_cast hrz
  have hn : (D''.d : ℚ) / D''.c * D''.r * D.z = D''.d := by
    rw [mul_assoc, hrzQ]; field_simp
  have hm : (D''.d : ℚ) / D''.c * D''.r * D''.c = ((D''.r * D''.d : ℤ) : ℚ) := by
    push_cast; field_simp
  have hK : (D''.d : ℚ) / D''.c * D''.r * D.z * D''.c = ((D''.d * D''.c : ℤ) : ℚ) := by
    rw [hn]; push_cast; ring
  refine ov_affOn_of_eq (fun j i =>
    ((-(D''.d * (D.ix D.q - j) + D''.r * D''.d * (D.a - i) + D''.d * D''.c) : ℤ) : ℚ))
    (fun j i => by push_cast; ring) ?_
  rintro ⟨j, i⟩ _
  dsimp only
  rw [ov_std_congr (X' := -(D.a - i)) (Y' := -(D.ix D.q - j)) (u := D''.c) (by ring) (by ring),
    ov_std_reverse hV''.r_cases,
    ov_std_congr (X' := (D.a - i) + D.z) (Y' := (D.ix D.q - j) + D''.c) (u := D''.c)
      (X := D.g - i) (Y := D.ix D.g - j) (by omega) (by two_chart_omega hrr),
    ov_std_shift hV''.r_cases hV''.s_dvd_d (dvd_mul_right _ _) hn hm hK]
  push_cast; ring

/-! ### The difference vanishes -/

private theorem ov_zero_of_three {D : RectData} {F : ℤ → ℤ → ℚ} {α β κ : ℚ}
    (h : ∀ p ∈ D.overlapRect, F p.1 p.2 = α * p.1 + β * p.2 + κ) {j₀ j₁ i₀ : ℤ}
    (hj : j₁ ≠ j₀)
    (h1 : (j₀, i₀) ∈ D.overlapRect) (h2 : (j₁, i₀) ∈ D.overlapRect)
    (h3 : (j₀, i₀ - 1) ∈ D.overlapRect) (z1 : F j₀ i₀ = 0) (z2 : F j₁ i₀ = 0)
    (z3 : F j₀ (i₀ - 1) = 0) : ∀ p ∈ D.overlapRect, F p.1 p.2 = 0 := by
  have e1 := h _ h1
  have e2 := h _ h2
  have e3 := h _ h3
  simp only at e1 e2 e3
  rw [z1] at e1; rw [z2] at e2; rw [z3] at e3
  push_cast at e2 e3
  have hjQ : ((j₁ : ℚ) - j₀) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hj)
  have hα : α = 0 := by
    have : α * ((j₁ : ℚ) - j₀) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hjQ
  have hβ : β = 0 := by subst hα; linarith
  have hκ : κ = 0 := by subst hα hβ; linarith
  intro p hp
  rw [h p hp, hα, hβ, hκ]; ring

private theorem ov_overlap_of_zero {D : RectData}
    (h : ∀ p ∈ D.overlapRect, ((D.lowerStd.val p.1 p.2 : ℚ) - D.starGrid p.1 p.2) = 0) :
    ∃ α β κ : ℤ, ∀ p ∈ D.overlapRect,
      D.lowerStd.val p.1 p.2 - D.starGrid p.1 p.2 = α * ((D.r : ℤ) * p.1) + β * p.2 + κ := by
  refine ⟨0, 0, 0, fun p hp => ?_⟩
  have := h p hp
  have : (D.lowerStd.val p.1 p.2 - D.starGrid p.1 p.2 : ℤ) = 0 := by exact_mod_cast this
  simp [this]

/-- `δ = 2`: an affine difference on the overlap vanishes, by the top row `y = a` and the side
`x = g = q`. -/
private theorem ov_final_two {D : RectData} (hD : D.Valid) (hone : D.one = false)
    (hz : 0 < D.z) (hq : 0 < D.q)
    (haff : AffOn D.overlapRect (fun j i => (D.lowerStd.val j i : ℚ) - D.starGrid j i)) :
    D.OverlapAffine := by
  intro _ _
  obtain ⟨α, β, κ, h⟩ := haff
  have hg : D.g = D.q := by simp [RectData.g, hone]
  have haz : D.a = D.z + D.q := rfl
  have hqa : (D.r : ℤ) * D.ix D.q = D.q := ov_r_mul_ix (ov_r_dvd_q hD)
  have hqaQ : (D.r : ℚ) * D.ix D.q = D.q := by exact_mod_cast hqa
  have hrc := hD.r_cases
  have haQ : (D.a : ℚ) ≠ 0 := by
    have : 0 < D.a := by omega
    exact_mod_cast this.ne'
  have hval : ∀ j i, D.lowerStd.val j i = stdGrid D.r D.a D.b (j - D.ix D.q) i + D.f * i := by
    intro j i
    have hlow : D.lowerStd = D.pieceP 0 := by simp [RectData.lowerStd, hone]
    have huP : D.ix (D.uP 0) = D.ix D.q := by simp [RectData.uP, hg]
    rw [hlow, ov_val_P, if_pos rfl, huP]
    simp [RectData.adjP, hq.ne']
  obtain ⟨rows, col⟩ := hD.stripRows hq
  have frame := hD.frames.2.1
  have hdet : (D.b : ℚ) * D.q - D.a * D.f = 1 := by
    have := hD.det; rw [hg] at this; exact_mod_cast this
  have top : ∀ j, D.q ≤ (D.r : ℤ) * j → (D.r : ℤ) * j ≤ 2 * D.a - D.q →
      (D.lowerStd.val j D.a : ℚ) - D.starGrid j D.a = 0 := by
    intro j h1 h2
    have hs := (rows j (by omega) (by omega)).2
    rw [if_pos (by omega)] at hs
    have hf := frame (j - D.ix D.q) D.a (Or.inr (Or.inr (Or.inr rfl)))
    rw [hval, hs]
    push_cast
    rw [hf]
    push_cast
    rw [mul_sub, hqaQ]
    field_simp
    linear_combination (-1 : ℚ) * hdet
  have side : ∀ i, min D.g D.a ≤ i → i ≤ max D.g D.a →
      (D.lowerStd.val (D.ix D.q) i : ℚ) - D.starGrid (D.ix D.q) i = 0 := by
    intro i h1 h2
    have hs := col i h1 h2
    rw [hg] at hs
    rw [hval, sub_self, stdGrid_zero hrc, hs]
    push_cast; ring
  apply ov_overlap_of_zero
  refine ov_zero_of_three (F := fun j i => (D.lowerStd.val j i : ℚ) - D.starGrid j i) h
    (j₀ := D.ix D.q) (j₁ := D.ix D.q + 1) (i₀ := D.a) (by omega) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [ov_mem_overlap]; one_chart_omega hrc
  · rw [ov_mem_overlap]; one_chart_omega hrc
  · rw [ov_mem_overlap]; one_chart_omega hrc
  · exact top _ (by omega) (by omega)
  · exact top _ (by one_chart_omega hrc) (by one_chart_omega hrc)
  · exact side _ (by omega) (by omega)

/-- `δ = 1`: an affine difference on the overlap vanishes, by the top row `y = g` and the side
`x = g`. -/
private theorem ov_final_one {D : RectData} (hD : D.Valid) (hone : D.one = true)
    (hz : 0 < D.z) (hq : 0 < D.q)
    (haff : AffOn D.overlapRect (fun j i => (D.lowerStd.val j i : ℚ) - D.starGrid j i)) :
    D.OverlapAffine := by
  intro _ _
  obtain ⟨α, β, κ, h⟩ := haff
  have hg : D.g = D.a + D.z := by simp [RectData.g, hone]
  have haz : D.a = D.z + D.q := rfl
  have hga : (D.r : ℤ) * D.ix D.g = D.g := ov_r_mul_ix (by
    rw [hg, show D.a + D.z = 2 * D.z + D.q by simp only [RectData.a]; ring]
    exact dvd_add (ov_r_dvd_two_mul hD _) (ov_r_dvd_q hD))
  have hgaQ : (D.r : ℚ) * D.ix D.g = D.g := by exact_mod_cast hga
  have hrc := hD.r_cases
  have hg0 : D.g ≠ 0 := by omega
  have hgQ : (D.g : ℚ) ≠ 0 := by exact_mod_cast hg0
  have hval : ∀ j i, D.lowerStd.val j i = stdGrid D.r D.g D.f j i := by
    intro j i
    simp [RectData.lowerStd, hone, RectData.pieceF, RectData.adjF, hq.ne']
  obtain ⟨rows, col⟩ := hD.stripRows hq
  have frame := hD.frames.1 hg0
  have top : ∀ j, D.q ≤ (D.r : ℤ) * j → (D.r : ℤ) * j ≤ 2 * D.a - D.q →
      (D.lowerStd.val j D.g : ℚ) - D.starGrid j D.g = 0 := by
    intro j h1 h2
    have hs := (rows j (by omega) (by omega)).1
    rw [if_neg (by omega)] at hs
    have hf := frame j D.g (Or.inr (Or.inr (Or.inr rfl)))
    rw [hval, hs, hf]
    push_cast
    field_simp
    ring
  have side : ∀ i, min D.g D.a ≤ i → i ≤ max D.g D.a →
      (D.lowerStd.val (D.ix D.g) i : ℚ) - D.starGrid (D.ix D.g) i = 0 := by
    intro i h1 h2
    have hf := frame (D.ix D.g) i (Or.inr (Or.inl hga))
    rw [hval, col i h1 h2, hf, hgaQ]
    push_cast
    field_simp
    ring
  apply ov_overlap_of_zero
  refine ov_zero_of_three (F := fun j i => (D.lowerStd.val j i : ℚ) - D.starGrid j i) h
    (j₀ := D.ix D.g) (j₁ := D.ix D.g - 1) (i₀ := D.g) (by omega) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [ov_mem_overlap]; one_chart_omega hrc
  · rw [ov_mem_overlap]; one_chart_omega hrc
  · rw [ov_mem_overlap]; one_chart_omega hrc
  · exact top _ (by one_chart_omega hrc) (by one_chart_omega hrc)
  · exact top _ (by one_chart_omega hrc) (by one_chart_omega hrc)
  · exact side _ (by omega) (by omega)

end RectData

/-! ### The overlap clause -/

/-- **The overlap clause** (the proof of Lemma 9.4): at a nonbase chart word `v δ 3^N` with `z, q > 0`,
given the rectangle rule below the length of `v` plus one, the lower standard meeting `J_0`
(`F_*` for `δ = 1`, `P_0` for `δ = 2`) and the strip `J_*` differ by an affine function on
the overlap `[q, 2a - q] × [min(g, a), max(g, a)]` (in fact they agree there). -/
theorem overlapStatement : OverlapStatement := by
  intro r v one N hw hnb hcl eps heps hz hq
  have hr := hw.r_cases
  have hD := valid_of_not_isBase r v one N eps hw hnb heps
  obtain ⟨hv, -⟩ := hw.origin
  have hvnb : ¬ Tiles.Standard.IsBase v := ov_not_isBase hv hz hq
  have hrr : (r = 1 ∧ otherChart r = 2) ∨ (r = 2 ∧ otherChart r = 1) := by
    rcases hr with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hr2 : otherChart r = 1 ∨ otherChart r = 2 := by
    rcases hrr with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  have hsw : IsChartWord (otherChart r) (swapW v) := by
    rcases hr with rfl | rfl
    · exact (isChartWord_two_swapW v).2 hv
    · exact (isChartWord_one_swapW v).2 hv
  have hswnb : ¬ Tiles.Standard.IsBase (swapW v) := by rwa [isBase_swapW]
  have hRs : RectRuleAt (otherChart r) (swapW v) :=
    (hcl _ _ hsw (by simp [swapW])).1 hswnb
  obtain ⟨u, o2, M, hu⟩ := ov_eq_donorWord hswnb
  have hturn : (r : ℤ) * (tileNums (otherChart r) (swapW v)).z = (tileNums r v).q ∧
      (r : ℤ) * (tileNums (otherChart r) (swapW v)).q = 2 * (tileNums r v).z ∧
      (tileNums (otherChart r) (swapW v)).wq = -(r : ℤ) * (tileNums r v).wz ∧
      (tileNums (otherChart r) (swapW v)).e = (tileNums r v).e := by
    rcases hr with rfl | rfl
    · have S := swapNums v
      have h1 := S.z_eq
      have h2 := S.q_eq
      have h3 := S.wq_eq'
      simp only [show otherChart 1 = 2 from rfl, Nat.cast_one]
      exact ⟨by omega, by omega, by omega, S.e_eq⟩
    · have S := swapNums' v
      have h1 := S.z_eq
      have h2 := S.q_eq
      have h3 := S.wq_eq
      simp only [show otherChart 2 = 1 from rfl, Nat.cast_ofNat]
      exact ⟨by omega, by omega, by omega, S.e_eq.symm⟩
  rw [hu] at hturn
  have hsw' : IsChartWord (otherChart r) (donorWord u o2 M) := hu ▸ hsw
  have hswnb' : ¬ Tiles.Standard.IsBase (donorWord u o2 M) := hu ▸ hswnb
  have hV'' : ∀ ε ≤ 1, (rectData (otherChart r) u o2 M ε).Valid :=
    fun ε hε => valid_of_not_isBase _ u o2 M ε hsw' hswnb' hε
  have hRR'' : ∀ ε ≤ 1, (rectData (otherChart r) u o2 M ε).RectRule :=
    fun ε hε => hRs u o2 M hu ε hε
  have ha'' : ∀ ε, (r : ℤ) * (rectData (otherChart r) u o2 M ε).a =
      (rectData r v one N eps).q := fun ε => by
    rw [← tileNums_donorWord_z (otherChart r) u o2 M ε]; exact hturn.1
  have hc'' : ∀ ε, (r : ℤ) * (rectData (otherChart r) u o2 M ε).c =
      2 * (rectData r v one N eps).z := fun ε => by
    rw [← tileNums_donorWord_q (otherChart r) u o2 M ε]; exact hturn.2.1
  have hd'' : ∀ ε, (rectData (otherChart r) u o2 M ε).d =
      -(r : ℤ) * ((tileNums r v).e * (tileNums r v).wz) := fun ε => by
    rw [rectData_d_eq, hturn.2.2.1, hturn.2.2.2]; ring
  have hh0 : (rectData (otherChart r) u o2 M 0).h =
      (rectData (otherChart r) u o2 M 0).c + (rectData (otherChart r) u o2 M 0).a := by
    simp only [RectData.h, RectData.c, RectData.t, rectData_N, rectData_eps]; push_cast; ring
  have hh1 : (rectData (otherChart r) u o2 M 1).h =
      (rectData (otherChart r) u o2 M 1).c + 2 * (rectData (otherChart r) u o2 M 1).a := by
    simp only [RectData.h, RectData.c, RectData.t, rectData_N, rectData_eps]; push_cast; ring
  have hH : (rectData (otherChart r) u o2 M 1).childGrid =
      chartGrid (otherChart r) (normH (otherChart r) (tileNums (otherChart r) (swapW v))) := by
    rw [hu]; exact childLinkH u o2 M _
  cases one
  · -- `δ = 2`
    obtain ⟨v', o1, N1, rfl⟩ := ov_eq_donorWord hvnb
    have hV' := valid_of_not_isBase r v' o1 N1 0 hv hvnb (Nat.zero_le _)
    have hRv : (rectData r v' o1 N1 0).RectRule :=
      (hcl r _ hv (by omega)).1 hvnb v' o1 N1 rfl 0 (Nat.zero_le _)
    have hstd : stdGrid r (rectData r (donorWord v' o1 N1) false N eps).a
        (rectData r (donorWord v' o1 N1) false N eps).b =
        chartGrid r (normP r (tileNums r (donorWord v' o1 N1))) := by
      rw [stdGrid]; congr 1
      simp only [stdProfile, normP]
      rw [rectData_b_origin]
      simp only [Bool.false_eq_true, if_false, one_mul]
      push_cast; rfl
    have h1 := RectData.ov_route_P (D := rectData r (donorWord v' o1 N1) false N eps)
      (D' := rectData r v' o1 N1 0) (T := tileNums r (donorWord v' o1 N1)) hD hV' hRv rfl hq
      rfl hstd (fun j i => childLinkP v' o1 N1 hr j i)
      (tileNums_donorWord_z r v' o1 N1 0).symm (rectData_h_zero r v' o1 N1)
      (tileNums_donorWord_q r v' o1 N1 0).symm
    have h2 := RectData.ov_route_J2 (D := rectData r (donorWord v' o1 N1) false N eps)
      (D'' := rectData (otherChart r) u o2 M 1)
      (VJ := chartGrid r (normJ r (tileNums r (donorWord v' o1 N1))))
      (VH := chartGrid (otherChart r) (normH (otherChart r)
        (tileNums (otherChart r) (swapW (donorWord v' o1 N1)))))
      hD (hV'' 1 le_rfl) (hRR'' 1 le_rfl) hz rfl hrr (ha'' 1) (hc'' 1) hh1
      (fun j i => by
        have h := argsLink (donorWord v' o1 N1) false N hr eps j i
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact h)
      (otherChartJ_of hr _) hH
    have h3 := RectData.ov_combo2 (D := rectData r (donorWord v' o1 N1) false N eps)
      (D' := rectData r v' o1 N1 0) (D'' := rectData (otherChart r) u o2 M 1) hD hV' hrr rfl
      (tileNums_donorWord_z r v' o1 N1 0).symm hz (hc'' 1)
      (by rw [hd'' 1, rectData_b_eq r v' o1 N1 0]; rfl)
    exact RectData.ov_final_two hD rfl hz hq (ov_affOn_combine
      (F := fun j i => ((rectData r (donorWord v' o1 N1) false N eps).lowerStd.val j i : ℚ))
      (G := fun j i => ((rectData r (donorWord v' o1 N1) false N eps).starGrid j i : ℚ))
      (X := fun j i => (stdGrid r (rectData r v' o1 N1 0).a (rectData r v' o1 N1 0).b
        ((rectData r (donorWord v' o1 N1) false N eps).ix
          (2 * (rectData r (donorWord v' o1 N1) false N eps).z) +
          (rectData r (donorWord v' o1 N1) false N eps).ix
            (rectData r (donorWord v' o1 N1) false N eps).q - j)
        ((rectData r (donorWord v' o1 N1) false N eps).a - i) : ℚ))
      (Y := fun j i => (stdGrid (otherChart r) (rectData (otherChart r) u o2 M 1).c
        (rectData (otherChart r) u o2 M 1).d
        ((rectData r (donorWord v' o1 N1) false N eps).a - i)
        (j - (rectData r (donorWord v' o1 N1) false N eps).ix
          (rectData r (donorWord v' o1 N1) false N eps).q) : ℚ))
      h1 h2 h3) hz hq
  · -- `δ = 1`
    set D := rectData r v true N eps with hDdef
    set T := tileNums r v with hT
    have hzT : T.z = D.z := rfl
    have hDone : D.one = true := rfl
    have hDr : D.r = r := rfl
    have hqT : T.q = D.q := rfl
    have hg : D.g = T.h := by
      simp only [RectData.g, hDone, ↓reduceIte, RectData.a, TileNums.h, hzT, hqT]; ring
    have hγ : D.γ = -T.e * T.wz := by
      show chartSign (donorWord v true N) * T.wz = _
      rw [chartSign_donorWord]; simp [hT, tileNums_e]
    have hφ : D.φ = -T.e * T.wq := by
      show chartSign (donorWord v true N) * T.wq = _
      rw [chartSign_donorWord]; simp [hT, tileNums_e]
    have hf : D.f = -(T.e * T.wh) := by
      simp only [RectData.f, hDone, ↓reduceIte, hγ, hφ, TileNums.wh]; ring
    have hQstd : stdGrid r T.h (T.e * T.wh) = chartGrid r (normQ r T) := by
      rw [stdGrid]; congr 1
      simp only [stdProfile, normQ]
      push_cast; rfl
    have hF : ∀ j i, stdGrid D.r D.g D.f j i =
        chartGrid r (normQ r T) (D.ix D.g - j) i + D.f * i := by
      intro j i
      have h := stdReflect hr (u := T.h) (w := T.e * T.wh) (μ := 1) (tileNums_h_pos r v).ne'
        (by rw [one_mul]; exact tileNums_r_dvd_h v hr)
        (by rw [one_mul]; exact Dvd.dvd.mul_left (tileNums_s_dvd_reflQ v hr) _) j i
      rw [hg, hf]
      show stdGrid r T.h (-(T.e * T.wh)) j i = _
      rw [h, hQstd]
      simp only [RectData.ix, one_mul, hDr]
      ring
    have h1 := RectData.ov_route_F1 (D := D) (D'' := rectData (otherChart r) u o2 M 0)
      (VQ := chartGrid r (normQ r T))
      (VP := chartGrid (otherChart r) (normP (otherChart r)
        (tileNums (otherChart r) (swapW v))))
      hD (hV'' 0 (Nat.zero_le _)) (hRR'' 0 (Nat.zero_le _)) hz hq rfl hrr (ha'' 0) (hc'' 0)
      (rectData_r_dvd_c u o2 M hr2 0) hh0 hF
      (by
        obtain ⟨α, β, K, h⟩ := otherChartQ_of hr v
        exact ⟨α, β, K, fun j i => by rw [hg]; exact h j i⟩)
      (fun J I => by rw [hu]; exact childLinkP u o2 M hr2 J I)
    have h2 := RectData.ov_route_J1 (D := D) (D'' := rectData (otherChart r) u o2 M 1)
      (VJ := chartGrid r (normJ r T))
      (VH := chartGrid (otherChart r) (normH (otherChart r)
        (tileNums (otherChart r) (swapW v))))
      hD (hV'' 1 le_rfl) (hRR'' 1 le_rfl) hz rfl hrr (ha'' 1) (hc'' 1) hh1
      (fun j i => by
        have h := argsLink v true N hr eps j i
        simp only [↓reduceIte] at h
        exact h)
      (otherChartJ_of hr _) hH
    have h3 := RectData.ov_combo1 (D := D) (D'' := rectData (otherChart r) u o2 M 1) hD
      (hV'' 1 le_rfl) rfl hz hrr (hc'' 1)
    exact RectData.ov_final_one hD rfl hz hq (ov_affOn_combine
      (F := fun j i => (D.lowerStd.val j i : ℚ))
      (G := fun j i => (D.starGrid j i : ℚ))
      (X := fun j i => (stdGrid (otherChart r) (rectData (otherChart r) u o2 M 1).c
        (rectData (otherChart r) u o2 M 1).d (i - D.a) (j - D.ix D.q) : ℚ))
      (Y := fun j i => (stdGrid (otherChart r) (rectData (otherChart r) u o2 M 1).c
        (rectData (otherChart r) u o2 M 1).d (D.g - i) (D.ix D.g - j) : ℚ))
      h1 h2 h3) hz hq

end FLatticePaper.Section9.SlopeGrid
