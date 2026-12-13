import FLatticePaper.Tiles.JointFamily

/-! Value agreements on expanded alternate masks. -/

namespace FLatticePaper.Tiles

open JointFamily

/-- The common field on two adjacent full placements has the corresponding
difference at equal local points of the two copies. -/
theorem adjacent_placed_fields_difference (P : PartialOdometer) (g : Field)
    (off aff step slope : Site) (k₁ k₂ τ : ℤ)
    (hbase : ∀ z, z ∈ P.dom → z + step ∈ P.dom →
      P.val (z + step) - P.val z = dotS slope z + τ)
    (hmeet : ∃ z, z ∈ P.dom ∧ z + step ∈ P.dom)
    (h₁ : ∀ z ∈ P.dom, g (off + z) = P.val z + dotS aff (off + z) + k₁)
    (h₂ : ∀ z ∈ P.dom, g (off + step + z) =
      P.val z + dotS (aff + slope) (off + step + z) + k₂) :
    ∀ z ∈ P.dom, g (off + z + step) - g (off + z) =
      dotS slope (off + z) + (dotS aff step - dotS slope off + τ) := by
  obtain ⟨r, hr, hrs⟩ := hmeet
  have hc₁ := h₁ (r + step) hrs
  have hc₂ := h₂ r hr
  have hpar := hbase r hr hrs
  have hcpos : off + (r + step) = off + step + r := by abel
  rw [hcpos] at hc₁
  intro z hz
  have hpos : off + z + step = off + step + z := by abel
  rw [hpos, h₂ z hz, h₁ z hz]
  simp only [dotS, Prod.fst_add, Prod.snd_add] at hc₁ hc₂ hpar ⊢
  linarith

/-- If a reflected comparison has the same increments on a whole run, the
comparison is an equality at every point of that run. -/
theorem reflected_run_agree (F G : Field) (base B D a e : Site) (c : ℤ) (N : ℕ)
    (hD : D = base + base + N • B)
    (hbalance : dotS (e + a) B - dotS a D - 2 * c = 0)
    (hstep : ∀ j < N,
      F (base + (j + 1) • B) - F (base + j • B) = dotS a (base + j • B) + c)
    (hturn : ∀ j ≤ N,
      2 * (G (D - (base + j • B)) - F (base + j • B)) =
        dotS e D - 2 * dotS e (base + j • B)) :
    ∀ j ≤ N, F (base + j • B) = G (base + j • B) := by
  let p : ℕ → Site := fun j => base + j • B
  have hs (j : ℕ) : p (j + 1) = p j + B := by
    simp [p, add_assoc, add_mul]
  have ht (j : ℕ) (hj : j ≤ N) : D - p j = p (N - j) := by
    have hn : N • B = (N - j) • B + j • B := by
      rw [← add_nsmul, Nat.sub_add_cancel hj]
    rw [hD, hn]
    dsimp [p]
    abel
  have inc (j : ℕ) (hj : j < N) :
      G (p (j + 1)) - F (p (j + 1)) = G (p j) - F (p j) := by
    let m := N - (j + 1)
    have hm : m < N := by dsimp [m]; omega
    have hm' : m + 1 = N - j := by dsimp [m]; omega
    have h₁ := hturn m (by omega)
    have h₂ := hturn (m + 1) (by omega)
    change 2 * (G (D - p m) - F (p m)) = dotS e D - 2 * dotS e (p m) at h₁
    change 2 * (G (D - p (m + 1)) - F (p (m + 1))) =
      dotS e D - 2 * dotS e (p (m + 1)) at h₂
    have hpos₁ : D - p m = p (j + 1) := by rw [ht m (by omega)]; congr 1; dsimp [m]; omega
    have hpos₂ : D - p (m + 1) = p j := by
      rw [ht (m + 1) (by omega)]; congr 1; omega
    rw [hpos₁] at h₁
    rw [hpos₂] at h₂
    have hf₁ := hstep j hj
    have hf₂ := hstep m hm
    change F (p (j + 1)) - F (p j) = dotS a (p j) + c at hf₁
    change F (p (m + 1)) - F (p m) = dotS a (p m) + c at hf₂
    have hsum : p m + p j = D - B := by
      have hpos := ht (j + 1) (by omega)
      change D - p (j + 1) = p m at hpos
      rw [hs] at hpos
      rw [← hpos]
      abel
    have hsum_a := congrArg (dotS a) hsum
    have hstep_e := congrArg (dotS e) (hs m)
    simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hbalance hsum_a hstep_e h₁ h₂ hf₁ hf₂
    linarith
  have fixed : ∀ j ≤ N, G (p j) - F (p j) = G (p 0) - F (p 0) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      exact (inc j (by omega)).trans (ih (by omega))
  have h₀ := hturn 0 (by omega)
  have hN := hturn N le_rfl
  change 2 * (G (D - p 0) - F (p 0)) = dotS e D - 2 * dotS e (p 0) at h₀
  change 2 * (G (D - p N) - F (p N)) = dotS e D - 2 * dotS e (p N) at hN
  rw [ht 0 (by omega), Nat.sub_zero] at h₀
  rw [ht N le_rfl, Nat.sub_self] at hN
  have hcentre : p 0 + p N = D := by
    rw [hD]
    simp [p, add_assoc]
  have hcentre_e := congrArg (dotS e) hcentre
  have hfix := fixed N le_rfl
  simp only [dotS, Prod.fst_add, Prod.snd_add] at h₀ hN hcentre_e
  have hz : G (p 0) - F (p 0) = 0 := by linarith
  intro j hj
  change F (p j) = G (p j)
  have heq := fixed j hj
  omega


/-- A first-vector comparison also holds for the reflected pair if the
common reflection factor annihilates the vector. -/
theorem reflected_period_agreement (F G F' G' : Field) (D e v x : Site)
    (hv : dotS e v = 0)
    (hF : 2 * (F' (D - x) - F x) = dotS e D - 2 * dotS e x)
    (hG : 2 * (G' (D - (x + v)) - G (x + v)) =
      dotS e D - 2 * dotS e (x + v))
    (h : F x = G (x + v)) : G' (D - (x + v)) = F' ((D - (x + v)) + v) := by
  have he : (D - (x + v)) + v = D - x := by abel
  rw [he]
  simp only [dotS, Prod.fst_add, Prod.snd_add] at hv hF hG
  linarith

end FLatticePaper.Tiles
