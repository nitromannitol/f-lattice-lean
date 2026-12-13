import FLatticePaper.Tiles.LTransport

/-! # One more level of an L-correction

At a base prefix the decomposition of an L-correction one level up is the decomposition one level down translated by one vector
`T` (with one change `Δa` of the affine factors), a new piece `S` in front and two new pieces `H₁`, `H₂` at the end. If the pieces
one level down agree, the translated pieces agree with one constant each: each is the glued odometer one level down, moved by `T`
and changed by `Δa` (`LTransport.transport_val_exc`). So the pieces one level up agree once each new piece agrees with its
neighbour (`S` with the first translated piece, `H₁` with the last one, `H₂` with `H₁`) and the new pieces meet the others only
there (`step_agree`). Nothing here depends on the parity of the correction. -/

namespace FLatticePaper.Tiles.LStepK

open FLatticePaper.Tiles FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.JointGlue (pieceVal PiecesAgree PiecesCovered gluedOdo)
open FLatticePaper.Tiles.LTransport (mvx)

/-- The entries of the list one level up. -/
theorem idx (S H1 H2 : Piece) (L : List Piece) (T da : Site) (i : ℕ) (p : Piece)
    (h : (S :: (L.map (mvx T da) ++ [H1, H2]))[i]? = some p) :
    (i = 0 ∧ S = p) ∨ (∃ j q, i = j + 1 ∧ j < L.length ∧ L[j]? = some q ∧ p = mvx T da q) ∨
      (i = L.length + 1 ∧ H1 = p) ∨ (i = L.length + 2 ∧ H2 = p) := by
  rcases i with _ | i
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    exact Or.inl ⟨rfl, h⟩
  · rw [List.getElem?_cons_succ] at h
    by_cases hi : i < L.length
    · rw [List.getElem?_append_left (by simpa using hi), List.getElem?_map] at h
      cases hq : L[i]? with
      | none => rw [hq] at h; simp at h
      | some q =>
        rw [hq] at h
        simp only [Option.map_some, Option.some.injEq] at h
        exact Or.inr (Or.inl ⟨i, q, rfl, hi, hq, h.symm⟩)
    · rw [List.getElem?_append_right (by simpa using hi)] at h
      simp only [List.length_map] at h
      rcases (show i - L.length = 0 ∨ i - L.length = 1 ∨ 2 ≤ i - L.length by omega) with h0 | h1 | h2
      · rw [h0] at h
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        exact Or.inr (Or.inr (Or.inl ⟨by omega, h⟩))
      · rw [h1] at h
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
        exact Or.inr (Or.inr (Or.inr ⟨by omega, h⟩))
      · rw [List.getElem?_eq_none (by simp; omega)] at h
        exact absurd h (by simp)

theorem lt_of_get (L : List Piece) (j : ℕ) (q : Piece) (hq : L[j]? = some q) : j < L.length := by
  by_contra hc
  rw [List.getElem?_eq_none (by omega)] at hq
  exact absurd hq (by simp)

/-- **One more level.** `L` is the decomposition one level down, with constants `κ`; one level up it is
`S :: (L.map (mvx T da) ++ [H₁, H₂])`. Given: `S` agrees with the translate of the first piece `p₀` of `L`, `H₁` with the translate
of the last piece `p_l`, `H₂` with `H₁` (each up to a constant), and the separations: `S` meets no piece of index `≥ 2` (outside
its exceptional points); where `H₁` meets a translated piece (outside its exceptional points) it lies in the translate of `p_l`,
outside its exceptional points; `H₂` meets no piece of index `≤ |L|`. -/
theorem step_agree (L : List Piece) (κ : ℕ → ℤ) (hag : PiecesAgree L κ) (hcov : PiecesCovered L) (T da : Site)
    (S H1 H2 p0 pl : Piece) (hp0 : L[0]? = some p0) (hpl : L[L.length - 1]? = some pl) (cS : ℤ)
    (hS : ∀ y ∈ S.placed, y ∈ (mvx T da p0).placed → y ∉ (mvx T da p0).exc →
      pieceVal S y = pieceVal (mvx T da p0) y + cS) (c1 : ℤ)
    (h1 : ∀ y ∈ H1.placed, y ∈ (mvx T da pl).placed → y ∉ (mvx T da pl).exc →
      pieceVal H1 y = pieceVal (mvx T da pl) y + c1) (c2 : ℤ)
    (h2 : ∀ y ∈ H2.placed, y ∈ H1.placed → pieceVal H2 y = pieceVal H1 y + c2)
    (sep1 : ∀ (i : ℕ) (p q : Piece) (x : Site), 2 ≤ i → (S :: (L.map (mvx T da) ++ [H1, H2]))[0]? = some p →
      (S :: (L.map (mvx T da) ++ [H1, H2]))[i]? = some q → x ∈ p.placed → x ∈ q.placed → x ∉ q.exc → False)
    (sep2 : ∀ (i : ℕ) (p q r : Piece) (x : Site), 1 ≤ i → i ≤ L.length →
      (S :: (L.map (mvx T da) ++ [H1, H2]))[L.length + 1]? = some p → (S :: (L.map (mvx T da) ++ [H1, H2]))[i]? = some q →
      (S :: (L.map (mvx T da) ++ [H1, H2]))[L.length]? = some r → x ∈ p.placed → x ∈ q.placed → x ∉ q.exc →
        x ∈ r.placed ∧ x ∉ r.exc)
    (sep3 : ∀ (i : ℕ) (p q : Piece) (x : Site), i ≤ L.length →
      (S :: (L.map (mvx T da) ++ [H1, H2]))[L.length + 2]? = some p → (S :: (L.map (mvx T da) ++ [H1, H2]))[i]? = some q →
        x ∈ p.placed → x ∉ q.placed) :
    ∃ κ' : ℕ → ℤ, PiecesAgree (S :: (L.map (mvx T da) ++ [H1, H2])) κ' := by
  have hR := JointGlue.respectsPieces_glued L κ hcov hag
  have hn : 1 ≤ L.length := by have := lt_of_get L 0 p0 hp0; omega
  -- the entries one level up
  have gm : ∀ (j : ℕ) (q : Piece), L[j]? = some q → (S :: (L.map (mvx T da) ++ [H1, H2]))[j + 1]? = some (mvx T da q) := by
    intro j q hq
    rw [List.getElem?_cons_succ, List.getElem?_append_left (by simpa using lt_of_get L j q hq), List.getElem?_map, hq,
      Option.map_some]
  have g0 : (S :: (L.map (mvx T da) ++ [H1, H2]))[0]? = some S := List.getElem?_cons_zero
  have gN : (S :: (L.map (mvx T da) ++ [H1, H2]))[L.length]? = some (mvx T da pl) := by
    have := gm _ _ hpl
    rwa [show L.length - 1 + 1 = L.length by omega] at this
  have g1 : (S :: (L.map (mvx T da) ++ [H1, H2]))[L.length + 1]? = some H1 := by
    rw [List.getElem?_cons_succ, List.getElem?_append_right (by simp), List.length_map, Nat.sub_self,
      List.getElem?_cons_zero]
  have g2 : (S :: (L.map (mvx T da) ++ [H1, H2]))[L.length + 2]? = some H2 := by
    rw [show L.length + 2 = L.length + 1 + 1 from rfl, List.getElem?_cons_succ, List.getElem?_append_right (by simp),
      List.length_map, show L.length + 1 - L.length = 1 by omega, List.getElem?_cons_succ, List.getElem?_cons_zero]
  -- the separations, for the translated pieces
  have sS : ∀ (j : ℕ) (q : Piece), L[j]? = some q → ∀ y ∈ S.placed, y ∈ (mvx T da q).placed → y ∉ (mvx T da q).exc →
      y ∈ (mvx T da p0).placed ∧ y ∉ (mvx T da p0).exc := by
    intro j q hq y hy hyq hye
    rcases j with _ | j
    · rw [hp0, Option.some.injEq] at hq
      subst hq
      exact ⟨hyq, hye⟩
    · exact (sep1 (j + 1 + 1) S (mvx T da q) y (by omega) g0 (gm _ _ hq) hy hyq hye).elim
  have s1 : ∀ (j : ℕ) (q : Piece), L[j]? = some q → ∀ y ∈ H1.placed, y ∈ (mvx T da q).placed → y ∉ (mvx T da q).exc →
      y ∈ (mvx T da pl).placed ∧ y ∉ (mvx T da pl).exc := fun j q hq y hy hyq hye =>
    sep2 (j + 1) H1 (mvx T da q) (mvx T da pl) y (by omega) (by have := lt_of_get L j q hq; omega) g1 (gm _ _ hq) gN hy hyq
      hye
  have s2 : ∀ (j : ℕ) (q : Piece), L[j]? = some q → ∀ y ∈ H2.placed, y ∉ (mvx T da q).placed := fun j q hq y hy =>
    sep3 (j + 1) H2 (mvx T da q) y (by have := lt_of_get L j q hq; omega) g2 (gm _ _ hq) hy
  have sSH1 : ∀ y ∈ S.placed, y ∈ H1.placed → y ∉ H1.exc → False := fun y hy hy1 he =>
    sep1 (L.length + 1) S H1 y (by omega) g0 g1 hy hy1 he
  have sSH2 : ∀ y ∈ S.placed, y ∉ H2.placed := fun y hy hy2 => sep3 0 H2 S y (by omega) g2 g0 hy2 hy
  -- one constant for each translated piece
  have hc : ∀ i : ℕ, ∃ c : ℤ, ∀ q, L[i]? = some q → ∀ y, y ∈ (mvx T da q).placed → y ∉ (mvx T da q).exc →
      pieceVal (mvx T da q) y + c = (gluedOdo L κ).val (y - T) + dotS da y := by
    intro i
    cases hq : L[i]? with
    | none => exact ⟨0, fun q h => by simp at h⟩
    | some q =>
      obtain ⟨c, hc⟩ := LTransport.transport_val_exc _ L hR q (List.mem_of_getElem? hq) T da
      exact ⟨c, fun q' h => by rw [Option.some.injEq] at h; subst h; exact hc⟩
  choose cc hcc using hc
  obtain ⟨κ', k0, kold, kn1, kn2⟩ : ∃ κ' : ℕ → ℤ, κ' 0 = cc 0 - cS ∧ (∀ j, j < L.length → κ' (j + 1) = cc j) ∧
      κ' (L.length + 1) = cc (L.length - 1) - c1 ∧ κ' (L.length + 2) = cc (L.length - 1) - c1 - c2 := by
    refine ⟨fun i => if i = 0 then cc 0 - cS else if i ≤ L.length then cc (i - 1) else if i = L.length + 1 then
      cc (L.length - 1) - c1 else cc (L.length - 1) - c1 - c2, by simp, fun j hj => ?_, ?_, ?_⟩
    · simp [show j + 1 ≤ L.length by omega]
    · simp [show ¬ L.length + 1 ≤ L.length by omega]
    · simp [show ¬ L.length + 2 ≤ L.length by omega]
  -- the values on the pieces, against the moved glue
  have vS : ∀ y, y ∈ S.placed → y ∈ (mvx T da p0).placed → y ∉ (mvx T da p0).exc →
      pieceVal S y + κ' 0 = (gluedOdo L κ).val (y - T) + dotS da y := by
    intro y hy hy1 hy2
    rw [k0, hS y hy hy1 hy2]
    have := hcc 0 p0 hp0 y hy1 hy2
    linarith
  have vO : ∀ (j : ℕ) (q : Piece), j < L.length → L[j]? = some q → ∀ y, y ∈ (mvx T da q).placed → y ∉ (mvx T da q).exc →
      pieceVal (mvx T da q) y + κ' (j + 1) = (gluedOdo L κ).val (y - T) + dotS da y := by
    intro j q hj hq y hy1 hy2
    rw [kold j hj]
    exact hcc j q hq y hy1 hy2
  have vH : ∀ y, y ∈ H1.placed → y ∈ (mvx T da pl).placed → y ∉ (mvx T da pl).exc →
      pieceVal H1 y + κ' (L.length + 1) = (gluedOdo L κ).val (y - T) + dotS da y := by
    intro y hy hy1 hy2
    rw [kn1, h1 y hy hy1 hy2]
    have := hcc _ pl hpl y hy1 hy2
    linarith
  refine ⟨κ', fun i j p q hi hj x hxp hxq hxpe hxqe => ?_⟩
  rcases idx S H1 H2 L T da i p hi with ⟨rfl, rfl⟩ | ⟨i', p', rfl, hi', hp', rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases idx S H1 H2 L T da j q hj with ⟨rfl, rfl⟩ | ⟨j', q', rfl, hj', hq', rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  -- `S` against the others
  · rfl
  · obtain ⟨m1, m2⟩ := sS j' q' hq' x hxp hxq hxqe
    rw [vS x hxp m1 m2, vO j' q' hj' hq' x hxq hxqe]
  · exact (sSH1 x hxp hxq hxqe).elim
  · exact absurd hxq (sSH2 x hxp)
  -- a translated piece against the others
  · obtain ⟨m1, m2⟩ := sS i' p' hp' x hxq hxp hxpe
    rw [vS x hxq m1 m2, vO i' p' hi' hp' x hxp hxpe]
  · rw [vO i' p' hi' hp' x hxp hxpe, vO j' q' hj' hq' x hxq hxqe]
  · obtain ⟨m1, m2⟩ := s1 i' p' hp' x hxq hxp hxpe
    rw [vO i' p' hi' hp' x hxp hxpe, vH x hxq m1 m2]
  · exact absurd hxp (s2 i' p' hp' x hxq)
  -- `H₁` against the others
  · exact (sSH1 x hxq hxp hxpe).elim
  · obtain ⟨m1, m2⟩ := s1 j' q' hq' x hxp hxq hxqe
    rw [vH x hxp m1 m2, vO j' q' hj' hq' x hxq hxqe]
  · rfl
  · rw [kn1, kn2, h2 x hxq hxp]
    ring
  -- `H₂` against the others
  · exact absurd hxp (sSH2 x hxq)
  · exact absurd hxq (s2 j' q' hq' x hxp)
  · rw [kn1, kn2, h2 x hxp hxq]
    ring
  · rfl

end FLatticePaper.Tiles.LStepK
