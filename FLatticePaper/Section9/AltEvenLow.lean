import FLatticePaper.Section9.AltEvenStrip
import FLatticePaper.Tiles.CommonExtensionFamily
import FLatticePaper.Tiles.OverlapSides
import FLatticePaper.Tiles.RegisterLink
import FLatticePaper.Tiles.SiteHullEven

/-! # The lower point of an overlap of the even alternate tile

If the even alternate tile of a non-base word meets its translate by `v₂ + k v₁`, the lower point `u` of the overlap has
`s u ≤ σ - (D + N) - 2`. This puts `u` and `u + v₂` in the standard even tile, and `u` on the bottom walk of the even child. -/

namespace FLatticePaper.Section9.AltEvenStrip

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily LCorrecProps CorrectedCellsBands StandardClause
open FLatticePaper.Tiles.CommonExtFamily (vP)
open FLatticePaper.Tiles.SiteStrings (hWordOf)

/-- The coordinates of the parent vectors of a non-base word, with the facts on the parent fractions. -/
private theorem lowAtoms (w : Word) (hw : ¬ Standard.IsBase w) :
    ∃ np dp nq dq : ℤ, 0 < np ∧ np < dp ∧ 0 < nq ∧ nq < dq ∧ (np + dp) % 2 = 1 ∧ (nq + dq) % 2 = 0 ∧
      vP1 w = (2 * dp, 2 * np) ∧ vQ1 w = (dq, nq) ∧ vP2 w = (np - dp, np + dp) ∧
      vQ2 w = (nq - dq, nq + dq) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := AltPieces.parents_facts hw
  exact ⟨(parentsAt w).odd.num, (parentsAt w).odd.den, (parentsAt w).even.num, (parentsAt w).even.den,
    h1, h2, h3, h4, h5, h6, rfl, rfl, rfl, rfl⟩

private theorem low_upper (a b : Site) (o : Bool) :
    (allowances a b o).2.1 = cross a b - (a.1 + a.2) + cross a (probe a o) := by
  simp only [allowances, cross, Prod.fst_add, Prod.snd_add]
  ring

private theorem low_lower (a b : Site) (o : Bool) :
    (allowances a b o).1 = -cross a (probe a o) := rfl

/-- The lattice vectors have even coordinate sum. -/
private theorem low_parity (w : Word) (k : ℤ) :
    ((vP (texV1Even (fracEven w)) (texV2 (fracEven w)) (k, 1)).1 +
      (vP (texV1Even (fracEven w)) (texV2 (fracEven w)) (k, 1)).2) % 2 = 0 := by
  have h : ((fracEven w).num + (fracEven w).den) % 2 = 0 := SiteHullEven.curE_num_add_den_even w
  obtain ⟨c, hc⟩ : ∃ c, (fracEven w).num + (fracEven w).den = 2 * c := ⟨((fracEven w).num + (fracEven w).den) / 2, by omega⟩
  simp only [vP, texV1Even, texV2]
  apply Int.emod_eq_zero_of_dvd
  exact ⟨k * c + (fracEven w).num, by linear_combination k * hc⟩

/-- The lower point of an overlap along `v2 + k v1` and its translate by `v2` lie in the standard even tile. -/
theorem altEven_low_mem_std (w : Word) (hw : ¬ Standard.IsBase w) :
    ∀ u ∈ (↑(SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w) : Set (ℤ × ℤ)), ∀ k : ℤ,
      u + vP (texV1Even (fracEven w)) (texV2 (fracEven w)) (k, 1) ∈
        (↑(SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w) : Set (ℤ × ℤ)) →
      u ∈ Standard.evenTile w ∧ u + texV2 (fracEven w) ∈ Standard.evenTile w := by
  intro u hu k hk
  rw [Finset.mem_coe] at hu hk
  have hou : oddSite (u + vP (texV1Even (fracEven w)) (texV2 (fracEven w)) (k, 1)) = oddSite u :=
    oddSite_add_even _ _ (low_parity w k)
  have ha : vP1 w + vQ1 w = texV1Even (fracEven w) := (texV1Even_fracEven w).symm
  -- the range of `s` at the translate
  obtain ⟨-, hs2⟩ := altEven_s_range w hw _ hk
  rw [ha, hou] at hs2
  have hb := probe_bounds w hw (oddSite u)
  rw [ha] at hb
  have hcs : cross (texV1Even (fracEven w)) (u + vP (texV1Even (fracEven w)) (texV2 (fracEven w)) (k, 1)) =
      cross (texV1Even (fracEven w)) u + cross (texV1Even (fracEven w)) (texV2 (fracEven w)) := by
    simp only [vP, cross, Prod.fst_add, Prod.snd_add]
    ring
  rw [hcs] at hs2
  have hsu : cross (texV1Even (fracEven w)) u ≤
      cross (texV1Even (fracEven w)) (probe (texV1Even (fracEven w)) (oddSite u)) -
        ((texV1Even (fracEven w)).1 + (texV1Even (fracEven w)).2) - 2 := by linarith
  have hDN : 10 ≤ (texV1Even (fracEven w)).1 + (texV1Even (fracEven w)).2 := by
    obtain ⟨np, dp, nq, dq, h1, h2, h3, h4, hp, hq, e1, e2, -, -⟩ := lowAtoms w hw
    rw [texV1Even_fracEven, e1, e2]
    simp only [Prod.mk_add_mk]
    omega
  -- the point lies in the standard even tile
  have hstd : u ∈ Standard.evenTile w := by
    rcases AltItem4.even_far_points hw u hu with h | h
    · exact h
    · exfalso
      have h' : (texV1Even (fracEven w)).1 + (texV1Even (fracEven w)).2 - 7 ≤
          cross (texV1Even (fracEven w)) u := h
      linarith [hb.1, hb.2.1]
  refine ⟨hstd, ?_⟩
  -- the translate by `v2` stays in the standard even tile
  have hY : ((texV2 (fracEven w)).1 + (texV2 (fracEven w)).2) % 2 = 0 := by
    simp only [texV2]; omega
  have hT : 0 < cross (texV1Even (fracEven w)) (texV2 (fracEven w)) := by
    obtain ⟨np, dp, nq, dq, h1, h2, h3, h4, hp, hq, e1, e2, e3, e4⟩ := lowAtoms w hw
    rw [texV2_fracEven, texV1Even_fracEven, e1, e2]
    have hN : 0 < 2 * np + nq := by omega
    have hD : 2 * np + nq < 2 * dp + dq := by omega
    rw [e3, e4]
    simp only [cross, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul]
    nlinarith [mul_pos hN (sub_pos.2 hD), mul_pos hN hN, hN, hD]
  have hBu : Band (texV1Even (fracEven w)) (texV2 (fracEven w)) 0 0 u := (even_band w u).1 hstd
  rw [band_iff_row, low_lower, low_upper] at hBu
  obtain ⟨b1, b2, b3, b4⟩ := hBu
  have hc1 : cross (texV1Even (fracEven w)) (u + texV2 (fracEven w)) =
      cross (texV1Even (fracEven w)) u + cross (texV1Even (fracEven w)) (texV2 (fracEven w)) := by
    simp only [cross, Prod.fst_add, Prod.snd_add]
    ring
  have hc2 : cross (u + texV2 (fracEven w)) (texV2 (fracEven w)) = cross u (texV2 (fracEven w)) := by
    simp only [cross, Prod.fst_add, Prod.snd_add]
    ring
  have hT' : Band (texV1Even (fracEven w)) (texV2 (fracEven w)) 0 0 (u + texV2 (fracEven w)) := by
    rw [band_iff_row, oddSite_add_even u _ hY, low_lower, low_upper, hc1, hc2]
    refine ⟨by linarith, by linarith, b3, b4⟩
  exact (even_band w _).2 hT'

/-- The lower point of an overlap along `v2 + k v1` lies on the bottom walk of the even child. -/
theorem altEven_low_mem_walk (w : Word) (hw : ¬ Standard.IsBase w) :
    ∀ u ∈ (↑(SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w) : Set (ℤ × ℤ)), ∀ k : ℤ,
      u + vP (texV1Even (fracEven w)) (texV2 (fracEven w)) (k, 1) ∈
        (↑(SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w) : Set (ℤ × ℤ)) →
      u ∈ F2Word.walk 0 (gH (hWordOf w true)) := by
  intro u hu k hk
  obtain ⟨h1, h2⟩ := altEven_low_mem_std w hw u hu k hk
  have hb := OverlapSides.even_bottom_of_overlap w u h1 (by rwa [sub_neg_eq_add])
  have e : StandardBoundary.evenBottom w = gH (hWordOf w true) := RegisterLink.evenBottom_eq_gH w
  rw [e] at hb
  exact hb

end FLatticePaper.Section9.AltEvenStrip
