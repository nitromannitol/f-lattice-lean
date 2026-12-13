import FLatticePaper.Tiles.TwoBandCover
import FLatticePaper.Tiles.AltItem2Base
import FLatticePaper.Tiles.AltItem2Rotation
import FLatticePaper.Tiles.CorrectedAlternateFirstExits
import FLatticePaper.Tiles.MixedOrientedCoverage
import FLatticePaper.Tiles.DeckCoverage
import FLatticePaper.Tiles.SiteScope

/-! # Covering the actual alternate tiles by their modified lattices -/

namespace FLatticePaper.Tiles.AltItem2All

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SurgicalAltTiles PaperAltBase JointFamily
open LCorrecProps CorrectedCellsBands CorrectedAlternatePolygons

/-- The even alternate at a nonbase word meets every modified-lattice class. -/
theorem even_nonbase (w : Word) (hw : ¬ IsBase w) :
    AltItem2Covers (altEvenTile paperAltBaseTiles w)
      (fracEven w).num (fracEven w).den := by
  let P := parentsAt w
  let f := fracEven w
  let a := vP1 w + vQ1 w
  let b := vP2 w + vQ2 w
  let h := b + vP2 w
  let δ := -P.odd.det P.even
  let g := vP2 w + (-δ) • vQ1 w
  obtain ⟨pn, pnd, qn, qnd⟩ := SiteScope.proper_of_not_base w hw
  have qpar : ((parentsAt w).even.num + (parentsAt w).even.den) % 2 = 0 :=
    (parentsAt_valid w).even_parity
  have fpar : (f.num + f.den) % 2 = 0 := (parentsAt_valid w).current_even_parity
  have fred : f.Reduced := (parentsAt_valid w).current_reduced .even
  have fnum : 3 ≤ f.num := by
    dsimp [f, fracEven, Parents.current, Parents.combine]
    omega
  have det : δ = 1 ∨ δ = -1 := by
    rcases (parentsAt_valid w).unit_det with hd | hd <;> simp [δ, P, hd]
  have δsq : δ * δ = 1 := by rcases det with hd | hd <;> rw [hd] <;> norm_num
  have ak : a = f.modifiedDeck.kernel := by
    rw [DeckCoverage.modifiedDeck_kernel_of_even fpar]
    ext <;> simp [a, f, fracEven, vP1, vQ1, texV1Odd, texV1Even,
      Parents.current, Parents.combine]
  have ht : h = f.modifiedDeck.transverse := by
    rw [DeckCoverage.modifiedDeck_transverse]
    ext <;> simp [h, b, f, fracEven, vP2, vQ2, texV2,
      Parents.current, Parents.combine] <;> ring
  have apos : 1 ≤ a.1 ∧ 1 ≤ a.2 := by
    simp [a, vP1, vQ1, texV1Odd, texV1Even]
    omega
  have aorder : a.2 < a.1 := by
    simp [a, vP1, vQ1, texV1Odd, texV1Even]
    omega
  have apar : (a.1 + a.2) % 2 = 0 := by
    rw [ak, DeckCoverage.modifiedDeck_kernel_of_even fpar]
    simpa [texV1Even, add_comm] using fpar
  have hpar : (h.1 + h.2) % 2 = 0 := by
    rw [ht, DeckCoverage.modifiedDeck_transverse]
    change ((f.num - f.den) + (f.num + f.den)) % 2 = 0
    omega
  have gpar : (g.1 + g.2) % 2 = 0 := by
    rcases det with hd | hd <;>
      simp [g, hd, vP2, vQ1, texV2, texV1Even] <;> omega
  have ane : a.1 ≠ 3 * a.2 := by
    rw [ak, DeckCoverage.modifiedDeck_kernel_of_even fpar]
    change f.den ≠ 3 * f.num
    intro heq
    obtain ⟨x, y, hxy⟩ := fred
    have he : f.num * (x + 3 * y) = 1 := by rw [heq] at hxy; nlinarith [hxy]
    by_cases hc : 1 ≤ x + 3 * y
    · have hm := mul_nonneg (show 0 ≤ f.num - 3 by omega)
          (show 0 ≤ x + 3 * y - 1 by omega)
      nlinarith
    · have hm := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ f.num by omega)
          (show x + 3 * y ≤ 0 by omega)
      omega
  have pb : (vP2 w).1 ≤ -1 ∧ 2 ≤ (vP2 w).2 := by
    simp [vP2, texV2]; omega
  have qb : (vQ2 w).1 ≤ -1 ∧ 2 ≤ (vQ2 w).2 := by
    simp [vQ2, texV2]; omega
  have bbound : -b.1 ≤ b.2 := by
    simp [b, vP2, vQ2, texV2]
    omega
  have pcross : 2 ≤ cross a (vP2 w) := by
    have h1 := mul_nonneg (show 0 ≤ a.1 by omega)
      (show 0 ≤ (vP2 w).2 - 2 by omega)
    have h2 := mul_nonneg (show 0 ≤ a.2 by omega)
      (show 0 ≤ -(vP2 w).1 - 1 by omega)
    dsimp [cross]
    nlinarith [apos.1, apos.2]
  have qcross : 0 ≤ cross a (vQ2 w) := by
    have h1 := mul_nonneg (show 0 ≤ a.1 by omega)
      (show 0 ≤ (vQ2 w).2 by omega)
    have h2 := mul_nonneg (show 0 ≤ a.2 by omega)
      (show 0 ≤ -(vQ2 w).1 by omega)
    dsimp [cross]
    nlinarith
  have bcross : cross a b = cross a (vP2 w) + cross a (vQ2 w) := by
    simp [b, cross, Prod.fst_add, Prod.snd_add]
    ring
  have hcross : cross a h = cross a b + cross a (vP2 w) := by
    simp [h, cross, Prod.fst_add, Prod.snd_add]
    ring
  have dcross : cross a (vQ1 w) = 2 * δ := by
    simp [a, δ, P, cross, vP1, vQ1, texV1Odd, texV1Even, Fraction.det]
    ring
  have gcross : cross a g = cross a (vP2 w) - δ * cross a (vQ1 w) := by
    simp [g, cross, Prod.fst_add, Prod.snd_add]
    ring
  have bgap : cross a g = cross a h - cross a b - 2 := by
    rw [gcross, dcross, hcross]
    nlinarith [δsq]
  have hm : 0 < cross a b := by rw [bcross]; omega
  have hj0 : 2 ≤ cross a h - cross a b := by rw [hcross]; omega
  have hj1 : cross a h - cross a b ≤ cross a b := by rw [hcross, bcross]; omega
  have polygon := CorrectedAlternateRecursion.all_words
    CorrectedAlternateFirstExits.first MixedOrientedCoverage.mixed w hw true
  intro z
  obtain ⟨k, l, hz | hz⟩ :=
    TwoBandCover.reps a b h g apar hpar gpar aorder ane bbound hm hj0 hj1 bgap z
  all_goals
    have hmemb : z - (k • a + l • h) ∈ altEvenTile paperAltBaseTiles w := by
      change z - (k • a + l • h) ∈ altEvenT w
      apply (polygon _).mpr
      first | exact Or.inl hz | exact Or.inr hz
    refine ⟨z - (k • a + l • h), hmemb, k • a + l • h, ?_, by abel⟩
    rw [show paperLattice (fracEven w).num (fracEven w).den =
      {v | ∃ i j : ℤ, v = f.modifiedDeck.combine i j} from paperLattice_eq_combine f]
    refine ⟨k, l, ?_⟩
    rw [PeriodDeck.combine, ← ak, ← ht]
    ext <;> simp

/-- Both actual alternate children satisfy the lattice covering clause at every word. -/
theorem altItem2 : AltItem2 paperAltBaseTiles := by
  apply AltItem2Rotation.altItem2_of_even
  intro w
  by_cases hw : IsBase w
  · exact (AltItem2Base.altItem2_base w hw).2
  · exact even_nonbase w hw

end FLatticePaper.Tiles.AltItem2All
