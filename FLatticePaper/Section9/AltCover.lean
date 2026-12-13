import FLatticePaper.Tiles.AltItem2All
import FLatticePaper.Tiles.CommonExtensionFamily
import FLatticePaper.Tiles.CommonExtension
import FLatticePaper.Tiles.DeckCoverage

/-! # The alternate tiles cover the plane by the translates of the modified deck

Item (2) of the alternate tile properties says that every point of the plane is a point of the alternate tile of a word
plus a vector of the lattice of its fraction. Written with the lattice vectors `p₁ v₁ + p₂ v₂` of the modified deck
(`texV1Even`, `texV1Odd`, `texV2`), this is the covering hypothesis of the cocycle gluing: every site lies in some
translate of the alternate tile. -/

namespace FLatticePaper.Section9

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles FLatticePaper.Tiles.StandardClause
  FLatticePaper.Tiles.CommonExtFamily

/-- Every site lies in a translate of the even alternate tile by a lattice vector `p₁ v₁ + p₂ v₂`. -/
theorem altEven_dom_cover (w : Word) : ∀ x : ℤ × ℤ, ∃ p,
    x ∈ Tiles.CommonExtFamily.dom (↑(Tiles.SurgicalAltTiles.altEvenTile Tiles.PaperAltBase.paperAltBaseTiles w) : Set (ℤ × ℤ))
      (Construction.texV1Even (Tiles.StandardClause.fracEven w)) (Construction.texV2 (Tiles.StandardClause.fracEven w)) p := by
  intro x
  obtain ⟨y, hy, v, hv, hxy⟩ := (Tiles.AltItem2All.altItem2 w).2 x
  have hv' : v ∈ {v | ∃ i j : ℤ, v = (fracEven w).modifiedDeck.combine i j} := by
    rw [← paperLattice_eq_combine (fracEven w)]
    exact hv
  obtain ⟨k, k', hk⟩ := hv'
  have hkern : (fracEven w).modifiedDeck.kernel = texV1Even (fracEven w) :=
    FLatticePaper.Tiles.DeckCoverage.modifiedDeck_kernel_of_even (parentsAt_valid w).current_even_parity
  have hvP : vP (texV1Even (fracEven w)) (texV2 (fracEven w)) (k, k') =
      PeriodDeck.combine (fracEven w).modifiedDeck k k' := by
    simp only [PeriodDeck.combine, vP, hkern]
    rfl
  refine ⟨(k, k'), ?_⟩
  show x - vP (texV1Even (fracEven w)) (texV2 (fracEven w)) (k, k') ∈
    (↑(Tiles.SurgicalAltTiles.altEvenTile Tiles.PaperAltBase.paperAltBaseTiles w) : Set (ℤ × ℤ))
  have e : x - PeriodDeck.combine (fracEven w).modifiedDeck k k' = y := by
    rw [← hk, hxy]
    abel
  rw [hvP, e, Finset.mem_coe]
  exact hy

/-- Every site lies in a translate of the odd alternate tile by a lattice vector `p₁ v₁ + p₂ v₂`. -/
theorem altOdd_dom_cover (w : Word) : ∀ x : ℤ × ℤ, ∃ p,
    x ∈ Tiles.CommonExtFamily.dom (↑(Tiles.SurgicalAltTiles.altOddTile Tiles.PaperAltBase.paperAltBaseTiles w) : Set (ℤ × ℤ))
      (Construction.texV1Odd (Tiles.StandardClause.fracOdd w)) (Construction.texV2 (Tiles.StandardClause.fracOdd w)) p := by
  intro x
  obtain ⟨y, hy, v, hv, hxy⟩ := (Tiles.AltItem2All.altItem2 w).1 x
  have hv' : v ∈ {v | ∃ i j : ℤ, v = (fracOdd w).modifiedDeck.combine i j} := by
    rw [← paperLattice_eq_combine (fracOdd w)]
    exact hv
  obtain ⟨k, k', hk⟩ := hv'
  have hkern : (fracOdd w).modifiedDeck.kernel = texV1Odd (fracOdd w) :=
    FLatticePaper.Tiles.DeckCoverage.modifiedDeck_kernel_of_odd (parentsAt_valid w).current_odd_parity
  have hvP : vP (texV1Odd (fracOdd w)) (texV2 (fracOdd w)) (k, k') =
      PeriodDeck.combine (fracOdd w).modifiedDeck k k' := by
    simp only [PeriodDeck.combine, vP, hkern]
    rfl
  refine ⟨(k, k'), ?_⟩
  show x - vP (texV1Odd (fracOdd w)) (texV2 (fracOdd w)) (k, k') ∈
    (↑(Tiles.SurgicalAltTiles.altOddTile Tiles.PaperAltBase.paperAltBaseTiles w) : Set (ℤ × ℤ))
  have e : x - PeriodDeck.combine (fracOdd w).modifiedDeck k k' = y := by
    rw [← hk, hxy]
    abel
  rw [hvP, e, Finset.mem_coe]
  exact hy

end FLatticePaper.Section9
