import FLatticePaper.Tiles.AltShiftFamily
import FLatticePaper.Tiles.AltRotStep
import FLatticePaper.Tiles.CommonExtension
import FLatticePaper.Construction.StaircaseCoverage

/-! # Rotation of alternate coverage -/

namespace FLatticePaper.Tiles.AltItem2Rotation

open FLatticePaper.Farey FLatticePaper.Construction
open Standard (shift rot swapW)
open StandardClause (fracOdd fracEven)
open SurgicalAltTiles (AltItem2 AltItem2Covers altOddTile altEvenTile)
open PaperAltBase (paperAltBaseTiles)

private theorem item2_iff_deck (f : Fraction) (T : Finset Site) :
    AltItem2Covers T f.num f.den ↔ f.modifiedDeck.Covers T := by
  constructor
  · intro h x
    obtain ⟨y, hy, v, hv, rfl⟩ := h x
    rw [paperLattice_eq_combine] at hv
    refine ⟨y, hy, ?_⟩
    rw [show y + v - y = v by abel]
    change ∃ i j : ℤ, v = f.modifiedDeck.combine i j
    exact hv
  · intro h x
    obtain ⟨y, hy, hxy⟩ := h x
    refine ⟨y, hy, x - y, ?_, by abel⟩
    rw [paperLattice_eq_combine]
    exact hxy

/-- Rotating the actual even alternate gives coverage for the actual odd alternate at the swapped word. -/
theorem odd_at_swap_of_even (w : Word)
    (h : AltItem2Covers (altEvenTile paperAltBaseTiles w) (fracEven w).num (fracEven w).den) :
    AltItem2Covers (altOddTile paperAltBaseTiles (swapW w))
      (fracOdd (swapW w)).num (fracOdd (swapW w)).den := by
  let f := fracEven w
  have he : f.Even := (parentsAt_valid w).current_even_parity
  have hr : f.Reduced := (parentsAt_valid w).current_reduced .even
  have ho : f.rotate.Odd := Fraction.rotate_odd_of_even he hr
  have hp : (f.num + f.den) % 2 = 0 := he
  have hq : (f.rotate.num + f.rotate.den) % 2 ≠ 0 := by
    have h : (f.rotate.num + f.rotate.den) % 2 = 1 := ho
    omega
  have hfrac : fracOdd (swapW w) = f.rotate :=
    (AltShiftFamily.fracOdd_swapW w).trans (Fraction.rotate_of_even he).symm
  have hbefore : f.modifiedDeck.kernel = f.unmodifiedDeck.kernel := by
    simp [Fraction.modifiedDeck, Fraction.unmodifiedDeck, Fraction.periodMultiplicity, hp]
  have hafter : f.rotate.modifiedDeck.kernel = (2 : ℤ) • f.rotate.unmodifiedDeck.kernel := by
    apply Prod.ext <;> simp [Fraction.modifiedDeck, Fraction.unmodifiedDeck,
      Fraction.periodMultiplicity, hq]
  have hgeom := lattice_rotation_even he
  have hk : QuarterTurn.counterclockwise.turn f.modifiedDeck.kernel =
      f.rotate.modifiedDeck.transverse := by
    change mulI f.modifiedDeck.kernel = f.rotate.unmodifiedDeck.transverse
    rw [hbefore]
    exact hgeom.2.symm
  have ht : QuarterTurn.counterclockwise.turn f.modifiedDeck.transverse =
      -f.rotate.modifiedDeck.kernel := by
    change mulI f.unmodifiedDeck.transverse = -f.rotate.modifiedDeck.kernel
    rw [hafter, hgeom.1, neg_neg]
  have htile := (AltRotStep.altRot w).2
  rw [hfrac, item2_iff_deck]
  apply covers_counterclockwise (AltRotStep.tauE w) hk ht
  · intro x hx
    rw [← htile]
    apply Finset.mem_image.mpr
    refine ⟨mulI x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, ?_⟩
    rfl
  · exact (item2_iff_deck f _).mp h

/-- The full alternate covering claim follows from the even covering claim at every word. -/
theorem altItem2_of_even
    (h : ∀ w : Word,
      AltItem2Covers (altEvenTile paperAltBaseTiles w) (fracEven w).num (fracEven w).den) :
    AltItem2 paperAltBaseTiles := by
  intro w
  refine ⟨?_, h w⟩
  have ho := odd_at_swap_of_even (swapW w) (h (swapW w))
  simpa only [AltRotStep.swapW_swapW, fracOdd] using ho

end FLatticePaper.Tiles.AltItem2Rotation
