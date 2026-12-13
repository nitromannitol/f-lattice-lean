import FLatticePaper.Plane.SurgicalStandardOdometerV
import FLatticePaper.Tiles.PseudoSquareGeneral
import FLatticePaper.Tiles.VerticalH2
import FLatticePaper.Tiles.JointFamilyPaper
import FLatticePaper.Tiles.LOppAltZeroPaper

/-! # Plane extensions of the printed standard tile odometers

A partial odometer on the standard tile of a child of a word, respecting the anchored boundary words of that child,
extends to a field on the plane with `eq:periodicity` and quadratic growth. The proof is that of the weak family case
(`odd_glue`, `even_glue`, `surgical_global_odometer_standard_odd`), where the family is used only through the domain
clause and the respects clause of the word; here these two hypotheses are taken directly. The vertical covering inputs
and the horizontal ones are the proved theorems `VerticalH2.vertical_H2X_odd` and `OverlapSides.horizontal_H2X_odd`
and their variants. -/

namespace FLatticePaper.Section9

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles FLatticePaper.Tiles.StandardClause
  FLatticePaper.Tiles.StandardBoundary FLatticePaper.Tiles.SiteStrings FLatticePaper.Tiles.CommonExtFamily
  FLatticePaper.Tiles.CommonExtStandard FLatticePaper.Tiles.PointNonNeighbour FLatticePaper.Tiles.Standard
  FLatticePaper.Tiles.CommonExtWitness FLatticePaper.Tiles.CellDerivation

/-- The generator periods of the glued extension of a bare odometer on the odd standard tile. -/
theorem odd_generator_periods_of (w : Word) (O : PartialOdometer) (hdom : O.dom = oddTile w)
    (hresp : SurgicalWeak.RespectsAnchored O.dom (hWordOf w false) (vWordOf w false) O.val) :
    ∃ f : Field, (∃ c : ℤ, ∀ x ∈ (↑(oddTile w) : Set Site), f x = O.val x + c) ∧
      ∃ c1 c2 : ℤ, HasGeneratorPeriods (fracOdd w) f c1 c2 := by
  have hR : SurgicalWeak.RespectsAnchored (oddTile w) (hWordOf w false) (vWordOf w false) O.val := hdom ▸ hresp
  obtain ⟨κv, hv⟩ := vertical_kappa_of w (oddTile w) O.val hR (VerticalH2.vertical_H2X_odd w)
    (VerticalH2.vertical_H2Y_odd w)
  obtain ⟨κh, hh⟩ := horizontal_kappa_of w (oddTile w) O.val hR (OverlapSides.horizontal_H2X_odd w)
    (OverlapSides.horizontal_H2Y_odd w)
  obtain ⟨hd1, hd2, hd3, hd4⟩ := oddTile_diagonal_disjoint w
  obtain ⟨κ, hκ⟩ := PseudoSquareGeneral.step_constants (oddTile w) O.val (texV1Odd (fracOdd w))
    (fracOdd w).num (fracOdd w).den κv κh
    ⟨fun k k' hns z hz => oddTile_nonneighbour w k k' hns z hz,
      fun z hz => ⟨hd1 z hz, hd2 z hz, hd3 z hz, hd4 z hz⟩⟩ hv hh
  obtain ⟨f, hT, ⟨c1, hK⟩, ⟨c2, hV⟩⟩ := glue_core (↑(oddTile w)) O.val (fracOdd w).num (fracOdd w).den
    (texV1Odd (fracOdd w)) (texV2 (fracOdd w)) (0, 0) ((fracOdd w).num, -(fracOdd w).den) κ hκ
    (oddTile_hA1h w) (oddTile_hA1v w) (oddTile_hA2 w) rfl rfl (Or.inr rfl) (odd_cover w)
  have hkern : (fracOdd w).modifiedDeck.kernel = texV1Odd (fracOdd w) :=
    FLatticePaper.Tiles.DeckCoverage.modifiedDeck_kernel_of_odd (parentsAt_valid w).current_odd_parity
  refine ⟨f, hT, c1, c2, ?_⟩
  unfold HasGeneratorPeriods
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [hkern]
    exact hK x
  · have hg : dotZ ((fracOdd w).num, -(fracOdd w).den) x = -(fracOdd w).transverseGrade x := by
      simp only [dotZ, Fraction.transverseGrade]
      ring
    have h2 := hV x
    rw [hg] at h2
    show f (x + texV2 (fracOdd w)) = f x - (fracOdd w).transverseGrade x + c2
    linarith

/-- The generator periods of the glued extension of a bare odometer on the even standard tile. -/
theorem even_generator_periods_of (w : Word) (O : PartialOdometer) (hdom : O.dom = evenTile w)
    (hresp : SurgicalWeak.RespectsAnchored O.dom (hWordOf w true) (vWordOf w true) O.val) :
    ∃ f : Field, (∃ c : ℤ, ∀ x ∈ (↑(evenTile w) : Set Site), f x = O.val x + c) ∧
      ∃ c1 c2 : ℤ, HasGeneratorPeriods (fracEven w) f c1 c2 := by
  have hR : SurgicalWeak.RespectsAnchored (evenTile w) (hWordOf w true) (vWordOf w true) O.val := hdom ▸ hresp
  obtain ⟨κv, hv⟩ := vertical_kappa_even_of w (evenTile w) O.val hR (VerticalH2.vertical_H2X_even w)
    (VerticalH2.vertical_H2Y_even w)
  obtain ⟨κh, hh⟩ := horizontal_kappa_even_of w (evenTile w) O.val hR (OverlapSides.horizontal_H2X_even w)
    (OverlapSides.horizontal_H2Y_even w)
  obtain ⟨hd1, hd2, hd3, hd4⟩ := evenTile_diagonal_disjoint w
  obtain ⟨κ, hκ⟩ := PseudoSquareGeneral.step_constants (evenTile w) O.val (texV1Even (fracEven w))
    (fracEven w).num (fracEven w).den κv κh
    ⟨fun k k' hns z hz => evenTile_nonneighbour w k k' hns z hz,
      fun z hz => ⟨hd1 z hz, hd2 z hz, hd3 z hz, hd4 z hz⟩⟩ hv hh
  obtain ⟨f, hT, ⟨c1, hK⟩, ⟨c2, hV⟩⟩ := glue_core (↑(evenTile w)) O.val (fracEven w).num (fracEven w).den
    (texV1Even (fracEven w)) (texV2 (fracEven w)) (0, 0) ((fracEven w).num, -(fracEven w).den) κ hκ
    (evenTile_hA1h w) (evenTile_hA1v w) (evenTile_hA2 w) rfl rfl (Or.inl rfl) (even_cover w)
  have hkern : (fracEven w).modifiedDeck.kernel = texV1Even (fracEven w) :=
    FLatticePaper.Tiles.DeckCoverage.modifiedDeck_kernel_of_even (parentsAt_valid w).current_even_parity
  refine ⟨f, hT, c1, c2, ?_⟩
  unfold HasGeneratorPeriods
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [hkern]
    exact hK x
  · have hg : dotZ ((fracEven w).num, -(fracEven w).den) x = -(fracEven w).transverseGrade x := by
      simp only [dotZ, Fraction.transverseGrade]
      ring
    have h2 := hV x
    rw [hg] at h2
    show f (x + texV2 (fracEven w)) = f x - (fracEven w).transverseGrade x + c2
    linarith

/-- The plane extension of a standard odometer of the odd child: any partial odometer on `oddTile w` respecting the
anchored boundary words of the odd child. -/
theorem standard_extension_odd (w : Word) (O : PartialOdometer) (hdom : O.dom = Standard.oddTile w)
    (hresp : SurgicalWeak.RespectsAnchored O.dom (hWordOf w false) (vWordOf w false) O.val) :
    ∃ g : Field, (∃ c : ℤ, ∀ x ∈ (↑(Standard.oddTile w) : Set Site), g x = O.val x + c) ∧
      SatisfiesPeriodicity (fracOdd w) g ∧ HasQuadraticGrowth g (fracOdd w).matrix := by
  obtain ⟨g, hT, c1, c2, hgp⟩ := odd_generator_periods_of w O hdom hresp
  obtain ⟨-, -, -, -, -, -, -, -, hint, -⟩ := recursion_unique w
  exact ⟨g, hT, satisfiesPeriodicity_of_generatorPeriods hint hgp, generator_periods_growth hint hgp⟩

/-- The plane extension of a standard odometer of the even child. -/
theorem standard_extension_even (w : Word) (O : PartialOdometer) (hdom : O.dom = Standard.evenTile w)
    (hresp : SurgicalWeak.RespectsAnchored O.dom (hWordOf w true) (vWordOf w true) O.val) :
    ∃ g : Field, (∃ c : ℤ, ∀ x ∈ (↑(Standard.evenTile w) : Set Site), g x = O.val x + c) ∧
      SatisfiesPeriodicity (fracEven w) g ∧ HasQuadraticGrowth g (fracEven w).matrix := by
  obtain ⟨g, hT, c1, c2, hgp⟩ := even_generator_periods_of w O hdom hresp
  obtain ⟨-, -, -, -, -, -, -, -, -, hint⟩ := recursion_unique w
  exact ⟨g, hT, satisfiesPeriodicity_of_generatorPeriods hint hgp, generator_periods_growth hint hgp⟩

/-- The printed standard tile odometers of the paper family extend to the plane. -/
theorem printed_standard_extensions :
    ∃ f : Word → JointFamily.JSlice, JointFamily.IsJointFamily JointFamilyPaper.paperJointData f ∧ ∀ w : Word,
      (∃ g : Field, (∃ c : ℤ, ∀ x ∈ (↑(Standard.oddTile w) : Set Site), g x = (f w).tOdd.val x + c) ∧
        SatisfiesPeriodicity (fracOdd w) g ∧ HasQuadraticGrowth g (fracOdd w).matrix) ∧
      (∃ g : Field, (∃ c : ℤ, ∀ x ∈ (↑(Standard.evenTile w) : Set Site), g x = (f w).tEven.val x + c) ∧
        SatisfiesPeriodicity (fracEven w) g ∧ HasQuadraticGrowth g (fracEven w).matrix) := by
  obtain ⟨f, hf, hall⟩ := JointFamilyPaper.tile_odometers_paper LOppAltZeroPaper.corrected_compat_input_paper
  refine ⟨f, hf, fun w => ?_⟩
  obtain ⟨⟨hdo, hde, -, -⟩, hRo, hRe, -⟩ := hall w
  exact ⟨standard_extension_odd w (f w).tOdd hdo hRo, standard_extension_even w (f w).tEven hde hRe⟩

end FLatticePaper.Section9
