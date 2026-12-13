import FLatticePaper.Section9.Criterion
import FLatticePaper.Plane.OdometerTheorem

/-! # `theorem:odometers` at one fraction from binary heights and the absence of forbidden sets

Section 9 is to show, for the plane extensions of the printed standard and alternate tile odometers, that the height
`1 + Δf` is binary and that no nonempty finite set is forbidden (9.1); in Lean this is the hypothesis `WordTarget`
(`Section9/Target.lean`). Together with the generator periods and a
non-affine difference this is `theorem:odometers` at the fraction: superharmonicity comes from the binary heights,
recurrence from the absence of forbidden sets, quadratic growth and `eq:periodicity` from the generator periods. -/

namespace FLatticePaper.Section9

open Farey

/-- `theorem:odometers` at one fraction from two odometers with the generator identities and a difference that is not
integer affine (the public form of the pair lemma of `Plane/OdometerTheorem.lean`). -/
theorem odometersTheoremAt_of_odometerPair {fraction : Fraction} (hinterval : fraction.InUnitInterval)
    {standard alternate : Field} {standardU standardV alternateU alternateV : ℤ}
    (hstandard : IsOdometer fraction standard) (halternate : IsOdometer fraction alternate)
    (hperiodStandard : HasGeneratorPeriods fraction standard standardU standardV)
    (hperiodAlternate : HasGeneratorPeriods fraction alternate alternateU alternateV)
    (hdistinct : ¬ IntegerAffine (fun x => alternate x - standard x)) :
    OdometersTheoremAt fraction := by
  refine ⟨standard, alternate, hstandard, halternate,
    satisfiesPeriodicity_of_generatorPeriods hinterval hperiodStandard,
    satisfiesPeriodicity_of_generatorPeriods hinterval hperiodAlternate, ?_, hdistinct⟩
  rintro rfl
  exact hdistinct ⟨0, 0, fun x => by simp⟩

/-- `theorem:odometers` at one fraction from two fields with binary heights, no nonempty finite forbidden set,
`eq:periodicity`, quadratic growth, and a difference that is not integer affine. -/
theorem odometersTheoremAt_of_binary_periodicity {fraction : Fraction} {standard alternate : Field}
    (hbS : BinaryHeight standard) (hnS : NoForbidden standard)
    (hbA : BinaryHeight alternate) (hnA : NoForbidden alternate)
    (hpS : SatisfiesPeriodicity fraction standard) (hpA : SatisfiesPeriodicity fraction alternate)
    (hgS : HasQuadraticGrowth standard fraction.matrix) (hgA : HasQuadraticGrowth alternate fraction.matrix)
    (hdistinct : ¬ IntegerAffine (fun x => alternate x - standard x)) :
    OdometersTheoremAt fraction := by
  refine ⟨standard, alternate, ⟨hbS.superharmonic, recurrent_of_noForbidden hnS, hgS⟩,
    ⟨hbA.superharmonic, recurrent_of_noForbidden hnA, hgA⟩, hpS, hpA, ?_, hdistinct⟩
  rintro rfl
  exact hdistinct ⟨0, 0, fun x => by simp⟩

/-- `theorem:odometers` at one fraction from two fields with binary heights, no nonempty finite forbidden set, the two
generator identities, and a difference that is not integer affine. -/
theorem odometersTheoremAt_of_binary {fraction : Fraction} (hinterval : fraction.InUnitInterval)
    {standard alternate : Field} {standardU standardV alternateU alternateV : ℤ}
    (hbS : BinaryHeight standard) (hnS : NoForbidden standard)
    (hbA : BinaryHeight alternate) (hnA : NoForbidden alternate)
    (hpS : HasGeneratorPeriods fraction standard standardU standardV)
    (hpA : HasGeneratorPeriods fraction alternate alternateU alternateV)
    (hdistinct : ¬ IntegerAffine (fun x => alternate x - standard x)) :
    OdometersTheoremAt fraction := by
  refine ⟨standard, alternate,
    ⟨hbS.superharmonic, recurrent_of_noForbidden hnS, generator_periods_growth hinterval hpS⟩,
    ⟨hbA.superharmonic, recurrent_of_noForbidden hnA, generator_periods_growth hinterval hpA⟩,
    satisfiesPeriodicity_of_generatorPeriods hinterval hpS, satisfiesPeriodicity_of_generatorPeriods hinterval hpA,
    ?_, hdistinct⟩
  rintro rfl
  exact hdistinct ⟨0, 0, fun x => by simp⟩

end FLatticePaper.Section9
