import FLatticePaper.Farey.RationalBirth
import FLatticePaper.Tiles.WeakAltFamilyComposition

/-! # Rational births and the weak odometers of one joint family -/

namespace FLatticePaper.Tiles.WeakRationalCoverage

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open JointFamily JointFamilyPaper WeakStandardWitness WeakAltFamilyComposition

/-- The weak standard child at a proper rational's birth register. -/
def standardAt (g : Word → JSlice) (birth : Birth) : PartialOdometer :=
  match birth.2 with
  | .odd => (g birth.1).wOdd
  | .even => (g birth.1).wEven

/-- The weak alternate child at the same birth register. -/
def alternateAt (g : Word → JSlice) (birth : Birth) : PartialOdometer :=
  match birth.2 with
  | .odd => (g birth.1).waOdd
  | .even => (g birth.1).waEven

/-- The selected actual fields, domains, and both lattice generators at a birth. -/
def BirthProjection (g : Word → JSlice) (birth : Birth) : Prop :=
  let w := birth.1
  let s := standardAt g birth
  let a := alternateAt g birth
  WeakStandardProperties w (g w).wOdd (g w).wEven ∧
  WeakAlternatePart g w ∧
  match birth.2 with
  | .odd =>
      s.dom = paperJointData.S.bdry (some w) true ∧
      a.dom = paperJointData.altBdry (some w) true ∧
      LatticeSelfCompatible s (texV1Odd ((parentsAt w).current .odd)) 0 ∧
      LatticeSelfCompatible s (texV2 ((parentsAt w).current .odd))
        (offsetA ((parentsAt w).current .odd).num ((parentsAt w).current .odd).den true) ∧
      LatticeSelfCompatible a (texV1Odd ((parentsAt w).current .odd)) 0 ∧
      LatticeSelfCompatible a (texV2 ((parentsAt w).current .odd))
        (offsetA ((parentsAt w).current .odd).num ((parentsAt w).current .odd).den true)
  | .even =>
      s.dom = paperJointData.S.bdry (some w) false ∧
      a.dom = paperJointData.altBdry (some w) false ∧
      LatticeSelfCompatible s (texV1Even ((parentsAt w).current .even)) 0 ∧
      LatticeSelfCompatible s (texV2 ((parentsAt w).current .even))
        (offsetA ((parentsAt w).current .even).num ((parentsAt w).current .even).den true) ∧
      LatticeSelfCompatible a (texV1Even ((parentsAt w).current .even)) 0 ∧
      LatticeSelfCompatible a (texV2 ((parentsAt w).current .even))
        (offsetA ((parentsAt w).current .even).num ((parentsAt w).current .even).den true)

/-- Every proper birth projects the corresponding actual fields of the same family. -/
theorem birth_projection (g : Word → JSlice) (hg : PaperJointFamily g) (birth : Birth) :
    BirthProjection g birth := by
  obtain ⟨w, p⟩ := birth
  have hw := (hg w).1
  have hs := (hg w).2.1
  have ha := (hg w).2.2.1
  have halt : AltLatticeSelfCompat w (g w).waOdd (g w).waEven := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ := ha
    exact h
  cases p with
  | odd =>
      exact ⟨hs, ha, hw.1, ha.1, hs.2.2.1, hs.2.2.2.1, halt.1.1, halt.1.2⟩
  | even =>
      exact ⟨hs, ha, hw.2.1, ha.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2, halt.2.1, halt.2.2⟩

/-- The explicit zero and one odometers used as endpoint base fields. -/
theorem endpoint_fields :
    root.odd = (⟨0, 1⟩ : Fraction) ∧ root.even = (⟨1, 1⟩ : Fraction) ∧
    paperJointData.S.zeroO.dom = Standard.zeroTile ∧
    paperJointData.S.zeroO.val = zeroOdometer ∧
    paperJointData.S.oneO.dom = Standard.oneTile ∧
    paperJointData.S.oneO.val = oneOdometer := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A single conditional paper family covers proper rationals uniquely; the endpoints use the base fields. -/
theorem rational_coverage_of_paper_family
    (hcc : TileCompatInputs.CorrectedCompatInput paperJointData) :
    ∃ g : Word → JSlice, PaperJointFamily g ∧
      (∀ value : ℚ, 0 < value → value < 1 →
        ∃! birth : Birth, birth.fraction.toRat = value ∧ BirthProjection g birth) ∧
      (∀ fraction : Fraction, fraction.Interior → fraction.Reduced →
        ∃! birth : Birth, birth.fraction = fraction ∧ BirthProjection g birth) ∧
      root.odd = (⟨0, 1⟩ : Fraction) ∧ root.even = (⟨1, 1⟩ : Fraction) ∧
      paperJointData.S.zeroO.dom = Standard.zeroTile ∧
      paperJointData.S.zeroO.val = zeroOdometer ∧
      paperJointData.S.oneO.dom = Standard.oneTile ∧
      paperJointData.S.oneO.val = oneOdometer := by
  obtain ⟨g, hg⟩ := joint_family_paper_with_weak_properties hcc
  refine ⟨g, hg, ?_, ?_, endpoint_fields⟩
  · intro value hlo hhi
    obtain ⟨birth, hb, hu⟩ := existsUnique_rational_birth value hlo hhi
    refine ⟨birth, ⟨hb, birth_projection g hg birth⟩, ?_⟩
    intro other ho
    exact hu other ho.1
  · intro fraction hinterior hreduced
    obtain ⟨birth, hb, hu⟩ := existsUnique_birth fraction hinterior hreduced
    refine ⟨birth, ⟨hb, birth_projection g hg birth⟩, ?_⟩
    intro other ho
    exact hu other ho.1


end FLatticePaper.Tiles.WeakRationalCoverage
