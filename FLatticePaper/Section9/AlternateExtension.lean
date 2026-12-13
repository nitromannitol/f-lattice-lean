import FLatticePaper.Section9.AltEvenLow
import FLatticePaper.Section9.AltEvenFar
import FLatticePaper.Section9.AltCover
import FLatticePaper.Section9.HalfTurnCocycle
import FLatticePaper.Section9.StandardExtension
import FLatticePaper.Tiles.MixedCompatEdges
import FLatticePaper.Tiles.TileOdometerNormalization

/-! # The even alternate tile odometer extends to the plane

For a family of the joint data of the text, the even alternate tile odometer of a non-base word takes one value at the lower
point of every overlap along `v₂ + k v₁`; with the half-turn identity this forces the lattice increments of the cocycle
gluing, so the odometer extends to a field on the plane with `eq:periodicity` and quadratic growth. The standard even tile
odometer of the family extends in the same way. -/

namespace FLatticePaper.Section9

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles FLatticePaper.Tiles.StandardClause
  FLatticePaper.Tiles.CommonExtFamily FLatticePaper.Tiles.SiteStrings

private theorem family_tile_part (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (w : Word) :
    SurgicalAlt.RespectsHalfH (SurgicalAlt.altFwdHAnchor JointFamilyPaper.paperJointData.anc w) (hWordOf w true)
      (f w).aEven.val := by
  obtain ⟨⟨-, -, hT, -⟩, -⟩ := hf w
  obtain ⟨-, -, -, -, -, -, -, hRH, -, -, -, -⟩ := hT
  exact hRH

/-- The lower point of an overlap along `v₂ + k v₁` carries the first-tile value of the even alternate tile odometer. -/
theorem altEven_low_value (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (w : Word) (hw : ¬ Standard.IsBase w) :
    ∀ u ∈ (↑(SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w) : Set (ℤ × ℤ)), ∀ k : ℤ,
      u + vP (texV1Even (fracEven w)) (texV2 (fracEven w)) (k, 1) ∈
        (↑(SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w) : Set (ℤ × ℤ)) →
      (f w).aEven.val u = (f w).aEven.val 0 := by
  intro u hu k hk
  have hRa := family_tile_part f hf w
  have hRa' : RespectsTiles .horizontal false (hStringAt (hWordOf w true) 0) (f w).aEven.val := by
    have h := hRa.1
    rw [SurgicalAlt.altFwdHAnchor, (JointFamilyPaper.paper_anc w).1] at h
    exact h
  have hid := TileOdometerNormalization.identities_of_family JointFamilyPaper.paperJointData
    JointFamilyPaper.paper_S JointFamilyPaper.paper_altBase f hf w
  obtain ⟨-, -, -, hN, -⟩ := hid
  have hq := (hWordOf_head_last w true).1
  have hp := (hWordOf_head_last w true).2
  exact MixedCompatEdges.bottom (f w).aEven (hWordOf w true) hq hp hRa' _ hN u
    (AltEvenStrip.altEven_low_mem_walk w hw u hu k hk)


private theorem altE_eq (w : Word) :
    JointFamily.altE w = ((fracEven w).num, -(fracEven w).den) := by
  ext <;> simp [JointFamily.altE, JointFamily.aP2, JointFamily.aQ2, offsetA, fracEven, Parents.current,
    Parents.combine]
  all_goals ring

private theorem dotZ_v1 (w : Word) :
    dotZ ((fracEven w).num, -(fracEven w).den) (texV1Even (fracEven w)) = 0 := by
  simp only [dotZ, texV1Even]
  ring

/-- **Even alternate extension.** The even alternate tile odometer of a non-base word of a paper joint family extends to the
plane with `eq:periodicity` and quadratic growth. -/
theorem alternate_extension_even (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (w : Word) (hw : ¬ Standard.IsBase w) :
    ∃ g : Field, (∃ c : ℤ, ∀ x ∈ (↑(SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w) : Set (ℤ × ℤ)),
        g x = (f w).aEven.val x + c) ∧
      SatisfiesPeriodicity (fracEven w) g ∧ HasQuadraticGrowth g (fracEven w).matrix := by
  obtain ⟨⟨-, -, hT, -⟩, -, -, -, -, hAL⟩ := hf w
  have hdom : (f w).aEven.dom = SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hdae⟩ := hT
    exact hdae.trans (JointFamilyPaper.paper_altBdry w).2
  have hid := TileOdometerNormalization.identities_of_family JointFamilyPaper.paperJointData
    JointFamilyPaper.paper_S JointFamilyPaper.paper_altBase f hf w
  obtain ⟨-, -, -, -, -, -, -, ⟨hhalf, -⟩⟩ := hid
  obtain ⟨-, hv1, -⟩ := hAL
  rw [altE_eq] at hhalf
  have hSo : ∀ x : ℤ × ℤ,
      x ∈ (↑(SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w) : Set (ℤ × ℤ)) ↔ x ∈ (f w).aEven.dom := by
    intro x
    rw [Finset.mem_coe, hdom]
  have hh : ∀ x ∈ (↑(SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w) : Set (ℤ × ℤ)),
      JointFamily.altD w false - x ∈ (↑(SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w) : Set (ℤ × ℤ)) ∧
      2 * ((f w).aEven.val (JointFamily.altD w false - x) - (f w).aEven.val x) =
        dotZ ((fracEven w).num, -(fracEven w).den) (JointFamily.altD w false) -
          2 * dotZ ((fracEven w).num, -(fracEven w).den) x := by
    intro x hx
    obtain ⟨h1, h2⟩ := hhalf x ((hSo x).1 hx)
    refine ⟨(hSo _).2 h1, ?_⟩
    simp only [TileOdometerNormalization.atOrigin, dotS] at h2
    simp only [dotZ]
    linarith
  obtain ⟨c0, hc0⟩ := hv1
  have hv : ∃ c : ℤ, ∀ x ∈ (↑(SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w) : Set (ℤ × ℤ)),
      x + texV1Even (fracEven w) ∈ (↑(SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w) : Set (ℤ × ℤ)) →
      (f w).aEven.val (x + texV1Even (fracEven w)) - (f w).aEven.val x = c := by
    refine ⟨c0, fun x hx hx1 => ?_⟩
    have e : fracEven w = (parentsAt w).current Parity.even := rfl
    have := hc0 x ((hSo x).1 hx) ((hSo _).1 hx1)
    rw [← e] at this
    simp only [dotS, Prod.fst_zero, Prod.snd_zero] at this
    linarith
  obtain ⟨c1, c2, hc1, hcons⟩ := halfTurn_cocycle_consistency
    (↑(SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w) : Set (ℤ × ℤ)) (f w).aEven.val
    (texV1Even (fracEven w)) (texV2 (fracEven w)) ((fracEven w).num, -(fracEven w).den)
    (JointFamily.altD w false) ((f w).aEven.val 0) (dotZ_v1 w) hh hv (altEven_low_value f hf w hw)
    (AltEvenStrip.altEven_far w hw)
  subst hc1
  obtain ⟨F, hF, hF1, hF2⟩ := lattice_cocycle_extension
    (↑(SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w) : Set (ℤ × ℤ)) (f w).aEven.val
    (texV1Even (fracEven w)) (texV2 (fracEven w)) ((fracEven w).num, -(fracEven w).den) 0 c2 (dotZ_v1 w)
    (altEven_dom_cover w) hcons
  have hkern : (fracEven w).modifiedDeck.kernel = texV1Even (fracEven w) :=
    FLatticePaper.Tiles.DeckCoverage.modifiedDeck_kernel_of_even (parentsAt_valid w).current_even_parity
  have hgp : HasGeneratorPeriods (fracEven w) F 0 c2 := by
    refine ⟨fun x => ?_, fun x => ?_⟩
    · rw [hkern]
      have := hF1 x
      linarith
    · have hg : dotZ ((fracEven w).num, -(fracEven w).den) x = -(fracEven w).transverseGrade x := by
        simp only [dotZ, Fraction.transverseGrade]
        ring
      have h2 := hF2 x
      rw [hg] at h2
      show F (x + texV2 (fracEven w)) = F x - (fracEven w).transverseGrade x + c2
      linarith
  obtain ⟨-, -, -, -, -, -, -, -, -, hint⟩ := recursion_unique w
  exact ⟨F, ⟨0, fun x hx => by rw [hF x hx, add_zero]⟩, satisfiesPeriodicity_of_generatorPeriods hint hgp,
    generator_periods_growth hint hgp⟩

/-- The standard even tile odometer of any paper joint family extends to the plane. -/
theorem standard_extension_even_of_family (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (w : Word) :
    ∃ g : Field, (∃ c : ℤ, ∀ x ∈ (↑(Standard.evenTile w) : Set Site), g x = (f w).tEven.val x + c) ∧
      SatisfiesPeriodicity (fracEven w) g ∧ HasQuadraticGrowth g (fracEven w).matrix := by
  obtain ⟨⟨-, -, hT, -⟩, -⟩ := hf w
  obtain ⟨-, -, -, -, -, hRe, -, -, -, hde, -, -⟩ := hT
  exact standard_extension_even w (f w).tEven hde hRe

end FLatticePaper.Section9
