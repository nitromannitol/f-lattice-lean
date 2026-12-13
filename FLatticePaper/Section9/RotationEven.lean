import FLatticePaper.Section9.Rotation

/-! # The quarter turn carries plane fields of the odd tile odometers to the even ones

For a family of the joint data of the text, a plane field of the odd standard (resp. alternate) tile odometer of a word
`w`, with `eq:periodicity` and quadratic growth, is carried by the harmonic quarter turn to a plane field of the even
standard (resp. alternate) tile odometer of the swapped word, again with `eq:periodicity` and quadratic growth. -/

namespace FLatticePaper.Section9

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles FLatticePaper.Tiles.StandardClause
  FLatticePaper.Tiles.CommonExtFamily FLatticePaper.Tiles.SiteStrings

/-! ### The even target -/

/-- Multiplication by `I` carries the period lattice of the rotation of an odd fraction into that of the fraction. -/
private theorem mulI_mem_span_of_rotate {f : Fraction} (hodd : f.Odd) {v : Site}
    (hv : v ∈ f.rotate.modifiedDeck.span) : mulI v ∈ f.modifiedDeck.span := by
  obtain ⟨i, j, rfl⟩ := hv
  obtain ⟨hk, ht⟩ := Induction.modifiedDeck_odd hodd
  obtain ⟨hk', ht'⟩ := Induction.modifiedDeck_even (Fraction.rotate_even_of_odd hodd)
  obtain ⟨h1, h2⟩ := Induction.rotate_num_den_of_odd hodd
  refine ⟨-j, i, ?_⟩
  simp only [PeriodDeck.combine, hk, ht, hk', ht', h1, h2, mulI]
  refine Prod.ext ?_ ?_ <;> simp <;> ring

/-- The period lattice of the rotation of an odd fraction consists of sites of even coordinate sum. -/
private theorem evenSite_of_mem_span_rotate {f : Fraction} (hodd : f.Odd) {v : Site}
    (hv : v ∈ f.rotate.modifiedDeck.span) : EvenSite v := by
  obtain ⟨i, j, rfl⟩ := hv
  obtain ⟨hk', ht'⟩ := Induction.modifiedDeck_even (Fraction.rotate_even_of_odd hodd)
  obtain ⟨h1, h2⟩ := Induction.rotate_num_den_of_odd hodd
  unfold EvenSite
  simp only [PeriodDeck.combine, hk', ht', h1, h2]
  have h : i * (f.den + f.num) + j * (f.den - f.num - (f.den + f.num)) +
      (i * (f.den - f.num) + j * (f.den - f.num + (f.den + f.num))) =
      2 * (i * f.den + j * (f.den - f.num)) := by ring
  rw [h]
  simp

/-- The matrix identity of an odd fraction and its rotation, with the roles exchanged. -/
private theorem dot_rotate_identity_even {f : Fraction} (hodd : f.Odd) (hT : (f.periodDenominator : ℝ) ≠ 0)
    (x v : Site) :
    dotProduct (siteVector x) (f.rotate.matrix.mulVec (siteVector v)) =
      dotProduct (siteVector (mulI x)) (f.matrix.mulVec (siteVector (mulI v))) +
        dotProduct (siteVector x)
          ((!![1 / 2, 1 / 2; 1 / 2, -1 / 2] : Matrix (Fin 2) (Fin 2) ℝ).mulVec (siteVector v)) := by
  obtain ⟨h1, h2⟩ := Induction.rotate_num_den_of_odd hodd
  simp only [Fraction.matrix]
  rw [h1, h2]
  have hT2 : ((f.rotate.periodDenominator : ℤ) : ℝ) = 2 * ((f.periodDenominator : ℤ) : ℝ) :=
    Induction.rotate_periodDenominator_real hodd
  rw [hT2]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, siteVector, mulI]
  field_simp
  rw [Induction.periodDenominator_real f]
  ring

/-- The quadratic part of the quarter-turned growth towards the even rotation. -/
private theorem growth_identity_even {f : Fraction} (hodd : f.Odd) (hT : (f.periodDenominator : ℝ) ≠ 0) (x : Site) :
    matrixQuadratic f.matrix (-x.2, x.1 - 1) + (Induction.harmonicGrid x : ℝ) -
        matrixQuadratic f.rotate.matrix x =
      ((f.den : ℝ) ^ 2 / (f.periodDenominator : ℝ)) * x.1 -
        (1 / 2 - ((f.den : ℝ) * f.num) / (f.periodDenominator : ℝ)) * x.2 -
        (f.den : ℝ) ^ 2 / (2 * (f.periodDenominator : ℝ)) - Induction.parityReal x / 4 := by
  obtain ⟨h1, h2⟩ := Induction.rotate_num_den_of_odd hodd
  rw [Induction.harmonicGrid_real]
  unfold matrixQuadratic
  simp only [Fraction.matrix]
  rw [h1, h2, Induction.rotate_periodDenominator_real hodd]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, siteVector]
  field_simp
  rw [Induction.periodDenominator_real f]
  ring

/-- The quarter turn of a field with the periodicity of an odd fraction has the periodicity of its rotation. -/
theorem satisfiesPeriodicity_quarterTurn_even {p : Fraction} (hodd : p.Odd) (hint : p.Interior) {G : Field}
    (hps : SatisfiesPeriodicity p G) : SatisfiesPeriodicity p.rotate (Induction.quarterTurnField G) := by
  have hT : (p.periodDenominator : ℝ) ≠ 0 := by
    have hpos := Fraction.periodDenominator_pos hint.inUnitInterval
    exact_mod_cast hpos.ne'
  intro v hv
  obtain ⟨cu, hcu⟩ := hps (mulI v) (mulI_mem_span_of_rotate hodd hv)
  refine ⟨2 * cu - G ((0, 1) + mulI v) + G (0, 1) + Induction.harmonicGrid v, fun x => ?_⟩
  have hG1 := hcu (0, 1)
  have hGZ := hcu (-x.2, x.1 - 1)
  have hZ : (-(x + v).2, (x + v).1 - 1) = (-x.2, x.1 - 1) + mulI v := by
    refine Prod.ext ?_ ?_ <;> simp [mulI] <;> ring
  have hdot := dot_rotate_identity_even hodd hT x v
  have hh := Induction.harmonicGrid_translate x v (evenSite_of_mem_span_rotate hodd hv)
  have h01 : dotProduct (siteVector (0, 1)) (p.matrix.mulVec (siteVector (mulI v))) =
      (p.matrix.mulVec (siteVector (mulI v))) 1 := by
    simp [dotProduct, Fin.sum_univ_two, siteVector]
  have hZdot : dotProduct (siteVector (-x.2, x.1 - 1)) (p.matrix.mulVec (siteVector (mulI v))) =
      dotProduct (siteVector (mulI x)) (p.matrix.mulVec (siteVector (mulI v))) -
        (p.matrix.mulVec (siteVector (mulI v))) 1 := by
    simp [dotProduct, Fin.sum_univ_two, siteVector, mulI]
    ring
  rw [h01] at hG1
  unfold Induction.quarterTurnField
  rw [Induction.quarterTurn_site (x + v), Induction.quarterTurn_site x, hZ]
  push_cast
  rw [hGZ, hh]
  linarith [hdot, hZdot, hG1]

/-- The quarter turn of a field with the growth of an odd fraction has the growth of its rotation. -/
theorem hasQuadraticGrowth_quarterTurn_even {p : Fraction} (hodd : p.Odd) (hint : p.Interior) {G : Field}
    (hg : HasQuadraticGrowth G p.matrix) :
    HasQuadraticGrowth (Induction.quarterTurnField G) p.rotate.matrix := by
  have hT : (p.periodDenominator : ℝ) ≠ 0 := by
    have hpos := Fraction.periodDenominator_pos hint.inUnitInterval
    exact_mod_cast hpos.ne'
  rw [Induction.quarterTurnField_eq]
  exact Induction.growth_of_affine_remainder hg Induction.harmonicGrid _ _ _ (growth_identity_even hodd hT)

/-! ### The rotation theorems -/

private theorem kernel_shift_odd (w : Word) {G : Field} (hp : SatisfiesPeriodicity (fracOdd w) G) :
    ∃ c : ℤ, ∀ z : Site, G (z + texV1Odd (fracOdd w)) = G z + c := by
  have hk : (fracOdd w).modifiedDeck.kernel = texV1Odd (fracOdd w) :=
    FLatticePaper.Tiles.DeckCoverage.modifiedDeck_kernel_of_odd (fracOdd_odd w)
  have hmem : texV1Odd (fracOdd w) ∈ (fracOdd w).modifiedDeck.span :=
    ⟨1, 0, by rw [PeriodDeck.combine, ← hk]; ext <;> simp⟩
  obtain ⟨c, hc⟩ := hp _ hmem
  refine ⟨c, fun z => ?_⟩
  have h1 := hc z
  have hker := Fraction.matrix_mulVec_kernel (fracOdd w)
  rw [hk] at hker
  rw [hker] at h1
  simp only [dotProduct, Fin.sum_univ_two, siteVector, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_zero, add_zero, Int.cast_zero] at h1
  exact_mod_cast (by linarith : ((G (z + texV1Odd (fracOdd w)) : ℤ) : ℝ) = (G z : ℝ) + c)

private theorem fracOdd_interior (w : Word) : (fracOdd w).Interior :=
  (parentsAt_valid w).current_interior .odd

private theorem family_doms' (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (w : Word) :
    (f w).tOdd.dom = Standard.oddTile w ∧ (f w).tEven.dom = Standard.evenTile w ∧
      (f w).aOdd.dom = SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w ∧
      (f w).aEven.dom = SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w := by
  obtain ⟨⟨-, -, hT, -⟩, -⟩ := hf w
  obtain ⟨-, -, -, -, -, -, -, -, hdo, hde, hdao, hdae⟩ := hT
  exact ⟨hdo, hde, hdao.trans (JointFamilyPaper.paper_altBdry w).1, hdae.trans (JointFamilyPaper.paper_altBdry w).2⟩

private theorem h0_eq' (x : Site) : JointFamily.h0 x = -Induction.harmonicGrid x := by
  have h1 := four_mul_centeredQuarterTurnCorrection x
  have h2 := Induction.harmonicGrid_exact x
  unfold JointFamily.h0
  linarith

/-- (R1, converse, standard) The quarter turn of a plane field of the odd standard tile odometer of `w` is a plane field
of the even standard tile odometer of `swapW w`. -/
theorem standard_rotation_odd (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f)
    (w : Word) (G : Field) (hG : ∃ c : ℤ, ∀ x ∈ (↑(Standard.oddTile w) : Set Site), G x = (f w).tOdd.val x + c)
    (hp : SatisfiesPeriodicity (fracOdd w) G) (hg : HasQuadraticGrowth G (fracOdd w).matrix) :
    (∃ c : ℤ, ∀ x ∈ (↑(Standard.evenTile (Standard.swapW w)) : Set Site),
        Induction.quarterTurnField G x = (f (Standard.swapW w)).tEven.val x + c) ∧
      SatisfiesPeriodicity (fracEven (Standard.swapW w)) (Induction.quarterTurnField G) ∧
      HasQuadraticGrowth (Induction.quarterTurnField G) (fracEven (Standard.swapW w)).matrix := by
  have hrot := fracEven_swapW w
  have hodd := fracOdd_odd w
  have hint := fracOdd_interior w
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := hG
    obtain ⟨cU, hcU⟩ := kernel_shift_odd w hp
    have hid := TileOdometerNormalization.identities_of_family JointFamilyPaper.paperJointData
      JointFamilyPaper.paper_S JointFamilyPaper.paper_altBase f hf w
    obtain ⟨-, -, -, -, ⟨-, -, -, hr⟩, -, -, -⟩ := hid
    have hr : ∀ x ∈ (f (Standard.swapW w)).tEven.dom,
        mulI x + texV1Odd (fracOdd w) - ((0 : ℤ), (1 : ℤ)) ∈ (f w).tOdd.dom ∧
          TileOdometerNormalization.atOrigin (f (Standard.swapW w)).tEven x =
            TileOdometerNormalization.atOrigin (f w).tOdd
              (mulI x + texV1Odd (fracOdd w) - ((0 : ℤ), (1 : ℤ))) - JointFamily.h0 x := hr
    obtain ⟨hdO, -, -, -⟩ := family_doms' f hf w
    obtain ⟨-, hdE, -, -⟩ := family_doms' f hf (Standard.swapW w)
    refine ⟨c - cU + (f w).tOdd.val 0 - (f (Standard.swapW w)).tEven.val 0, fun x hx => ?_⟩
    have hx' : x ∈ (f (Standard.swapW w)).tEven.dom := by rw [hdE]; exact_mod_cast hx
    obtain ⟨hy, hat⟩ := hr x hx'
    have hy' : mulI x + texV1Odd (fracOdd w) - ((0 : ℤ), (1 : ℤ)) ∈ (↑(Standard.oddTile w) : Set Site) := by
      rw [← hdO]; exact_mod_cast hy
    have hz : ((-x.2, x.1 - 1) : Site) = mulI x - ((0 : ℤ), (1 : ℤ)) := by
      ext <;> simp [mulI]
    have hyz : mulI x + texV1Odd (fracOdd w) - ((0 : ℤ), (1 : ℤ)) =
        ((-x.2, x.1 - 1) : Site) + texV1Odd (fracOdd w) := by
      rw [hz]; abel
    rw [hyz] at hy' hat
    have hGy := hc _ hy'
    have hGk := hcU ((-x.2, x.1 - 1) : Site)
    rw [Induction.quarterTurnField_eq]
    simp only [TileOdometerNormalization.atOrigin, h0_eq'] at hat
    simp only
    linarith
  · rw [hrot]
    exact satisfiesPeriodicity_quarterTurn_even hodd hint hp
  · rw [hrot]
    exact hasQuadraticGrowth_quarterTurn_even hodd hint hg

/-- (R1, converse, alternate) The rotated plane field of the odd alternate tile odometer of `w` is a plane field of the
even alternate tile odometer of `swapW w`. -/
theorem alternate_rotation_odd (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f)
    (w : Word) (A : Field)
    (hA : ∃ c : ℤ, ∀ x ∈ (↑(SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w) : Set Site),
      A x = (f w).aOdd.val x + c)
    (hp : SatisfiesPeriodicity (fracOdd w) A) (hg : HasQuadraticGrowth A (fracOdd w).matrix) :
    (∃ c : ℤ, ∀ x ∈ (↑(SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles (Standard.swapW w)) : Set Site),
        A (mulI x + (JointFamily.altCf w true).1) + Induction.harmonicGrid x +
            dotS (JointFamily.altCf w true).2 x =
          (f (Standard.swapW w)).aEven.val x + c) ∧
      SatisfiesPeriodicity (fracEven (Standard.swapW w))
        (fun x => A (mulI x + (JointFamily.altCf w true).1) + Induction.harmonicGrid x +
          dotS (JointFamily.altCf w true).2 x) ∧
      HasQuadraticGrowth
        (fun x => A (mulI x + (JointFamily.altCf w true).1) + Induction.harmonicGrid x +
          dotS (JointFamily.altCf w true).2 x)
        (fracEven (Standard.swapW w)).matrix := by
  have hrot := fracEven_swapW w
  have hodd := fracOdd_odd w
  have hint := fracOdd_interior w
  have hT : ((fracOdd w).periodDenominator : ℝ) ≠ 0 := by
    have hpos := Fraction.periodDenominator_pos hint.inUnitInterval
    exact_mod_cast hpos.ne'
  set a := (JointFamily.altCf w true).1 with ha
  set γ := (JointFamily.altCf w true).2 with hγ
  have hform : (fun x : Site => A (mulI x + a) + Induction.harmonicGrid x + dotS γ x) =
      fun x => Induction.quarterTurnField (fun y => A (y + (a + ((0 : ℤ), (1 : ℤ))))) x + dotS γ x := by
    funext x
    rw [Induction.quarterTurnField_eq]
    have : ((-x.2, x.1 - 1) : Site) + (a + ((0 : ℤ), (1 : ℤ))) = mulI x + a := by
      ext <;> simp [mulI]
    simp only [this]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := hA
    have hid := TileOdometerNormalization.identities_of_family JointFamilyPaper.paperJointData
      JointFamilyPaper.paper_S JointFamilyPaper.paper_altBase f hf w
    obtain ⟨-, -, -, -, -, -, ⟨-, hr⟩, -⟩ := hid
    obtain ⟨c₀, hr⟩ := hr
    obtain ⟨-, -, hdO, -⟩ := family_doms' f hf w
    obtain ⟨-, -, -, hdE⟩ := family_doms' f hf (Standard.swapW w)
    refine ⟨c + (f w).aOdd.val 0 - c₀ - (f (Standard.swapW w)).aEven.val 0, fun x hx => ?_⟩
    have hx' : x ∈ (f (Standard.swapW w)).aEven.dom := by rw [hdE]; exact_mod_cast hx
    obtain ⟨hy, hat⟩ := hr x hx'
    have hy' : mulI x + a ∈ (↑(SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w) : Set Site) := by
      rw [← hdO]; exact_mod_cast hy
    have hAy := hc _ hy'
    simp only [TileOdometerNormalization.atOrigin, h0_eq'] at hat
    linarith
  · rw [hform, hrot]
    exact satisfiesPeriodicity_add_linear
      (satisfiesPeriodicity_quarterTurn_even hodd hint (satisfiesPeriodicity_translate hp (a + ((0 : ℤ), (1 : ℤ))))) γ
  · rw [hform, hrot]
    have h1 := hasQuadraticGrowth_translate hg (a + ((0 : ℤ), (1 : ℤ)))
    have h2 := Induction.growth_of_affine_remainder (Mf := (fracOdd w).rotate.matrix) h1
      (fun x => Induction.harmonicGrid x + dotS γ x)
      (((fracOdd w).den : ℝ) ^ 2 / ((fracOdd w).periodDenominator : ℝ) + γ.1)
      (1 / 2 - ((fracOdd w).den * (fracOdd w).num : ℝ) / ((fracOdd w).periodDenominator : ℝ) - γ.2)
      (((fracOdd w).den : ℝ) ^ 2 / (2 * ((fracOdd w).periodDenominator : ℝ)))
      (fun x => by
        have := growth_identity_even hodd hT x
        simp only [dotS]
        push_cast
        linarith)
    convert h2 using 1
    funext x
    rw [Induction.quarterTurnField_eq]
    ring

end FLatticePaper.Section9
