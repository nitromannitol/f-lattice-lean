import FLatticePaper.Section9.AlternateExtension
import FLatticePaper.Section9.EvenReduction
import FLatticePaper.Plane.Induction.OddStep
import FLatticePaper.Construction.QuarterTurnCorrection

/-! # The quarter turn carries plane fields of the even tile odometers to the odd ones

For a family of the joint data of the text, a plane field of the even standard (resp. alternate) tile odometer of a word
`w`, with `eq:periodicity` and quadratic growth, is carried by the harmonic quarter turn to a plane field of the odd
standard (resp. alternate) tile odometer of the swapped word, again with `eq:periodicity` and quadratic growth. -/

namespace FLatticePaper.Section9

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles FLatticePaper.Tiles.StandardClause
  FLatticePaper.Tiles.CommonExtFamily FLatticePaper.Tiles.SiteStrings

/-! ### Small facts on periodicity and growth -/

private theorem dot_siteVector_add (x s : Site) (u : Fin 2 → ℝ) :
    dotProduct (siteVector (x + s)) u = dotProduct (siteVector x) u + dotProduct (siteVector s) u := by
  simp only [dotProduct, Fin.sum_univ_two, siteVector, Prod.fst_add, Prod.snd_add]
  push_cast
  ring

/-- A translate of a field with `eq:periodicity` has `eq:periodicity` with the same matrix. -/
theorem satisfiesPeriodicity_translate {f : Fraction} {G : Field} (hp : SatisfiesPeriodicity f G) (s : Site) :
    SatisfiesPeriodicity f (fun y => G (y + s)) := by
  intro v hv
  obtain ⟨c, hc⟩ := hp v hv
  refine ⟨G (s + v) - G s, fun x => ?_⟩
  have h1 := hc (x + s)
  have h2 := hc s
  have e : x + v + s = x + s + v := by abel
  rw [dot_siteVector_add] at h1
  show (G (x + v + s) : ℝ) = (G (x + s) : ℝ) + _ + ((G (s + v) - G s : ℤ) : ℝ)
  rw [e]
  push_cast
  linarith

/-- Adding an integer linear function to a field with `eq:periodicity` keeps `eq:periodicity`. -/
theorem satisfiesPeriodicity_add_linear {f : Fraction} {G : Field} (hp : SatisfiesPeriodicity f G) (γ : Site) :
    SatisfiesPeriodicity f (fun y => G y + dotS γ y) := by
  intro v hv
  obtain ⟨c, hc⟩ := hp v hv
  refine ⟨c + dotS γ v, fun x => ?_⟩
  have h1 := hc x
  simp only [dotS, Prod.fst_add, Prod.snd_add]
  push_cast
  linarith

/-- A translate of a field with quadratic growth has quadratic growth with the same matrix. -/
theorem hasQuadraticGrowth_translate {G : Field} {M : Matrix (Fin 2) (Fin 2) ℝ} (hg : HasQuadraticGrowth G M)
    (s : Site) : HasQuadraticGrowth (fun y => G (y + s)) M := by
  obtain ⟨B1, B2, B0, hB⟩ : ∃ B1 B2 B0 : ℝ, ∀ x : Site,
      matrixQuadratic M (x + s) - matrixQuadratic M x = B1 * x.1 + B2 * x.2 + B0 := by
    refine ⟨(2 * M 0 0 * s.1 + (M 0 1 + M 1 0) * s.2) / 2, ((M 0 1 + M 1 0) * s.1 + 2 * M 1 1 * s.2) / 2,
      matrixQuadratic M s, fun x => ?_⟩
    simp only [matrixQuadratic, dotProduct, Matrix.mulVec, Fin.sum_univ_two, siteVector, Prod.fst_add, Prod.snd_add]
    simp
    ring
  intro ε hε
  obtain ⟨R1, hR1, hG1⟩ := hg (ε / 4) (by positivity)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (s.1 : ℝ) ^ 2 + (s.2 : ℝ) ^ 2 := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = |B1| + |B2| + |B0| := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 2 + 2 * R1 + 2 * c + 4 * K / ε := ⟨_, rfl⟩
  have hKε : 0 ≤ 4 * K / ε := by positivity
  have hR1' : 2 * R1 ≤ R := by rw [hR]; linarith
  have hR2 : 2 * c + 2 ≤ R := by rw [hR]; linarith
  have hRpos : 1 ≤ R := by linarith
  have hRK : 4 * K ≤ ε * R := by
    have : ε * R = ε * (2 + 2 * R1 + 2 * c) + 4 * K := by
      rw [hR]; field_simp
    have h2 : 0 ≤ ε * (2 + 2 * R1 + 2 * c) := by positivity
    linarith
  have hRsq : 2 * R1 ^ 2 + 2 * c ≤ R ^ 2 := by
    have h1 : (2 * R1) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by linarith) hR1' 2
    have h2 : (2 * c + 2) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by linarith) hR2 2
    nlinarith [h1, h2, sq_nonneg c, hc0]
  refine ⟨R, by linarith, fun x hx => ?_⟩
  set n := squaredSize x with hn
  have hn0 : 0 ≤ n := by rw [hn]; unfold squaredSize; positivity
  have hxs : squaredSize (x + s) ≤ 2 * n + 2 * c := by
    rw [hn, hc]; unfold squaredSize
    simp only [Prod.fst_add, Prod.snd_add]
    push_cast
    nlinarith [sq_nonneg ((x.1 : ℝ) - s.1), sq_nonneg ((x.2 : ℝ) - s.2)]
  have hxs' : n ≤ 2 * squaredSize (x + s) + 2 * c := by
    rw [hn, hc]; unfold squaredSize
    simp only [Prod.fst_add, Prod.snd_add]
    push_cast
    nlinarith [sq_nonneg (((x.1 : ℝ) + s.1) + s.1), sq_nonneg (((x.2 : ℝ) + s.2) + s.2)]
  have hxsq1 : (x.1 : ℝ) ^ 2 ≤ n := by rw [hn]; unfold squaredSize; nlinarith [sq_nonneg (x.2 : ℝ)]
  have hxsq2 : (x.2 : ℝ) ^ 2 ≤ n := by rw [hn]; unfold squaredSize; nlinarith [sq_nonneg (x.1 : ℝ)]
  have hx1 : |(x.1 : ℝ)| ≤ n / R := Induction.coord_le_size_div _ _ _ (by linarith) hx hxsq1
  have hx2 : |(x.2 : ℝ)| ≤ n / R := Induction.coord_le_size_div _ _ _ (by linarith) hx hxsq2
  have hnR : 1 ≤ n / R := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [hx]
  have hlow : R1 ^ 2 ≤ squaredSize (x + s) := by
    have : R ^ 2 ≤ n := hx
    linarith
  have herr := hG1 (x + s) hlow
  have hlin : |B1 * x.1 + B2 * x.2 + B0| ≤ K * (n / R) := by
    have e1 : |B1 * (x.1 : ℝ)| ≤ |B1| * (n / R) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx1 (abs_nonneg _)
    have e2 : |B2 * (x.2 : ℝ)| ≤ |B2| * (n / R) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx2 (abs_nonneg _)
    have f1 := abs_add_le (B1 * (x.1 : ℝ) + B2 * x.2) B0
    have f2 := abs_add_le (B1 * (x.1 : ℝ)) (B2 * x.2)
    have e3 : |B0| * 1 ≤ |B0| * (n / R) := mul_le_mul_of_nonneg_left hnR (abs_nonneg _)
    rw [hK]
    linarith [e1, e2, e3, f1, f2]
  have hKn : K * (n / R) ≤ ε / 4 * n := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hn0 (sub_nonneg.2 hRK)]
  have hsplit : ((fun y => G (y + s)) x : ℝ) - matrixQuadratic M x =
      ((G (x + s) : ℝ) - matrixQuadratic M (x + s)) + (B1 * x.1 + B2 * x.2 + B0) := by
    simp only
    rw [← hB x]
    ring
  rw [hsplit]
  have hfin := abs_add_le ((G (x + s) : ℝ) - matrixQuadratic M (x + s)) (B1 * x.1 + B2 * x.2 + B0)
  have hnc : 2 * c ≤ n := by
    have : R ^ 2 ≤ n := hx
    nlinarith [sq_nonneg R1]
  have h3 : ε / 4 * squaredSize (x + s) ≤ ε / 4 * (3 * n) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith [hfin, herr, hlin, hKn, h3]

/-! ### The tile data of a family -/

private theorem family_doms (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (w : Word) :
    (f w).tOdd.dom = Standard.oddTile w ∧ (f w).tEven.dom = Standard.evenTile w ∧
      (f w).aOdd.dom = SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w ∧
      (f w).aEven.dom = SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w := by
  obtain ⟨⟨-, -, hT, -⟩, -⟩ := hf w
  obtain ⟨-, -, -, -, -, -, -, -, hdo, hde, hdao, hdae⟩ := hT
  exact ⟨hdo, hde, hdao.trans (JointFamilyPaper.paper_altBdry w).1, hdae.trans (JointFamilyPaper.paper_altBdry w).2⟩

private theorem h0_eq (x : Site) : JointFamily.h0 x = -Induction.harmonicGrid x := by
  have h1 := four_mul_centeredQuarterTurnCorrection x
  have h2 := Induction.harmonicGrid_exact x
  unfold JointFamily.h0
  linarith

private theorem fracOdd_swapW_rotate (w : Word) : (fracOdd (Standard.swapW w)).rotate = fracEven w := by
  have h := fracEven_swapW (Standard.swapW w)
  rw [StandardHalfTurn.swapW_swapW] at h
  exact h.symm

private theorem periodDenominator_ne (w : Word) : ((fracOdd (Standard.swapW w)).periodDenominator : ℝ) ≠ 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, hint, -⟩ := recursion_unique (Standard.swapW w)
  have hpos := Fraction.periodDenominator_pos hint
  exact_mod_cast hpos.ne'

private theorem kernel_shift (w : Word) {G : Field} (hp : SatisfiesPeriodicity (fracEven w) G) :
    ∃ c : ℤ, ∀ z : Site, G (z + texV1Even (fracEven w)) = G z + c := by
  obtain ⟨-, -, -, -, -, -, hev, -⟩ := recursion_unique w
  have hk : (fracEven w).modifiedDeck.kernel = texV1Even (fracEven w) :=
    FLatticePaper.Tiles.DeckCoverage.modifiedDeck_kernel_of_even hev
  have hmem : texV1Even (fracEven w) ∈ (fracEven w).modifiedDeck.span :=
    ⟨1, 0, by rw [PeriodDeck.combine, ← hk]; ext <;> simp⟩
  obtain ⟨c, hc⟩ := hp _ hmem
  refine ⟨c, fun z => ?_⟩
  have h1 := hc z
  have hker := Fraction.matrix_mulVec_kernel (fracEven w)
  rw [hk] at hker
  rw [hker] at h1
  simp only [dotProduct, Fin.sum_univ_two, siteVector, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_zero, add_zero, Int.cast_zero] at h1
  exact_mod_cast (by linarith : ((G (z + texV1Even (fracEven w)) : ℤ) : ℝ) = (G z : ℝ) + c)

/-- (R1, standard) The quarter turn of a plane field of the even standard tile odometer of `w` is a plane field of the odd
standard tile odometer of `swapW w`. -/
theorem standard_rotation (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f)
    (w : Word) (G : Field) (hG : ∃ c : ℤ, ∀ x ∈ (↑(Standard.evenTile w) : Set Site), G x = (f w).tEven.val x + c)
    (hp : SatisfiesPeriodicity (fracEven w) G) (hg : HasQuadraticGrowth G (fracEven w).matrix) :
    (∃ c : ℤ, ∀ x ∈ (↑(Standard.oddTile (Standard.swapW w)) : Set Site),
        Induction.quarterTurnField G x = (f (Standard.swapW w)).tOdd.val x + c) ∧
      SatisfiesPeriodicity (fracOdd (Standard.swapW w)) (Induction.quarterTurnField G) ∧
      HasQuadraticGrowth (Induction.quarterTurnField G) (fracOdd (Standard.swapW w)).matrix := by
  have hrot := fracOdd_swapW_rotate w
  have hodd := fracOdd_odd (Standard.swapW w)
  have hT := periodDenominator_ne w
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := hG
    obtain ⟨cU, hcU⟩ := kernel_shift w hp
    have hid := TileOdometerNormalization.identities_of_family JointFamilyPaper.paperJointData
      JointFamilyPaper.paper_S JointFamilyPaper.paper_altBase f hf w
    obtain ⟨-, -, -, -, -, ⟨-, -, -, hr⟩, -⟩ := hid
    have hr : ∀ x ∈ (f (Standard.swapW w)).tOdd.dom,
        mulI x + texV1Even (fracEven w) - ((0 : ℤ), (1 : ℤ)) ∈ (f w).tEven.dom ∧
          TileOdometerNormalization.atOrigin (f (Standard.swapW w)).tOdd x =
            TileOdometerNormalization.atOrigin (f w).tEven
              (mulI x + texV1Even (fracEven w) - ((0 : ℤ), (1 : ℤ))) - JointFamily.h0 x := hr
    obtain ⟨-, hdE, -, -⟩ := family_doms f hf w
    obtain ⟨hdO, -, -, -⟩ := family_doms f hf (Standard.swapW w)
    refine ⟨c - cU + (f w).tEven.val 0 - (f (Standard.swapW w)).tOdd.val 0, fun x hx => ?_⟩
    have hx' : x ∈ (f (Standard.swapW w)).tOdd.dom := by rw [hdO]; exact_mod_cast hx
    obtain ⟨hy, hat⟩ := hr x hx'
    have hy' : mulI x + texV1Even (fracEven w) - ((0 : ℤ), (1 : ℤ)) ∈ (↑(Standard.evenTile w) : Set Site) := by
      rw [← hdE]; exact_mod_cast hy
    have hz : ((-x.2, x.1 - 1) : Site) = mulI x - ((0 : ℤ), (1 : ℤ)) := by
      ext <;> simp [mulI]
    have hyz : mulI x + texV1Even (fracEven w) - ((0 : ℤ), (1 : ℤ)) =
        ((-x.2, x.1 - 1) : Site) + texV1Even (fracEven w) := by
      rw [hz]; abel
    rw [hyz] at hy' hat
    have hGy := hc _ hy'
    have hGk := hcU ((-x.2, x.1 - 1) : Site)
    rw [Induction.quarterTurnField_eq]
    simp only [TileOdometerNormalization.atOrigin, h0_eq] at hat
    simp only
    linarith
  · rw [← hrot] at hp
    exact Induction.satisfiesPeriodicity_quarterTurn hodd hT hp
  · rw [← hrot] at hg
    rw [Induction.quarterTurnField_eq]
    exact Induction.growth_of_affine_remainder hg Induction.harmonicGrid _ _ _ (Induction.growth_identity hodd hT)

/-- (R1, alternate) The rotated plane field of the even alternate tile odometer of `w` is a plane field of the odd
alternate tile odometer of `swapW w`. -/
theorem alternate_rotation (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f)
    (w : Word) (A : Field)
    (hA : ∃ c : ℤ, ∀ x ∈ (↑(SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w) : Set Site),
      A x = (f w).aEven.val x + c)
    (hp : SatisfiesPeriodicity (fracEven w) A) (hg : HasQuadraticGrowth A (fracEven w).matrix) :
    (∃ c : ℤ, ∀ x ∈ (↑(SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles (Standard.swapW w)) : Set Site),
        A (mulI x + (JointFamily.altCf w false).1) + Induction.harmonicGrid x +
            dotS (JointFamily.altCf w false).2 x =
          (f (Standard.swapW w)).aOdd.val x + c) ∧
      SatisfiesPeriodicity (fracOdd (Standard.swapW w))
        (fun x => A (mulI x + (JointFamily.altCf w false).1) + Induction.harmonicGrid x +
          dotS (JointFamily.altCf w false).2 x) ∧
      HasQuadraticGrowth
        (fun x => A (mulI x + (JointFamily.altCf w false).1) + Induction.harmonicGrid x +
          dotS (JointFamily.altCf w false).2 x)
        (fracOdd (Standard.swapW w)).matrix := by
  have hrot := fracOdd_swapW_rotate w
  have hodd := fracOdd_odd (Standard.swapW w)
  have hT := periodDenominator_ne w
  set a := (JointFamily.altCf w false).1 with ha
  set γ := (JointFamily.altCf w false).2 with hγ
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
    obtain ⟨-, -, -, -, -, -, -, -, hr⟩ := hid
    obtain ⟨c₀, hr⟩ := hr
    obtain ⟨-, -, -, hdE⟩ := family_doms f hf w
    obtain ⟨-, -, hdO, -⟩ := family_doms f hf (Standard.swapW w)
    refine ⟨c + (f w).aEven.val 0 - c₀ - (f (Standard.swapW w)).aOdd.val 0, fun x hx => ?_⟩
    have hx' : x ∈ (f (Standard.swapW w)).aOdd.dom := by rw [hdO]; exact_mod_cast hx
    obtain ⟨hy, hat⟩ := hr x hx'
    have hy' : mulI x + a ∈ (↑(SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w) : Set Site) := by
      rw [← hdE]; exact_mod_cast hy
    have hAy := hc _ hy'
    simp only [TileOdometerNormalization.atOrigin, h0_eq] at hat
    linarith
  · rw [hform]
    have hp' : SatisfiesPeriodicity (fracOdd (Standard.swapW w)).rotate A := by rw [hrot]; exact hp
    have h1 := Induction.satisfiesPeriodicity_quarterTurn hodd hT
      (satisfiesPeriodicity_translate hp' (a + ((0 : ℤ), (1 : ℤ))))
    exact satisfiesPeriodicity_add_linear h1 γ
  · rw [hform]
    have hg' : HasQuadraticGrowth A (fracOdd (Standard.swapW w)).rotate.matrix := by rw [hrot]; exact hg
    have h1 := hasQuadraticGrowth_translate hg' (a + ((0 : ℤ), (1 : ℤ)))
    have h2 := Induction.growth_of_affine_remainder (Mf := (fracOdd (Standard.swapW w)).matrix) h1 (fun x => Induction.harmonicGrid x + dotS γ x)
      (((fracOdd (Standard.swapW w)).den + (fracOdd (Standard.swapW w)).num : ℝ) ^ 2 /
          (2 * ((fracOdd (Standard.swapW w)).periodDenominator : ℝ)) + γ.1)
      (((fracOdd (Standard.swapW w)).den * (fracOdd (Standard.swapW w)).num : ℝ) /
          ((fracOdd (Standard.swapW w)).periodDenominator : ℝ) - γ.2)
      (((fracOdd (Standard.swapW w)).den + (fracOdd (Standard.swapW w)).num : ℝ) ^ 2 /
          (4 * ((fracOdd (Standard.swapW w)).periodDenominator : ℝ)))
      (fun x => by
        have := Induction.growth_identity hodd hT x
        simp only [dotS]
        push_cast
        linarith)
    convert h2 using 1
    funext x
    rw [Induction.quarterTurnField_eq]
    ring

end FLatticePaper.Section9
