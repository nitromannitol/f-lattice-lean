import FLatticePaper.Section9.Target
import FLatticePaper.Section9.RotationEven
import FLatticePaper.Section9.Criterion
import FLatticePaper.Construction.StaircaseLaplacian
import FLatticePaper.Construction.LadderLaplacian
import FLatticePaper.Construction.AlternateStaircaseLaplacian
import FLatticePaper.Construction.AlternateLadderLaplacian
import FLatticePaper.Construction.StaircaseRank
import FLatticePaper.Construction.AlternateStaircaseRank
import FLatticePaper.Construction.LadderRank
import FLatticePaper.Construction.AlternateLadderRank

/-! # The per-word target at the base words

The quarter turn and the rotation carry the criterion (9.1) (binary heights, no forbidden finite set) from a plane field to
its rotated plane field. At the base words `3^k` the four tile odometers have plane fields from the unique extensions of the
reciprocal base cases (the staircase and the doubled staircase, standard and alternate), whose heights are binary and which
are recurrent; the odometers of `2^k` and of the empty word follow by the transfers. -/

namespace FLatticePaper.Section9

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles FLatticePaper.Tiles.StandardClause
  FLatticePaper.Tiles.CommonExtFamily FLatticePaper.Tiles.SiteStrings

/-! ### The rotation transfers -/

private theorem harmonic_zero : Harmonic (fun _ : Site => (0 : ℤ)) := by
  intro z
  simp [laplacian]

private theorem binaryHeight_of_laplacian {G : Field} (h : ∀ x, laplacian G x = -1 ∨ laplacian G x = 0) :
    BinaryHeight G := by
  intro z
  unfold height
  rcases h z with h | h <;> omega

private theorem oddSite_offset : ¬ EvenSite ((0 : ℤ), (-1 : ℤ)) := by
  unfold EvenSite
  decide

private theorem mapSite_eq (c x : Site) : QuarterTurn.counterclockwise.mapSite c x = mulI x + c := rfl

/-- The rotated field `x ↦ A(ix + c) + h₀(x) + γ·x` keeps binary heights and the absence of forbidden sets when `c` is an
odd site. -/
private theorem rotAlt_criterion {A : Field} (c γ : Site) (hc : ¬ EvenSite c) (hb : BinaryHeight A)
    (hn : NoForbidden A) :
    BinaryHeight (fun x => A (mulI x + c) + Induction.harmonicGrid x + dotS γ x) ∧
      NoForbidden (fun x => A (mulI x + c) + Induction.harmonicGrid x + dotS γ x) := by
  have hharm : Harmonic (fun x => Induction.harmonicGrid x + dotS γ x) := by
    intro x
    have h1 := Induction.harmonicGrid_harmonic x
    have e1 : (incomingNeg x).1 + (incomingPos x).1 = 2 * x.1 := by
      by_cases he : EvenSite x
      · simp only [incomingNeg, incomingPos, if_pos he]; omega
      · simp only [incomingNeg, incomingPos, if_neg he]; omega
    have e2 : (incomingNeg x).2 + (incomingPos x).2 = 2 * x.2 := by
      by_cases he : EvenSite x
      · simp only [incomingNeg, incomingPos, if_pos he]; omega
      · simp only [incomingNeg, incomingPos, if_neg he]; omega
    unfold laplacian at h1 ⊢
    simp only [dotS]
    linear_combination h1 + γ.1 * e1 + γ.2 * e2
  have heq : (fun x => A (mulI x + c) + Induction.harmonicGrid x + dotS γ x) =
      fun y => A (QuarterTurn.counterclockwise.mapSite c y) +
        (fun x => Induction.harmonicGrid x + dotS γ x) y := by
    funext x
    show A (mulI x + c) + Induction.harmonicGrid x + dotS γ x =
      A (mulI x + c) + (Induction.harmonicGrid x + dotS γ x)
    ring
  rw [heq]
  exact ⟨BinaryHeight.quarterTurn hb QuarterTurn.counterclockwise c hc _ hharm,
    NoForbidden.quarterTurn hn QuarterTurn.counterclockwise c hc _ hharm⟩

/-- The offsets `(altCf w b).1` are odd sites. -/
private theorem altCf_fst_odd (w : Word) (b : Bool) : ¬ EvenSite (JointFamily.altCf w b).1 := by
  have hq : ((parentsAt w).even.num + (parentsAt w).even.den) % 2 = 0 := (parentsAt_valid w).even_parity
  unfold EvenSite
  cases b <;> cases h : JointFamily.W1Odd w <;>
    simp only [JointFamily.altCf, h, Bool.false_eq_true, if_false, if_true, JointFamily.vP1, JointFamily.vP2,
      JointFamily.vQ1, texV1Odd, texV1Even, texV2, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub, Prod.smul_fst, Prod.smul_snd] <;> omega

private theorem family_doms (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (w : Word) :
    (f w).tOdd.dom = Standard.oddTile w ∧ (f w).tEven.dom = Standard.evenTile w ∧
      (f w).aOdd.dom = SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w ∧
      (f w).aEven.dom = SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w := by
  obtain ⟨⟨-, -, hT, -⟩, -⟩ := hf w
  obtain ⟨-, -, -, -, -, -, -, -, hdo, hde, hdao, hdae⟩ := hT
  exact ⟨hdo, hde, hdao.trans (JointFamilyPaper.paper_altBdry w).1, hdae.trans (JointFamilyPaper.paper_altBdry w).2⟩

/-- The quarter turn carries the target of the odd standard tile odometer of `w` to the even standard tile odometer of
`swapW w`. -/
private theorem rpf_even_standard_of_swap (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (w w' : Word) (hw : Standard.swapW w = w')
    (h : RecurrentPlaneField (fracOdd w) (↑(Standard.oddTile w) : Set Site) (f w).tOdd) :
    RecurrentPlaneField (fracEven w') (↑(Standard.evenTile w') : Set Site) (f w').tEven := by
  subst hw
  obtain ⟨G, ⟨hc, hp, hg⟩, hb, hn⟩ := h
  exact ⟨Induction.quarterTurnField G, standard_rotation_odd f hf w G hc hp hg,
    BinaryHeight.quarterTurn hb QuarterTurn.counterclockwise (0, -1) oddSite_offset Induction.harmonicGrid
      Induction.harmonicGrid_harmonic,
    NoForbidden.quarterTurn hn QuarterTurn.counterclockwise (0, -1) oddSite_offset Induction.harmonicGrid
      Induction.harmonicGrid_harmonic⟩

/-- The quarter turn carries the target of the even standard tile odometer of `w` to the odd standard tile odometer of
`swapW w`. -/
private theorem rpf_odd_standard_of_swap (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (w w' : Word) (hw : Standard.swapW w = w')
    (h : RecurrentPlaneField (fracEven w) (↑(Standard.evenTile w) : Set Site) (f w).tEven) :
    RecurrentPlaneField (fracOdd w') (↑(Standard.oddTile w') : Set Site) (f w').tOdd := by
  subst hw
  obtain ⟨G, ⟨hc, hp, hg⟩, hb, hn⟩ := h
  exact ⟨Induction.quarterTurnField G, standard_rotation f hf w G hc hp hg,
    BinaryHeight.quarterTurn hb QuarterTurn.counterclockwise (0, -1) oddSite_offset Induction.harmonicGrid
      Induction.harmonicGrid_harmonic,
    NoForbidden.quarterTurn hn QuarterTurn.counterclockwise (0, -1) oddSite_offset Induction.harmonicGrid
      Induction.harmonicGrid_harmonic⟩

/-- The rotation carries the target of the odd alternate tile odometer of `w` to the even alternate tile odometer of
`swapW w`. -/
private theorem rpf_even_alternate_of_swap (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (w w' : Word) (hw : Standard.swapW w = w')
    (h : RecurrentPlaneField (fracOdd w) (↑(SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w) : Set Site)
      (f w).aOdd) :
    RecurrentPlaneField (fracEven w')
      (↑(SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w') : Set Site) (f w').aEven := by
  subst hw
  obtain ⟨A, ⟨hA, hp, hg⟩, hb, hn⟩ := h
  obtain ⟨h1, h2, h3⟩ := alternate_rotation_odd f hf w A hA hp hg
  obtain ⟨hb', hn'⟩ := rotAlt_criterion (JointFamily.altCf w true).1 (JointFamily.altCf w true).2
    (altCf_fst_odd w true) hb hn
  exact ⟨_, ⟨h1, h2, h3⟩, hb', hn'⟩

/-- The rotation carries the target of the even alternate tile odometer of any word to the odd alternate tile odometer of
`swapW w`. -/
private theorem rpf_odd_alternate_of_swap_any (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (w w' : Word) (hw : Standard.swapW w = w')
    (h : RecurrentPlaneField (fracEven w) (↑(SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w) : Set Site)
      (f w).aEven) :
    RecurrentPlaneField (fracOdd w')
      (↑(SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w') : Set Site) (f w').aOdd := by
  subst hw
  obtain ⟨A, ⟨hA, hp, hg⟩, hb, hn⟩ := h
  obtain ⟨h1, h2, h3⟩ := alternate_rotation f hf w A hA hp hg
  obtain ⟨hb', hn'⟩ := rotAlt_criterion (JointFamily.altCf w false).1 (JointFamily.altCf w false).2
    (altCf_fst_odd w false) hb hn
  exact ⟨_, ⟨h1, h2, h3⟩, hb', hn'⟩

/-- The quarter turn carries the target of the odd standard tile odometer of `w` to the even standard tile odometer of
`swapW w`. -/
theorem recurrentPlaneField_even_standard_of_swap (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (w : Word)
    (h : RecurrentPlaneField (fracOdd w) (↑(Standard.oddTile w) : Set Site) (f w).tOdd) :
    RecurrentPlaneField (fracEven (Standard.swapW w)) (↑(Standard.evenTile (Standard.swapW w)) : Set Site)
      (f (Standard.swapW w)).tEven :=
  rpf_even_standard_of_swap f hf w _ rfl h

/-- The rotation carries the target of the even alternate tile odometer of `w` to the odd alternate tile odometer of
`swapW w`. -/
theorem recurrentPlaneField_odd_alternate_of_swap (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (w : Word)
    (h : RecurrentPlaneField (fracEven w) (↑(SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w) : Set Site)
      (f w).aEven) :
    RecurrentPlaneField (fracOdd (Standard.swapW w))
      (↑(SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles (Standard.swapW w)) : Set Site)
      (f (Standard.swapW w)).aOdd := by
  obtain ⟨A, ⟨hA, hp, hg⟩, hb, hn⟩ := h
  obtain ⟨h1, h2, h3⟩ := alternate_rotation f hf w A hA hp hg
  obtain ⟨hb', hn'⟩ := rotAlt_criterion (JointFamily.altCf w false).1 (JointFamily.altCf w false).2
    (altCf_fst_odd w false) hb hn
  exact ⟨_, ⟨h1, h2, h3⟩, hb', hn'⟩

/-! ### The reciprocal base cases -/

/-- A unique-extension datum with binary heights: a field with the generator periods that takes the printed values on the tile,
has binary heights and no forbidden finite set. -/
private def BinaryBase (F : Fraction) (T : Set Site) (value : Site → ℤ) : Prop :=
  ∃ (G : Field) (c1 c2 : ℤ), (∀ x ∈ T, G x = value x) ∧ HasGeneratorPeriods F G c1 c2 ∧ BinaryHeight G ∧ NoForbidden G

private theorem rpf_of_binaryBase {F : Fraction} (hint : F.InUnitInterval) {Tt : Set Site} {value : Site → ℤ}
    (hU : BinaryBase F Tt value) (s : Site) (hs : EvenSite s) (T : Set Site) (O : PartialOdometer)
    (hT : ∀ x ∈ T, x + s ∈ Tt) (hv : ∀ x ∈ T, O.val x = value (x + s)) : RecurrentPlaneField F T O := by
  obtain ⟨G, c1, c2, hG, hgp, hb, hn⟩ := hU
  refine ⟨fun y => G (y + s), ⟨⟨0, fun x hx => ?_⟩,
    satisfiesPeriodicity_translate (satisfiesPeriodicity_of_generatorPeriods hint hgp) s,
    hasQuadraticGrowth_translate (generator_periods_growth hint hgp) s⟩, ?_, ?_⟩
  · show G (x + s) = O.val x + 0
    rw [hG _ (hT x hx), hv x hx, add_zero]
  · have := BinaryHeight.translate hb s hs (fun _ => 0) harmonic_zero
    simpa using this
  · have := NoForbidden.translate hn s hs (fun _ => 0) harmonic_zero
    simpa using this

private theorem binaryBase_stair (d : ℤ) (hd : 3 ≤ d ∧ d % 2 = 1) :
    BinaryBase ⟨1, d⟩ (paperStairTile d) (paperStairValue d) := by
  have hden : BaseMask.stairEven.Valid d := hd
  obtain ⟨G, hagree, hperiod, -⟩ := stairEven_exists_extension hden
  obtain ⟨_, _, _, hrank⟩ := stairEven_exists_burningRank hden hagree hperiod
  refine ⟨G, 0, stairEvenConstantV d, fun x hx => ?_, hperiod,
    binaryHeight_of_laplacian (stairEven_binary_laplacian hden hagree hperiod),
    noForbidden_of_recurrent hrank.superharmonic hrank.recurrent⟩
  have hx' := (mem_paperStairTile_iff d hd.1 x).1 hx
  have h1 : (BaseMask.stairEven.raw d).height ⟨x, hx'⟩ = G x + 0 := hagree ⟨x, hx'⟩
  have h2 := stairEven_height_paper d x hx'
  omega

private theorem binaryBase_stairAlt (d : ℤ) (hd : 3 ≤ d ∧ d % 2 = 1) :
    BinaryBase ⟨1, d⟩ (paperStairAltTile d) (paperStairAltValue d) := by
  have hden : BaseMask.stairEvenAlt.Valid d := hd
  obtain ⟨S, hagree, hperiod, -⟩ := stairEven_exists_extension hden
  obtain ⟨_, _, _, hrank⟩ := stairEvenAlt_exists_burningRank hden hagree hperiod
  have hagreeA := stairEvenAltField_agrees hden hagree hperiod
  refine ⟨stairEvenAltField d S, 0, stairEvenConstantV d - 1, fun x hx => ?_,
    stairEvenAltField_periods hperiod,
    binaryHeight_of_laplacian (stairEvenAlt_binary_laplacian hden hagree hperiod),
    noForbidden_of_recurrent hrank.superharmonic hrank.recurrent⟩
  have hx' := (mem_paperStairAltTile_iff d hd.1 x).1 hx
  have h1 : (BaseMask.stairEvenAlt.raw d).height ⟨x, hx'⟩ = stairEvenAltField d S x + 0 := hagreeA ⟨x, hx'⟩
  have h2 := stairEvenAlt_height_paper d x hx'
  omega

private theorem binaryBase_ladder (d : ℤ) (hd : 4 ≤ d ∧ d % 2 = 0) :
    BinaryBase ⟨1, d⟩ (paperLadderTile d) (paperLadderValue d) := by
  have hden : BaseMask.ladderOdd.Valid d := hd
  obtain ⟨G, hagree, hperiod, -⟩ := ladderOdd_exists_extension hden
  obtain ⟨_, _, _, hrank⟩ := ladderOdd_exists_burningRank hden hagree hperiod
  refine ⟨G, 0, stairEvenConstantV d, fun x hx => ?_, hperiod,
    binaryHeight_of_laplacian (ladderOdd_binary_laplacian hden hagree hperiod),
    noForbidden_of_recurrent hrank.superharmonic hrank.recurrent⟩
  have hx' := (mem_paperLadderTile_iff d hd.1 x).1 hx
  have h1 : (BaseMask.ladderOdd.raw d).height ⟨x, hx'⟩ = G x + 0 := hagree ⟨x, hx'⟩
  have h2 := ladderOdd_height_paper d x hx'
  omega

private theorem binaryBase_ladderAlt (d : ℤ) (hd : 4 ≤ d ∧ d % 2 = 0) :
    BinaryBase ⟨1, d⟩ (paperLadderAltTile d) (paperLadderAltValue d) := by
  have hden : BaseMask.ladderOddAlt.Valid d := hd
  obtain ⟨G, hagree, hperiod, -⟩ := ladderOddAlt_exists_extension hden
  obtain ⟨_, _, _, hrank⟩ := ladderOddAlt_exists_burningRank hden hagree hperiod
  refine ⟨G, -1, ladderOddAltConstantV d, fun x hx => ?_, hperiod,
    binaryHeight_of_laplacian (ladderOddAlt_binary_laplacian hden hagree hperiod),
    noForbidden_of_recurrent hrank.superharmonic hrank.recurrent⟩
  have hx' := (mem_paperLadderAltTile_iff d hd.1 x).1 hx
  have h1 : (BaseMask.ladderOddAlt.raw d).height ⟨x, hx'⟩ = G x + 0 := hagree ⟨x, hx'⟩
  have h2 := ladderOddAlt_height_paper d x hx'
  omega

/-! ### The base words `3^k` -/

private theorem fracEven_interval (w : Word) : (fracEven w).InUnitInterval :=
  (recursion_unique w).2.2.2.2.2.2.2.2.2

private theorem fracOdd_interval (w : Word) : (fracOdd w).InUnitInterval :=
  (recursion_unique w).2.2.2.2.2.2.2.2.1

private theorem isBase_threes (k : ℕ) : Standard.IsBase (List.replicate k Digit.three) :=
  Or.inr (Or.inl fun _ hd => List.eq_of_mem_replicate hd)

private theorem family_std_base_cond (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (w : Word) (hw : Standard.IsBase w) :
    SurgicalWeak.PaperBaseCond w (f w).tOdd (f w).tEven := by
  obtain ⟨⟨hW, -, hTP, -⟩, -⟩ := hf w
  have h := hW.2.2.1 hw
  have e := hTP.1 hw
  rw [e.1, e.2.1]
  exact h

private theorem family_alt_base_cond (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (w : Word) (hw : Standard.IsBase w) :
    SurgicalAlt.PaperAltBaseCond w (f w).aOdd (f w).aEven :=
  ConnectedL.base_alt_cond JointFamilyPaper.paperJointData JointFamilyPaper.paper_altBase f w (hf w).1 hw

/-- The even standard tile odometer of `3^k` is the printed staircase. -/
private theorem rpf_even_standard_threes (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (k : ℕ) :
    RecurrentPlaneField (fracEven (List.replicate k Digit.three))
      (↑(Standard.evenTile (List.replicate k Digit.three)) : Set Site) (f (List.replicate k Digit.three)).tEven := by
  have hbase := family_std_base_cond f hf _ (isBase_threes k)
  obtain ⟨-, hdE, -, -⟩ := family_doms f hf (List.replicate k Digit.three)
  have hc : (f (List.replicate k Digit.three)).tEven.dom = Standard.stairF (2 * (k : ℤ) + 3) ∧
      ∀ x ∈ (f (List.replicate k Digit.three)).tEven.dom,
        (f (List.replicate k Digit.three)).tEven.val x = paperStairValue (2 * (k : ℤ) + 3) x := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain ⟨-, -, hd, hv⟩ := hbase.1 rfl
      exact ⟨by simpa using hd, fun x hx => by simpa using hv x hx⟩
    · obtain ⟨-, -, hd, hv⟩ := hbase.2.1 k hk rfl
      exact ⟨hd, hv⟩
  have e : fracEven (List.replicate k Digit.three) = ⟨1, 2 * (k : ℤ) + 3⟩ := (baseChildren_threes k).1
  have hint := fracEven_interval (List.replicate k Digit.three)
  rw [e] at hint ⊢
  refine rpf_of_binaryBase hint (binaryBase_stair _ ⟨by omega, by omega⟩) 0 (by decide) _ _
    (fun x hx => ?_) (fun x hx => ?_)
  · have hx' : x ∈ (f (List.replicate k Digit.three)).tEven.dom := by
      rw [hdE]; exact_mod_cast hx
    rw [add_zero]
    exact (Standard.mem_stairF_iff_paper (by omega) x).1 (hc.1 ▸ hx')
  · have hx' : x ∈ (f (List.replicate k Digit.three)).tEven.dom := by
      rw [hdE]; exact_mod_cast hx
    rw [add_zero]
    exact hc.2 x hx'

/-- The odd standard tile odometer of `3^k`, `k ≥ 1`, is the printed doubled staircase. -/
private theorem rpf_odd_standard_threes_pos (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (k : ℕ) (hk : 1 ≤ k) :
    RecurrentPlaneField (fracOdd (List.replicate k Digit.three))
      (↑(Standard.oddTile (List.replicate k Digit.three)) : Set Site) (f (List.replicate k Digit.three)).tOdd := by
  have hbase := family_std_base_cond f hf _ (isBase_threes k)
  obtain ⟨hdO, -, -, -⟩ := family_doms f hf (List.replicate k Digit.three)
  obtain ⟨hd, hv, -, -⟩ := hbase.2.1 k hk rfl
  have e : fracOdd (List.replicate k Digit.three) = ⟨1, 2 * (k : ℤ) + 2⟩ := (baseChildren_threes k).2
  have hint := fracOdd_interval (List.replicate k Digit.three)
  rw [e] at hint ⊢
  refine rpf_of_binaryBase hint (binaryBase_ladder _ ⟨by omega, by omega⟩) 0 (by decide) _ _
    (fun x hx => ?_) (fun x hx => ?_)
  · have hx' : x ∈ (f (List.replicate k Digit.three)).tOdd.dom := by
      rw [hdO]; exact_mod_cast hx
    rw [add_zero]
    exact (Standard.mem_ladderF_iff_paper (by omega) x).1 (hd ▸ hx')
  · have hx' : x ∈ (f (List.replicate k Digit.three)).tOdd.dom := by
      rw [hdO]; exact_mod_cast hx
    rw [add_zero]
    exact hv x hx'

/-- The even alternate tile odometer of `3^k` is the printed alternate staircase. -/
private theorem rpf_even_alternate_threes (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (k : ℕ) :
    RecurrentPlaneField (fracEven (List.replicate k Digit.three))
      (↑(SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles (List.replicate k Digit.three)) : Set Site)
      (f (List.replicate k Digit.three)).aEven := by
  have hbase := family_alt_base_cond f hf _ (isBase_threes k)
  obtain ⟨-, -, -, hdE⟩ := family_doms f hf (List.replicate k Digit.three)
  have hc : (∀ x : Site, x ∈ (f (List.replicate k Digit.three)).aEven.dom ↔
        x ∈ paperStairAltTile (2 * (k : ℤ) + 3)) ∧
      ∀ x ∈ (f (List.replicate k Digit.three)).aEven.dom,
        (f (List.replicate k Digit.three)).aEven.val x = paperStairAltValue (2 * (k : ℤ) + 3) x := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain ⟨-, -, hd, hv⟩ := hbase.1 rfl
      exact ⟨fun x => by simpa using hd x, fun x hx => by simpa using hv x hx⟩
    · obtain ⟨-, -, hd, hv⟩ := hbase.2.1 k hk rfl
      exact ⟨hd, hv⟩
  have e : fracEven (List.replicate k Digit.three) = ⟨1, 2 * (k : ℤ) + 3⟩ := (baseChildren_threes k).1
  have hint := fracEven_interval (List.replicate k Digit.three)
  rw [e] at hint ⊢
  refine rpf_of_binaryBase hint (binaryBase_stairAlt _ ⟨by omega, by omega⟩) 0 (by decide) _ _
    (fun x hx => ?_) (fun x hx => ?_)
  · have hx' : x ∈ (f (List.replicate k Digit.three)).aEven.dom := by
      rw [hdE]; exact_mod_cast hx
    rw [add_zero]
    exact (hc.1 x).1 hx'
  · have hx' : x ∈ (f (List.replicate k Digit.three)).aEven.dom := by
      rw [hdE]; exact_mod_cast hx
    rw [add_zero]
    exact hc.2 x hx'

/-- The odd alternate tile odometer of `3^k`, `k ≥ 1`, is the printed alternate doubled staircase. -/
private theorem rpf_odd_alternate_threes_pos (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (k : ℕ) (hk : 1 ≤ k) :
    RecurrentPlaneField (fracOdd (List.replicate k Digit.three))
      (↑(SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles (List.replicate k Digit.three)) : Set Site)
      (f (List.replicate k Digit.three)).aOdd := by
  have hbase := family_alt_base_cond f hf _ (isBase_threes k)
  obtain ⟨-, -, hdO, -⟩ := family_doms f hf (List.replicate k Digit.three)
  obtain ⟨hd, hv, -, -⟩ := hbase.2.1 k hk rfl
  have e : fracOdd (List.replicate k Digit.three) = ⟨1, 2 * (k : ℤ) + 2⟩ := (baseChildren_threes k).2
  have hint := fracOdd_interval (List.replicate k Digit.three)
  rw [e] at hint ⊢
  refine rpf_of_binaryBase hint (binaryBase_ladderAlt _ ⟨by omega, by omega⟩) (-((1 : ℤ), (1 : ℤ)))
    (by unfold EvenSite; decide) _ _ (fun x hx => ?_) (fun x hx => ?_)
  · have hx' : x ∈ (f (List.replicate k Digit.three)).aOdd.dom := by
      rw [hdO]; exact_mod_cast hx
    rw [← sub_eq_add_neg]
    exact (hd x).1 hx'
  · have hx' : x ∈ (f (List.replicate k Digit.three)).aOdd.dom := by
      rw [hdO]; exact_mod_cast hx
    rw [← sub_eq_add_neg]
    exact hv x hx'

/-- The per-word target at the words `3^k`. -/
private theorem wordTarget_threes (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (k : ℕ) :
    WordTarget f (List.replicate k Digit.three) := by
  have hE := rpf_even_standard_threes f hf k
  have hA := rpf_even_alternate_threes f hf k
  refine ⟨?_, hE, ?_, hA⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact rpf_odd_standard_of_swap f hf _ _ rfl hE
    · exact rpf_odd_standard_threes_pos f hf k hk
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact rpf_odd_alternate_of_swap_any f hf _ _ rfl hA
    · exact rpf_odd_alternate_threes_pos f hf k hk

/-- The per-word target at the words `2^k`, from that of `3^k` by the rotations. -/
private theorem wordTarget_twos (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (k : ℕ) :
    WordTarget f (List.replicate k Digit.two) := by
  obtain ⟨hOS, hES, hOA, hEA⟩ := wordTarget_threes f hf k
  have hsw : Standard.swapW (List.replicate k Digit.three) = List.replicate k Digit.two :=
    AltRotStep.swapW_replicate_three k
  exact ⟨rpf_odd_standard_of_swap f hf _ _ hsw hES, rpf_even_standard_of_swap f hf _ _ hsw hOS,
    rpf_odd_alternate_of_swap_any f hf _ _ hsw hEA, rpf_even_alternate_of_swap f hf _ _ hsw hOA⟩

/-- The per-word target at a base word. -/
theorem wordTarget_base (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (w : Word) (hw : Standard.IsBase w) :
    WordTarget f w := by
  rcases hw with h0 | h3 | h2
  · subst h0
    exact wordTarget_threes f hf 0
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, w = List.replicate n Digit.three :=
      ⟨w.length, List.eq_replicate_iff.2 ⟨rfl, h3⟩⟩
    exact wordTarget_threes f hf n
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, w = List.replicate n Digit.two :=
      ⟨w.length, List.eq_replicate_iff.2 ⟨rfl, h2⟩⟩
    exact wordTarget_twos f hf n

end FLatticePaper.Section9
