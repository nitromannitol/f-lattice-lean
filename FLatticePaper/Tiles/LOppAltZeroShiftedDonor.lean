import FLatticePaper.Tiles.LOppAltZeroDonorBandBound

/-! # The reflected donor on the shifted alternate band

The shifted band preserves site parity and moves the transverse determinant
in the favorable direction. -/

namespace FLatticePaper.Tiles.LOppAltZeroShiftedDonor

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open TileStepAssembly
open Standard StandardClause JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict
open LCorrecProps CorrectedCellsBands

/-- A translation by an even site preserves band parity. -/
theorem oddSite_sub_even (x g : Site) (hg : EvenSite g) :
    oddSite (x - g) = oddSite x := by
  unfold EvenSite at hg
  have he : (x.1 - g.1 + (x.2 - g.2)) % 2 = (x.1 + x.2) % 2 := by omega
  simp only [oddSite, Prod.fst_sub, Prod.snd_sub, he]

/-- The displacement of the second alternate band is an even site. -/
theorem shifted_gap_even (v : Word) : EvenSite (vP2 v + vQ1 v) := by
  have hb := (LOppAltZeroAffine.period_vectors_even v).2.1
  have ha := (LOppAltZeroAffine.period_vectors_even v).2.2.1
  unfold EvenSite at hb ha ⊢
  simp only [Prod.fst_add, Prod.snd_add]
  omega

/-- In the reflected phase, the displacement of the second alternate
band has nonnegative transverse determinant against the even register. -/
theorem shifted_gap_transverse (v : Word) (hv : ¬ IsBase v)
    (hphase : W1Odd (v ++ [Digit.one]) = true) :
    0 ≤ CorrectedCellsBands.cross (vP2 v + vQ1 v) (vQ2 (v ++ [Digit.one])) := by
  let p := (parentsAt v).odd
  let q := (parentsAt v).even
  have hp := SiteScope.proper_of_not_base v hv
  change 0 < p.num ∧ p.num < p.den ∧ 0 < q.num ∧ q.num < q.den at hp
  have hvo : W1Odd v = false := by
    have h := ConnectedAltL.W1Odd_snoc_one v
    rw [hphase] at h
    cases ho : W1Odd v <;> simp [ho] at h ⊢
  have hdet : p.num * q.den - q.num * p.den = -1 := by
    have h := AltParentSharedSites.phase_at v
    simp [hvo, Fraction.det] at h
    dsimp [p, q]
    nlinarith only [h]
  have h₁ : 0 ≤ (q.den - 1) * (2 * p.den + q.den + 2 * p.num + q.num) :=
    mul_nonneg (by omega) (by omega)
  have h₂ : 0 ≤ q.num * (2 * p.den + q.den - 2 * p.num - q.num) :=
    mul_nonneg (by omega) (by omega)
  have h₃ : 2 ≤ 2 * p.den + q.den + 2 * p.num + q.num := by omega
  simp only [vP2, vQ1, vQ2, parentsAt_append_singleton, Parents.step, Parents.current,
    Parents.combine, texV2, texV1Even, CorrectedCellsBands.cross,
    Prod.fst_add, Prod.snd_add, one_mul]
  dsimp [p, q] at hdet h₁ h₂ h₃
  nlinarith only [hdet, h₁, h₂, h₃]

/-- The even displacement transfers the lower bound from the unshifted
band to the shifted band, without changing the site's allowance. -/
theorem shifted_lower_bound (v : Word) (hv : ¬ IsBase v)
    (hphase : W1Odd (v ++ [Digit.one]) = true) (x : Site)
    (hx : Band (vQ1 (v ++ [Digit.one])) (vP2 (v ++ [Digit.one])) 0 0
      (x - (vP2 v + vQ1 v))) :
    let u := v ++ [Digit.one]
    let t := texV2 (fracEven v)
    (allowances (vQ1 u) t (oddSite x)).2.2.1 ≤
      CorrectedCellsBands.cross (x + vP2 u) t := by
  let u := v ++ [Digit.one]
  let g := vP2 v + vQ1 v
  let t := texV2 (fracEven v)
  have hr : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hq : (parentsAt u).even = fracEven v :=
    (WeakStepAssembly.regsAt_parents u).2 v (by rw [hr])
  have ht : vQ2 u = t := by simp [vQ2, t, hq]
  have hg := shifted_gap_transverse v hv hphase
  rw [ht] at hg
  have hpar : oddSite (x - g) = oddSite x :=
    oddSite_sub_even x g (shifted_gap_even v)
  have hlo := LOppAltZeroDonorBandBound.exit_one_unshifted_lower_bound v hv hphase (x - g) hx
  change (allowances (vQ1 u) t (oddSite (x - g))).2.2.1 ≤
    CorrectedCellsBands.cross (x - g + vP2 u) t at hlo
  rw [hpar] at hlo
  have hcross : CorrectedCellsBands.cross (x - g + vP2 u) t =
      CorrectedCellsBands.cross (x + vP2 u) t - CorrectedCellsBands.cross g t := by
    simp [CorrectedCellsBands.cross]
    all_goals ring
  rw [hcross] at hlo
  linarith only [hlo, hg]


/-- For the actual even register, the lower transverse inequality turns
a first-axis overlap into membership at the untranslated point. -/
theorem donor_period_of_lower (v : Word) (x : Site)
    (hy : x + vP2 (v ++ [Digit.one]) + vQ1 (v ++ [Digit.one]) ∈ evenTile v)
    (hlow : let u := v ++ [Digit.one]
      let t := texV2 (fracEven v)
      (allowances (vQ1 u) t (oddSite x)).2.2.1 ≤
        CorrectedCellsBands.cross (x + vP2 u) t) :
    x + vP2 (v ++ [Digit.one]) ∈ evenTile v := by
  let u := v ++ [Digit.one]
  let a := vQ1 u
  let b := vP2 u
  let t := texV2 (fracEven v)
  let z := x + b + a
  have hr : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hq : (parentsAt u).even = fracEven v :=
    (WeakStepAssembly.regsAt_parents u).2 v (by rw [hr])
  have ha : a = texV1Even (fracEven v) := by simp [a, vQ1, hq]
  have he : EvenSite a := (LOppAltZeroAffine.period_vectors_even u).2.2.1
  have hb : EvenSite b := (LOppAltZeroAffine.period_vectors_even u).2.1
  have hpar : oddSite z = oddSite x := by
    have hea := he
    have heb := hb
    unfold EvenSite at hea heb
    have hmod : (z.1 + z.2) % 2 = (x.1 + x.2) % 2 := by
      change (x.1 + b.1 + a.1 + (x.2 + b.2 + a.2)) % 2 = (x.1 + x.2) % 2
      omega
    simp only [oddSite, hmod]
  have harea : 0 ≤ CorrectedCellsBands.cross a t := by
    have h := LOppAltZeroProjection.even_axes_cross_pos v
    rw [← ha] at h
    exact h.le
  have hz : Band a t 0 0 z := by
    have h := (CorrectedCellsBands.even_band v z).1 hy
    change Band (texV1Even (fracEven v)) t 0 0 z at h
    rwa [← ha] at h
  have hsub : z - a = x + b := by dsimp [z]; abel
  have hlow' : (allowances a t (oddSite z)).2.2.1 ≤
      CorrectedCellsBands.cross (z - a) t := by
    rw [hpar, hsub]
    exact hlow
  have h := LOppAltZeroDonorBandBound.band_sub_first_of_lower a t z he harea hz hlow'
  rw [hsub, ha] at h
  exact (CorrectedCellsBands.even_band v (x + b)).2 h

/-- Both alternate bands satisfy the reflected donor-period inclusion. -/
theorem reflected_donor_period (v : Word) (hv : ¬ IsBase v)
    (hphase : W1Odd (v ++ [Digit.one]) = true) (x : Site)
    (hx : x ∈ altOddT v)
    (hy : x + vP2 (v ++ [Digit.one]) + vQ1 (v ++ [Digit.one]) ∈ evenTile v) :
    x + vP2 (v ++ [Digit.one]) ∈ evenTile v := by
  let u := v ++ [Digit.one]
  let g := vP2 v + vQ1 v
  have hprev : W1Odd v = false := by
    have h := ConnectedAltL.W1Odd_snoc_one v
    rw [hphase] at h
    cases hp : W1Odd v <;> simp [hp] at h ⊢
  have haxes := AltParentSharedSites.axes_at v true
  have ha : vP1 v + vQ1 v = vQ1 u := by
    simpa [u, CorrectedPlacementFrames.exit] using haxes.2.2.1.symm
  have hb : vP2 v + vQ2 v = vP2 u := by
    simpa [u, CorrectedPlacementFrames.exit] using haxes.2.1.symm
  have mixed := CorrectedAlternateRecursion.all_words CorrectedAlternateFirstExits.first
    MixedOrientedCoverage.mixed v hv false
  have hpoly := mixed x
  change x ∈ altOddT v ↔
    Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0 x ∨
      Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0
        (x - (vP2 v + (-(parentsAt v).odd.det (parentsAt v).even) • vQ1 v)) at hpoly
  rw [AltParentSharedSites.phase_at v] at hpoly
  have hcover : Band (vQ1 u) (vP2 u) 0 0 x ∨ Band (vQ1 u) (vP2 u) 0 0 (x - g) := by
    have h := hpoly.1 hx
    simpa [hprev, ha, hb, g] using h
  rcases hcover with hunshifted | hshifted
  · exact LOppAltZeroDonorBandBound.exit_one_unshifted_donor_period v hv hphase x hunshifted hy
  · exact donor_period_of_lower v x hy (shifted_lower_bound v hv hphase x hshifted)

/-- Every actual added-head overlap in the reflected phase is read on the
bottom edge of the rotated odd donor. -/
theorem reflected_donor_edge (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hphase : W1Odd (v ++ [Digit.one]) = true) (x : Site) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true 1
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let y := x + LOppAltZeroRegister.rowOneChartOffset u v
    let z := mulI x + LOppAltZeroHeadTrace.oppositeOrigin u
    (tEP D f u)[4]? = some (LOppAltZeroRegister.rowOne f u v) ∧
      (aEP D f w)[2]? = some P ∧
      (z ∈ H.placed → z ∈ Q.placed →
        y ∈ (f (swapW v)).tOdd.dom ∧
          MixedCompatEdges.edge (SiteStrings.hWordOf (swapW v) false)
            (SiteStrings.hWordOf (swapW (swapW v)) true)
            (texV1Odd (fracOdd (swapW v))) (texV2 (fracOdd (swapW v))) .hPlus y) := by
  let u := v ++ [Digit.one]
  let H := CorrectedHeadHeights.head D f u true true 1
  let z := mulI x + LOppAltZeroHeadTrace.oppositeOrigin u
  have hedge := LOppAltZeroFirstPeriodBands.donor_edge_of_head_local_period D hS f v hv hg x
  refine ⟨hedge.1, hedge.2.1, ?_⟩
  intro hH hQ
  have hover := (LOppAltZeroFirstPeriodBands.actual_overlap_iff_head_local D hS hB f v hg z).1 ⟨hH, hQ⟩
  have hrow : z - H.off + vP2 u + vQ1 u ∈ evenTile v := by
    simpa only [hphase, if_true] using hover.2
  have hperiod := reflected_donor_period v hv hphase (z - H.off) hover.1 hrow
  have he := hedge.2.2 hQ hperiod
  simpa only [hphase, if_true] using he


/-- The displacement of the second alternate band in the direct phase
also preserves the site parity. -/
theorem direct_gap_even (v : Word) : EvenSite (vP2 v - vQ1 v) := by
  have hb := (LOppAltZeroAffine.period_vectors_even v).2.1
  have ha := (LOppAltZeroAffine.period_vectors_even v).2.2.1
  unfold EvenSite at hb ha ⊢
  simp only [Prod.fst_sub, Prod.snd_sub]
  omega

/-- The direct-phase displacement has nonpositive transverse determinant
against the even register. -/
theorem direct_gap_transverse (v : Word) (hv : ¬ IsBase v)
    (hphase : W1Odd (v ++ [Digit.one]) = false) :
    CorrectedCellsBands.cross (vP2 v - vQ1 v) (vQ2 (v ++ [Digit.one])) ≤ 0 := by
  let p := (parentsAt v).odd
  let q := (parentsAt v).even
  have hp := SiteScope.proper_of_not_base v hv
  change 0 < p.num ∧ p.num < p.den ∧ 0 < q.num ∧ q.num < q.den at hp
  have hvo : W1Odd v = true := by
    have h := ConnectedAltL.W1Odd_snoc_one v
    rw [hphase] at h
    cases ho : W1Odd v <;> simp [ho] at h ⊢
  have hdet : p.num * q.den - q.num * p.den = 1 := by
    have h := AltParentSharedSites.phase_at v
    simp [hvo, Fraction.det] at h
    dsimp [p, q]
    nlinarith only [h]
  have h₁ : 0 ≤ (q.den - 1) * (2 * p.den + q.den + 2 * p.num + q.num) :=
    mul_nonneg (by omega) (by omega)
  have h₂ : 0 ≤ q.num * (2 * p.den + q.den - 2 * p.num - q.num) :=
    mul_nonneg (by omega) (by omega)
  have h₃ : 2 ≤ 2 * p.den + q.den + 2 * p.num + q.num := by omega
  simp only [vP2, vQ1, vQ2, parentsAt_append_singleton, Parents.step, Parents.current,
    Parents.combine, texV2, texV1Even, CorrectedCellsBands.cross,
    Prod.fst_sub, Prod.snd_sub, one_mul]
  dsimp [p, q] at hdet h₁ h₂ h₃
  nlinarith only [hdet, h₁, h₂, h₃]

/-- A direct-phase upper bound on a shifted point transfers to the actual
point with the same parity allowance. -/
theorem direct_shifted_upper_transfer (v : Word) (hv : ¬ IsBase v)
    (hphase : W1Odd (v ++ [Digit.one]) = false) (x : Site)
    (hupper : let u := v ++ [Digit.one]
      let g := vP2 v - vQ1 v
      let t := vQ2 u
      CorrectedCellsBands.cross (x - g + vP2 u) t ≤
        (allowances (vQ1 u) t (oddSite (x - g))).2.2.2) :
    let u := v ++ [Digit.one]
    let t := vQ2 u
    CorrectedCellsBands.cross (x + vP2 u) t ≤
      (allowances (vQ1 u) t (oddSite x)).2.2.2 := by
  let u := v ++ [Digit.one]
  let g := vP2 v - vQ1 v
  let t := vQ2 u
  have hg := direct_gap_transverse v hv hphase
  have hpar : oddSite (x - g) = oddSite x :=
    oddSite_sub_even x g (direct_gap_even v)
  change CorrectedCellsBands.cross (x - g + vP2 u) t ≤
    (allowances (vQ1 u) t (oddSite (x - g))).2.2.2 at hupper
  rw [hpar] at hupper
  have hcross : CorrectedCellsBands.cross (x - g + vP2 u) t =
      CorrectedCellsBands.cross (x + vP2 u) t - CorrectedCellsBands.cross g t := by
    simp [CorrectedCellsBands.cross]
    all_goals ring
  rw [hcross] at hupper
  linarith only [hupper, hg]

end FLatticePaper.Tiles.LOppAltZeroShiftedDonor
