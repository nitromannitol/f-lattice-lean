import FLatticePaper.Tiles.LOppAltZeroEntryTwoContact

/-! # The unshifted entry-two overlap at an exit by one

The transverse determinant separates the shifted alternate band from the
ordinary odd-register copy. -/

namespace FLatticePaper.Tiles.LOppAltZeroEntryTwoUnshifted

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly LCorrecProps CorrectedCellsBands CorrectedHeadHeights
open FLatticePaper.Tiles.SiteStrings (vWordOf)
open LOppAltZeroEntryTwoContact LOppAltZeroOddBandProjection

/-- A determinant band has the common transverse interval determined by
its second axis and the site's parity. -/
theorem transverse_interval (a : Site) (n m : ℤ) (z : Site)
    (hz : Band a (n - m, n + m) 0 0 z) :
    transverseCost n m (oddSite z) ≤ CorrectedCellsBands.cross z (n - m, n + m) ∧
      CorrectedCellsBands.cross z (n - m, n + m) ≤
        CorrectedCellsBands.cross a (n - m, n + m) + 2 * n - transverseCost n m (oddSite z) := by
  have hlo := hz.2.2.1
  have hhi := hz.2.2.2
  simp only [Nat.cast_zero, zero_mul, add_zero] at hhi
  rw [transverse_allowance_eq a n m (oddSite z)] at hlo
  have hcost := transverse_upper_first_cost a n m (oddSite z)
  exact ⟨hlo, by linarith only [hhi, hcost]⟩

/-- The preceding even first axis is wider in the odd transverse direction
than the allowed overlap of two first-period bands. -/
theorem transverse_gap (l k n m : ℤ) (hl : 3 ≤ l) (hk : 0 ≤ k)
    (hn : 0 < n) (hnm : n < m) (o : Bool) :
    2 * n - 2 * transverseCost n m o <
      CorrectedCellsBands.cross ((l, k) : Site) (n - m, n + m) := by
  have hwidth : 2 * n - 2 * transverseCost n m o ≤ 2 * m := by
    cases o <;> simp [transverseCost] <;> (try split_ifs) <;> omega
  have h₁ : 0 ≤ (l - 3) * (m + n) := mul_nonneg (by omega) (by omega)
  have h₂ : 0 ≤ k * (m - n) := mul_nonneg hk (by omega)
  simp only [CorrectedCellsBands.cross]
  nlinarith only [hwidth, h₁, h₂, hn, hnm]

/-- At a nonbase exit the old even axis supplies the strict transverse
gap for either parity. -/
theorem exit_transverse_gap (v : Word) (hv : ¬ IsBase v) (o : Bool) :
    let u := v ++ [Digit.one]
    2 * (fracOdd v).num - 2 * transverseCost (fracOdd v).num (fracOdd v).den o <
      CorrectedCellsBands.cross (vQ1 v) (vP2 u) := by
  let u := v ++ [Digit.one]
  have hproper := SiteScope.proper_of_not_base v hv
  have hden := LOppAltZeroMargin.nonbase_denominator_bounds v hv
  have hodd := SiteHullOdd.curO_pos_lt v
  change 0 < (fracOdd v).num ∧ (fracOdd v).num < (fracOdd v).den at hodd
  have h := transverse_gap (parentsAt v).even.den (parentsAt v).even.num
    (fracOdd v).num (fracOdd v).den (by omega) (by omega) hodd.1 hodd.2 o
  have hB : vP2 u = texV2 (fracOdd v) :=
    (LOppAltZeroHeadSupport.head_transverse_period v).symm
  change 2 * (fracOdd v).num - 2 * transverseCost (fracOdd v).num (fracOdd v).den o <
    CorrectedCellsBands.cross (vQ1 v) (vP2 u)
  rw [hB]
  simpa only [vQ1, texV1Even, texV2] using h

/-- The phase-dependent shifted alternate coordinate is a first-odd-axis
translate with an additional old-even-axis shift in the reflected phase. -/
theorem shifted_frame (v : Word) :
    let u := v ++ [Digit.one]
    entryTwoHeadDisplacement v - alternateBandShift v =
      if W1Odd v then vP1 u else -vP1 u - vQ1 v := by
  let u := v ++ [Digit.one]
  have hphase := ConnectedAltL.W1Odd_snoc_one v
  cases hp : W1Odd v <;> apply Prod.ext
  all_goals (simp [entryTwoHeadDisplacement, alternateBandShift, hphase, hp,
    vP1, vP2, vQ1, vQ2, parentsAt_append_singleton, Parents.step,
    Parents.current, Parents.combine, texV1Odd, texV1Even, texV2]; ring)

/-- In the reflected phase the shifted alternate band is separated from
the ordinary odd band. -/
theorem reflected_shifted_disjoint (v : Word) (hv : ¬ IsBase v) (y : Site)
    (hy : y ∈ oddTile v)
    (hs : Band (vQ1 (v ++ [Digit.one])) (vP2 (v ++ [Digit.one])) 0 0
      (y - vP1 (v ++ [Digit.one]) - vQ1 v)) : False := by
  let u := v ++ [Digit.one]
  let A := vP1 u
  let B := vP2 u
  let U := vQ1 v
  let W := vQ1 u
  let n := (fracOdd v).num
  let m := (fracOdd v).den
  have hA : A = texV1Odd (fracOdd v) := (LOppAltZeroHeadSupport.head_first_period v).symm
  have hB : B = texV2 (fracOdd v) := (LOppAltZeroHeadSupport.head_transverse_period v).symm
  have hB' : B = ((n - m, n + m) : Site) := hB
  have hpar : EvenSite (A + U) :=
    evenSite_add (LOppAltZeroAffine.period_vectors_even u).1 (LOppAltZeroAffine.period_vectors_even v).2.2.1
  have hp : oddSite (y - A - U) = oddSite y := by
    have h := LOppAltZeroUnshiftedHead.oddSite_add_even (y - (A + U)) (A + U) hpar
    have he : y - (A + U) + (A + U) = y := by abel
    rw [he] at h
    have he' : y - (A + U) = y - A - U := by abel
    rw [he'] at h
    exact h.symm
  have ho : Band A B 0 0 y := by
    have h := (CorrectedCellsBands.odd_band v y).1 hy
    change Band (texV1Odd (fracOdd v)) (texV2 (fracOdd v)) 0 0 y at h
    rwa [← hA, ← hB] at h
  have hodd := transverse_interval A n m y (by rw [← hB']; exact ho)
  have halt := transverse_interval W n m (y - A - U) (by rw [← hB']; exact hs)
  rw [hp, ← hB'] at halt
  rw [← hB'] at hodd
  have hgap := exit_transverse_gap v hv (oddSite y)
  change 2 * n - 2 * transverseCost n m (oddSite y) < CorrectedCellsBands.cross U B at hgap
  have hc : CorrectedCellsBands.cross (y - A - U) B =
      CorrectedCellsBands.cross y B - CorrectedCellsBands.cross A B - CorrectedCellsBands.cross U B := by
    simp [CorrectedCellsBands.cross]; ring
  change transverseCost n m (oddSite y) ≤ CorrectedCellsBands.cross y B ∧ _ at hodd
  change transverseCost n m (oddSite y) ≤ CorrectedCellsBands.cross (y - A - U) B ∧ _ at halt
  rw [hc] at halt
  linarith only [hodd.2, halt.1, hgap]

/-- In the direct phase the shifted alternate band is separated from the
ordinary odd band. -/
theorem direct_shifted_disjoint (v : Word) (hv : ¬ IsBase v) (y : Site)
    (hy : y ∈ oddTile v)
    (hs : Band (vQ1 (v ++ [Digit.one])) (vP2 (v ++ [Digit.one])) 0 0
      (y + vP1 (v ++ [Digit.one]))) : False := by
  let u := v ++ [Digit.one]
  let A := vP1 u
  let B := vP2 u
  let U := vQ1 v
  let W := vQ1 u
  let n := (fracOdd v).num
  let m := (fracOdd v).den
  have hA : A = texV1Odd (fracOdd v) := (LOppAltZeroHeadSupport.head_first_period v).symm
  have hB : B = texV2 (fracOdd v) := (LOppAltZeroHeadSupport.head_transverse_period v).symm
  have hB' : B = ((n - m, n + m) : Site) := hB
  have hp : oddSite (y + A) = oddSite y :=
    LOppAltZeroUnshiftedHead.oddSite_add_even y A (LOppAltZeroAffine.period_vectors_even u).1
  have ho : Band A B 0 0 y := by
    have h := (CorrectedCellsBands.odd_band v y).1 hy
    change Band (texV1Odd (fracOdd v)) (texV2 (fracOdd v)) 0 0 y at h
    rwa [← hA, ← hB] at h
  have hodd := transverse_interval A n m y (by rw [← hB']; exact ho)
  have halt := transverse_interval W n m (y + A) (by rw [← hB']; exact hs)
  rw [hp, ← hB'] at halt
  rw [← hB'] at hodd
  have hgap := exit_transverse_gap v hv (oddSite y)
  change 2 * n - 2 * transverseCost n m (oddSite y) < CorrectedCellsBands.cross U B at hgap
  have haxes : A = W + U := LOppAltZeroUnshiftedHead.odd_even_first_period_relation v
  have hc : CorrectedCellsBands.cross (y + A) B =
      CorrectedCellsBands.cross y B + CorrectedCellsBands.cross W B + CorrectedCellsBands.cross U B := by
    rw [haxes]
    simp [CorrectedCellsBands.cross]; ring
  change transverseCost n m (oddSite y) ≤ CorrectedCellsBands.cross y B ∧ _ at hodd
  change _ ∧ CorrectedCellsBands.cross (y + A) B ≤
      CorrectedCellsBands.cross W B + 2 * n - transverseCost n m (oddSite y) at halt
  rw [hc] at halt
  linarith only [hodd.1, halt.2, hgap]

/-- Every actual entry-two overlap is in the unshifted alternate band,
with both standard register entries and the enclosing entry retained. -/
theorem actual_unshifted_band (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true 1
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let R := physicalEntryTwo f v
    (tEP D f u)[2]? = some (localEntryTwo f v) ∧
      (tEP D f u)[4]? = some (LOppAltZeroRegister.rowOne f u v) ∧
      (aEP D f w)[2]? = some P ∧
      ∀ z ∈ H.placed, z ∈ R.placed →
        let y := z - R.off
        y ∈ oddTile v ∧ Band (vQ1 u) (vP2 u) 0 0 (y + entryTwoHeadDisplacement v) := by
  let u := v ++ [Digit.one]
  let R := physicalEntryTwo f v
  have hs := actual_entry_two_support D hS hB f v hv hg
  have he4 := (registered_entries D f v).2
  refine ⟨hs.1, he4, hs.2.1, ?_⟩
  intro z hzH hzR
  let y := z - R.off
  have h := hs.2.2 z hzH hzR
  have hy : y ∈ oddTile v := h.1
  refine ⟨hy, ?_⟩
  rcases h.2 with h | h
  · exact h
  · have hframe := shifted_frame v
    cases hp : W1Odd v
    · simp only [hp, Bool.false_eq_true, if_false] at hframe
      have he : y + entryTwoHeadDisplacement v - alternateBandShift v =
          y - vP1 u - vQ1 v := by
        calc
          _ = y + (entryTwoHeadDisplacement v - alternateBandShift v) := by abel
          _ = y + (-vP1 u - vQ1 v) := by rw [hframe]
          _ = _ := by abel
      rw [he] at h
      exact (reflected_shifted_disjoint v hv y hy h).elim
    · simp only [hp, if_true] at hframe
      have he : y + entryTwoHeadDisplacement v - alternateBandShift v = y + vP1 u := by
        calc
          _ = y + (entryTwoHeadDisplacement v - alternateBandShift v) := by abel
          _ = _ := by rw [hframe]
      rw [he] at h
      exact (direct_shifted_disjoint v hv y hy h).elim

/-- The old odd transverse period has signed determinant two against the
current odd transverse period. -/
theorem parent_odd_transverse_sign (v : Word) :
    CorrectedCellsBands.cross (vP2 v) (vP2 (v ++ [Digit.one])) =
      if W1Odd v then 2 else -2 := by
  let p := (parentsAt v).odd
  let q := (parentsAt v).even
  cases hp : W1Odd v
  · have hdet : p.num * q.den - q.num * p.den = -1 := by
      have h := AltParentSharedSites.phase_at v
      simp [hp, Fraction.det] at h
      dsimp [p, q]
      nlinarith only [h]
    simp only [Bool.false_eq_true, if_false]
    simp only [vP2, parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine,
      texV2, CorrectedCellsBands.cross, one_mul]
    change (p.num - p.den) * (p.num + q.num + (p.den + q.den)) -
      (p.num + p.den) * (p.num + q.num - (p.den + q.den)) = -2
    nlinarith only [hdet]
  · have hdet : p.num * q.den - q.num * p.den = 1 := by
      have h := AltParentSharedSites.phase_at v
      simp [hp, Fraction.det] at h
      dsimp [p, q]
      nlinarith only [h]
    simp only [if_true]
    simp only [vP2, parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine,
      texV2, CorrectedCellsBands.cross, one_mul]
    change (p.num - p.den) * (p.num + q.num + (p.den + q.den)) -
      (p.num + p.den) * (p.num + q.num - (p.den + q.den)) = 2
    nlinarith only [hdet]

/-- The unshifted head coordinate is the old odd period added to the
phase-selected odd first-period coordinate. -/
theorem unshifted_frame (v : Word) :
    let u := v ++ [Digit.one]
    entryTwoHeadDisplacement v =
      if W1Odd v then vP2 v + vQ1 u else vP2 v - vP1 u := by
  let u := v ++ [Digit.one]
  have hphase := ConnectedAltL.W1Odd_snoc_one v
  cases hp : W1Odd v <;> apply Prod.ext
  all_goals (simp [entryTwoHeadDisplacement, hphase, hp, vP1, vP2, vQ1, vQ2,
    parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine,
    texV1Odd, texV1Even, texV2]; ring)

/-- An ordinary odd-band point in the unshifted alternate band has the
two phase-selected odd first-period memberships. -/
theorem unshifted_odd_first_period (v : Word) (y : Site)
    (hy : y ∈ oddTile v)
    (ha : Band (vQ1 (v ++ [Digit.one])) (vP2 (v ++ [Digit.one])) 0 0
      (y + entryTwoHeadDisplacement v)) :
    let u := v ++ [Digit.one]
    let s := if W1Odd v then y else y - vP1 u
    s ∈ oddTile v ∧ s + vP1 u ∈ oddTile v := by
  let u := v ++ [Digit.one]
  let A := vP1 u
  let B := vP2 u
  let W := vQ1 u
  let Y := vP2 v
  let n := (fracOdd v).num
  let m := (fracOdd v).den
  have hA : A = texV1Odd (fracOdd v) := (LOppAltZeroHeadSupport.head_first_period v).symm
  have hB : B = texV2 (fracOdd v) := (LOppAltZeroHeadSupport.head_transverse_period v).symm
  have hB' : B = ((n - m, n + m) : Site) := hB
  have heA : EvenSite A := (LOppAltZeroAffine.period_vectors_even u).1
  have heW : EvenSite W := (LOppAltZeroAffine.period_vectors_even u).2.2.1
  have heY : EvenSite Y := (LOppAltZeroAffine.period_vectors_even v).2.1
  have harea : 0 ≤ CorrectedCellsBands.cross A B :=
    (LOppAltZeroHeadSupport.odd_first_area_pos v).le
  have hodd (z : Site) : z ∈ oddTile v ↔ Band A B 0 0 z := by
    rw [CorrectedCellsBands.odd_band]
    change Band (texV1Odd (fracOdd v)) (texV2 (fracOdd v)) 0 0 z ↔ Band A B 0 0 z
    rw [← hA, ← hB]
  have hyBand : Band A B 0 0 y := (hodd y).1 hy
  have hframe := unshifted_frame v
  have hY := parent_odd_transverse_sign v
  cases hp : W1Odd v
  · simp only [hp, Bool.false_eq_true, if_false] at hframe hY ⊢
    have hsite : y + entryTwoHeadDisplacement v = y - A + Y := by
      rw [hframe]
      abel
    rw [hsite] at ha
    have hpar₁ : oddSite (y - A) = oddSite y := by
      have h := LOppAltZeroUnshiftedHead.oddSite_add_even (y - A) A heA
      have he : y - A + A = y := by abel
      rw [he] at h
      exact h.symm
    have hpar₂ : oddSite (y - A + Y) = oddSite y := by
      rw [LOppAltZeroUnshiftedHead.oddSite_add_even (y - A) Y heY, hpar₁]
    have hint := transverse_interval W n m (y - A + Y)
      (by rw [← hB']; exact ha)
    rw [hpar₂, ← hB'] at hint
    have hc : CorrectedCellsBands.cross (y - A + Y) B =
        CorrectedCellsBands.cross y B - CorrectedCellsBands.cross A B - 2 := by
      have he : CorrectedCellsBands.cross (y - A + Y) B =
          CorrectedCellsBands.cross y B - CorrectedCellsBands.cross A B + CorrectedCellsBands.cross Y B := by
        simp [CorrectedCellsBands.cross]; ring
      rw [hY] at he
      exact he
    change transverseCost n m (oddSite y) ≤ CorrectedCellsBands.cross (y - A + Y) B ∧ _ at hint
    rw [hc] at hint
    have hlower : (allowances A B (oddSite y)).2.2.1 + CorrectedCellsBands.cross A B ≤
        CorrectedCellsBands.cross y B := by
      have he := transverse_allowance_eq A n m (oddSite y)
      rw [← hB'] at he
      rw [he]
      linarith only [hint.1]
    have hsub := (LOppAltZeroFirstPeriodBands.band_sub_first_iff A B y heA harea hyBand).2 hlower
    refine ⟨(hodd (y - A)).2 hsub, ?_⟩
    have he : y - A + A = y := by abel
    rw [he]
    exact hy
  · simp only [hp, if_true] at hframe hY ⊢
    have hsite : y + entryTwoHeadDisplacement v = y + Y + W := by
      rw [hframe]
      abel
    rw [hsite] at ha
    have heYW : EvenSite (Y + W) := evenSite_add heY heW
    have hpar : oddSite (y + Y + W) = oddSite y := by
      have h := LOppAltZeroUnshiftedHead.oddSite_add_even y (Y + W) heYW
      simpa only [add_assoc] using h
    have hint := transverse_interval W n m (y + Y + W)
      (by rw [← hB']; exact ha)
    rw [hpar, ← hB'] at hint
    have hc : CorrectedCellsBands.cross (y + Y + W) B =
        CorrectedCellsBands.cross y B + 2 + CorrectedCellsBands.cross W B := by
      have he : CorrectedCellsBands.cross (y + Y + W) B =
          CorrectedCellsBands.cross y B + CorrectedCellsBands.cross Y B + CorrectedCellsBands.cross W B := by
        simp [CorrectedCellsBands.cross]; ring
      rw [hY] at he
      exact he
    change _ ∧ CorrectedCellsBands.cross (y + Y + W) B ≤
      CorrectedCellsBands.cross W B + 2 * n - transverseCost n m (oddSite y) at hint
    rw [hc] at hint
    have hcost := transverse_upper_first_cost A n m (oddSite y)
    rw [← hB'] at hcost
    have hupper : CorrectedCellsBands.cross y B ≤
        (allowances A B (oddSite y)).2.2.2 - CorrectedCellsBands.cross A B := by
      linarith only [hint.2, hcost]
    have hadd := (LOppAltZeroFirstPeriodBands.band_add_first_iff A B y heA harea hyBand).2 hupper
    exact ⟨hy, (hodd (y + A)).2 hadd⟩

/-- The actual entry-two overlap has the two-phase odd first-period
normal form and equal ordinary values at its two odd coordinates. -/
theorem actual_entry_two_normal_form (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hB : PaperAltBdry D) (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true 1
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let R := physicalEntryTwo f v
    (tEP D f u)[2]? = some (localEntryTwo f v) ∧
      (tEP D f u)[4]? = some (LOppAltZeroRegister.rowOne f u v) ∧
      (aEP D f w)[2]? = some P ∧
      ∀ z ∈ H.placed, z ∈ R.placed →
        let y := z - R.off
        let s := if W1Odd v then y else y - vP1 u
        s ∈ oddTile v ∧ s + vP1 u ∈ oddTile v ∧
          y + entryTwoHeadDisplacement v =
            s + vP2 v + (if W1Odd v then vQ1 u else 0) ∧
          (f v).tOdd.val y = (f v).tOdd.val s := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let R := physicalEntryTwo f v
  have hs := actual_unshifted_band D hS hB f v hv hg
  refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
  intro z hzH hzR
  let y := z - R.off
  let s := if W1Odd v then y else y - vP1 u
  have hmem := hs.2.2.2 z hzH hzR
  have hpair := unshifted_odd_first_period v y hmem.1 hmem.2
  have hvlen : v.length < w.length := by simp [u, w]
  have hodd : (f v).tOdd.dom = oddTile v := by
    rw [(WeakStepAssembly.slice_domains D f v (hg v hvlen).1).1, hS]
    rfl
  have hsdom : s ∈ (f v).tOdd.dom := by rw [hodd]; exact hpair.1
  have hsAdom : s + vP1 u ∈ (f v).tOdd.dom := by rw [hodd]; exact hpair.2
  have hperiod := LOppAltZeroLeftAnchor.odd_first_period_value D hS hA f v hg s hsdom hsAdom
  have hframe := unshifted_frame v
  refine ⟨hpair.1, hpair.2, ?_, ?_⟩
  · change y + entryTwoHeadDisplacement v =
      s + vP2 v + (if W1Odd v then vQ1 u else 0)
    cases hp : W1Odd v
    · have hs' : s = y - vP1 u := by simp only [s, hp, Bool.false_eq_true, if_false]
      simp only [hp, Bool.false_eq_true, if_false] at hframe ⊢
      rw [hs', hframe]
      simp only [add_zero]
      abel
    · have hs' : s = y := by simp only [s, hp, if_true]
      simp only [hp, if_true] at hframe ⊢
      rw [hs', hframe]
      abel
  · change (f v).tOdd.val y = (f v).tOdd.val s
    cases hp : W1Odd v
    · have hs' : s = y - vP1 u := by simp only [s, hp, Bool.false_eq_true, if_false]
      have he : s + vP1 u = y := by rw [hs']; abel
      rw [he] at hperiod
      exact hperiod
    · have hs' : s = y := by simp only [s, hp, if_true]
      rw [hs']

/-- The same row comparison constant reduces the entry-two branch to a
single identity in the unshifted odd first-period coordinates. -/
theorem normalized_entry_two_scalar (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true
    let L := outer f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    let R := physicalEntryTwo f v
    let contact := localContact f v + P.off
    (tEP D f u)[2]? = some (localEntryTwo f v) ∧
      (tEP D f u)[4]? = some (LOppAltZeroRegister.rowOne f u v) ∧
      (aEP D f w)[0]? = some L ∧ (aEP D f w)[2]? = some P ∧
      contact ∈ R.placed ∧ contact ∈ Q.placed ∧
      ∃ C K bQ bH : ℤ,
        K = C + (pieceVal Q contact - pieceVal R contact) + bQ - bH ∧
        (∀ z ∈ Q.placed, pieceVal P z = pieceVal Q z + bQ) ∧
        (∀ z ∈ (H 1).placed, pieceVal L z = pieceVal (H 1) z + bH) ∧
        (∀ z ∈ Q.placed,
          (z ∈ (LOppAltZeroStemHeadFrame.physicalStem f v).placed ∨
            z ∈ (H 0).placed ∨ z ∈ (H 1).placed) → pieceVal L z - pieceVal P z = C) ∧
        (∀ z ∈ (H 1).placed, z ∈ R.placed →
          let y := z - R.off
          let s := if W1Odd v then y else y - vP1 u
          s ∈ oddTile v ∧ s + vP1 u ∈ oddTile v ∧
            (pieceVal L z - pieceVal P z = C ↔
              (f v).aOdd.val (s + vP2 v + (if W1Odd v then vQ1 u else 0)) -
                (f v).tOdd.val s - dotS (aP2 v) z = K)) := by
  obtain ⟨he2, he4, heL, heP, hcR, hcQ, C, K, bQ, bH, hK, hQ, hH, hC, hscalar⟩ :=
    entry_two_scalar_reduction D hS hA hB hAnc hlS f v hv hg
  have hnormal := actual_entry_two_normal_form D hS hA hB f v hv hg
  refine ⟨he2, he4, heL, heP, hcR, hcQ, C, K, bQ, bH, hK, hQ, hH, hC, ?_⟩
  intro z hzH hzR
  have hn := hnormal.2.2.2 z hzH hzR
  have h := (hscalar z hzH hzR).2.2
  rw [hn.2.2.1, hn.2.2.2] at h
  exact ⟨hn.1, hn.2.1, h⟩

/-- The remaining entry-two scalar is the alternate-register increment
from the actual left-string point, with the same row normalization. -/
theorem normalized_left_string_scalar (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true
    let L := outer f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    let R := physicalEntryTwo f v
    let contact := localContact f v + P.off
    (tEP D f u)[2]? = some (localEntryTwo f v) ∧
      (tEP D f u)[4]? = some (LOppAltZeroRegister.rowOne f u v) ∧
      (aEP D f w)[0]? = some L ∧ (aEP D f w)[2]? = some P ∧
      contact ∈ R.placed ∧ contact ∈ Q.placed ∧
      ∃ C K bQ bH d : ℤ,
        K = C + (pieceVal Q contact - pieceVal R contact) + bQ - bH ∧
        (∀ z ∈ Q.placed, pieceVal P z = pieceVal Q z + bQ) ∧
        (∀ z ∈ (H 1).placed, pieceVal L z = pieceVal (H 1) z + bH) ∧
        (∀ z ∈ Q.placed,
          (z ∈ (LOppAltZeroStemHeadFrame.physicalStem f v).placed ∨
            z ∈ (H 0).placed ∨ z ∈ (H 1).placed) → pieceVal L z - pieceVal P z = C) ∧
        (∀ y ∈ placedSites (vRevStringAt (vWordOf v false).reverse 0),
          y + altOffsetS v ∈ (f v).aOdd.dom ∧ y ∈ (f v).tOdd.dom ∧
          (f v).aOdd.val (y + altOffsetS v) = (f v).tOdd.val y +
            (if W1Odd v then dotS (aP2 v) y else 0) + d) ∧
        (∀ z ∈ (H 1).placed, z ∈ R.placed →
          let y := z - R.off
          let s := if W1Odd v then y else y - vP1 u
          s ∈ placedSites (vRevStringAt (vWordOf v false).reverse 0) ∧
            s + altOffsetS v ∈ (f v).aOdd.dom ∧
            s + vP2 v + (if W1Odd v then vQ1 u else 0) ∈ (f v).aOdd.dom ∧
            (pieceVal L z - pieceVal P z = C ↔
              (f v).aOdd.val (s + vP2 v + (if W1Odd v then vQ1 u else 0)) -
                (f v).aOdd.val (s + altOffsetS v) +
                (if W1Odd v then dotS (aP2 v) s else 0) - dotS (aP2 v) z = K - d)) := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let H := head D f u true true
  let R := physicalEntryTwo f v
  have hvlen : v.length < w.length := by simp [u, w]
  obtain ⟨he2, he4, heL, heP, hcR, hcQ, C, K, bQ, bH, hK, hQ, hH, hC, hscalar⟩ :=
    normalized_entry_two_scalar D hS hA hB hAnc hlS f v hv hg
  obtain ⟨d, hleft⟩ := AltStdLeft.alt_std_left D hS hA hB hAnc hlS f w.length hg v hvlen hv
  have halt : (f v).aOdd.dom = altOddT v := by
    obtain ⟨_, _, tile, _⟩ := (hg v hvlen).1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, had, _⟩ := tile
    exact had.trans (hB v).1
  have hnormal := actual_entry_two_normal_form D hS hA hB f v hv hg
  refine ⟨he2, he4, heL, heP, hcR, hcQ, C, K, bQ, bH, d,
    hK, hQ, hH, hC, hleft, ?_⟩
  intro z hzH hzR
  let y := z - R.off
  let s := if W1Odd v then y else y - vP1 u
  have hn := hnormal.2.2.2 z hzH hzR
  have hstring := LOppAltZeroLeftAnchor.actual_left_string v s hn.1 hn.2.1
  have hread := hleft s hstring
  have hoff := head_entry_two_offset D f v
  change R.off - (H 1).off = entryTwoHeadDisplacement v at hoff
  have hr : s + vP2 v + (if W1Odd v then vQ1 u else 0) = z - (H 1).off := by
    rw [← hn.2.2.1]
    change (z - R.off) + entryTwoHeadDisplacement v = z - (H 1).off
    rw [← hoff]
    abel
  have hrmem : s + vP2 v + (if W1Odd v then vQ1 u else 0) ∈ (f v).aOdd.dom := by
    rw [hr, halt]
    have h := JointRot.mem_placed.mp hzH
    rw [LOppAltZeroHeadTrace.head_odo D f v Digit.one (by decide) 1, halt] at h
    exact h
  have h := (hscalar z hzH hzR).2.2
  refine ⟨hstring, hread.1, hrmem, ?_⟩
  constructor
  · intro hv'
    have hs := h.1 hv'
    linarith only [hs, hread.2.2]
  · intro hv'
    apply h.2
    linarith only [hv', hread.2.2]

end FLatticePaper.Tiles.LOppAltZeroEntryTwoUnshifted
